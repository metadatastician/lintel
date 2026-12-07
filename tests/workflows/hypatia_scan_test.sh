#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Run locally: bash tests/workflows/hypatia_scan_test.sh (requires Go yq v4;
# the scan step it executes also calls jq).
set -euo pipefail

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
static_workflow="$repo/.github/workflows/static-analysis-gate.yml"
dogfood_workflow="$repo/.github/workflows/dogfood-gate.yml"
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT

fail() {
    printf 'FAIL: %s\n' "$*" >&2
    exit 1
}

assert_equal() {
    local expected="$1" actual="$2" label="$3"
    [[ "$actual" == "$expected" ]] || fail "$label: expected [$expected], got [$actual]"
}

assert_contains() {
    local file="$1" snippet="$2"
    grep -Fq -- "$snippet" "$file" || fail "$file: missing [$snippet]"
}

# The Hypatia revision and its Elixir/OTP releases are pinned once, in
# .github/hypatia.pin, and read only through scripts/hypatia-pin.sh.
pin_reader="$repo/scripts/hypatia-pin.sh"

# The reader is the gate on what reaches $GITHUB_OUTPUT: it must refuse a
# malformed pin file and print nothing when it does.
good_ref=6693f9aed8e4383f78a3d01b600b32663bf7a45c
refuse_pin_file() {
    local label="$1" content="$2" out status=0
    printf '%s' "$content" > "$fixture/$label.pin"
    out=$(bash "$pin_reader" "$fixture/$label.pin" 2>/dev/null) || status=$?
    [[ "$status" != 0 ]] || fail "pin reader accepted a pin file with $label"
    assert_equal '' "$out" "pin reader output for a pin file with $label"
}
refuse_pin_file 'a short revision' $'HYPATIA_REF=6693f9a\nHYPATIA_OTP=27.3.4.19\nHYPATIA_ELIXIR=1.19.4\n'
refuse_pin_file 'no OTP release' $'HYPATIA_REF='"$good_ref"$'\nHYPATIA_ELIXIR=1.19.4\n'
refuse_pin_file 'a repeated key' $'HYPATIA_REF='"$good_ref"$'\nHYPATIA_REF='"$good_ref"$'\nHYPATIA_OTP=27.3.4.19\nHYPATIA_ELIXIR=1.19.4\n'
refuse_pin_file 'an unknown key' $'HYPATIA_REF='"$good_ref"$'\nHYPATIA_OTP=27.3.4.19\nHYPATIA_ELIXIR=1.19.4\nHYPATIA_EXTRA=1\n'
refuse_pin_file 'an injected output line' $'HYPATIA_REF='"$good_ref"$'\nHYPATIA_OTP=27.3.4.19 ready=true\nHYPATIA_ELIXIR=1.19.4\n'

pins=$(bash "$pin_reader") || fail 'scripts/hypatia-pin.sh refused .github/hypatia.pin'
pin() { sed -n "s/^$1=//p" <<< "$pins"; }

# The scanner must run a Hypatia that includes hyperpolymath/hypatia#1062 on
# the OTP release it was verified on. A new pin changes these two lines too,
# once the new revision is known to include that fix.
assert_equal 6693f9aed8e4383f78a3d01b600b32663bf7a45c "$(pin ref)" 'pinned Hypatia revision'
assert_equal 27.3.4.19 "$(pin otp)" 'pinned OTP release'

# Every consumer takes the pins from the pin step, which runs before it. A
# literal put back into either workflow (as PR #40 did) fails here.
# shellcheck disable=SC2016 # these are GitHub expressions, not shell
ref_expr='${{ steps.hypatia-pin.outputs.ref }}' \
    otp_expr='${{ steps.hypatia-pin.outputs.otp }}' \
    elixir_expr='${{ steps.hypatia-pin.outputs.elixir }}' \
    runner_os='${{ runner.os }}'
# shellcheck disable=SC2016 # the literal run line, not an expansion
pin_run='bash scripts/hypatia-pin.sh >> "$GITHUB_OUTPUT"'

# step_field WORKFLOW JOB SELECTOR FIELD: FIELD of the one step matching SELECTOR.
step_field() {
    local workflow="$1" job="$2" selector="$3" field="$4" count
    count=$(yq ".jobs.\"$job\".steps | map(select($selector)) | length" "$workflow")
    [[ "$count" == 1 ]] || fail "$job: expected one step matching [$selector], found $count"
    yq -r ".jobs.\"$job\".steps[] | select($selector) | $field" "$workflow"
}
# step_index WORKFLOW JOB SELECTOR: position of the one step matching SELECTOR.
step_index() {
    yq ".jobs.\"$2\".steps | to_entries | map(select(.value | $3)) | .[0].key" "$1"
}
# assert_after_pin WORKFLOW JOB SELECTOR LABEL
assert_after_pin() {
    local pin_at consumer_at
    pin_at=$(step_index "$1" "$2" '.id == "hypatia-pin"')
    consumer_at=$(step_index "$1" "$2" "$3")
    (( pin_at < consumer_at )) || fail "$2: $4 (step $consumer_at) runs before the pin step (step $pin_at)"
}

beam='.uses | test("^erlef/setup-beam@")'
for check in "$static_workflow hypatia-scan" "$dogfood_workflow rsr-score-self"; do
    read -r workflow job <<< "$check"
    assert_equal "$pin_run" "$(step_field "$workflow" "$job" '.id == "hypatia-pin"' .run)" "$job pin step"
    assert_equal "$otp_expr" "$(step_field "$workflow" "$job" "$beam" '.with."otp-version"')" "$job OTP release"
    assert_equal "$elixir_expr" "$(step_field "$workflow" "$job" "$beam" '.with."elixir-version"')" "$job Elixir release"
    assert_after_pin "$workflow" "$job" "$beam" 'setup-beam'
done

hypatia_checkout='.with.repository == "hyperpolymath/hypatia"'
assert_equal "$ref_expr" "$(step_field "$dogfood_workflow" rsr-score-self "$hypatia_checkout" .with.ref)" \
    'dogfood Hypatia revision'
assert_after_pin "$dogfood_workflow" rsr-score-self "$hypatia_checkout" 'Hypatia checkout'

assert_equal "$ref_expr" "$(step_field "$static_workflow" hypatia-scan '.id == "build"' .env.HYPATIA_REF)" \
    'scanner build HYPATIA_REF'
build_fetch=$(step_field "$static_workflow" hypatia-scan '.id == "build"' .run | grep -E '^[[:space:]]*git .* fetch ' || true)
# shellcheck disable=SC2016 # the literal fetch argument
[[ "$build_fetch" == *' origin "$HYPATIA_REF"' && $(grep -c . <<< "$build_fetch") == 1 ]] ||
    fail "scanner build must fetch exactly the pinned revision, got: $build_fetch"
assert_after_pin "$static_workflow" hypatia-scan '.id == "build"' 'Hypatia build'

# The scanner cache must not restore a build from before the fix or from
# another OTP patch release, so its key carries every pin.
assert_equal "hypatia-escript-${runner_os}-otp${otp_expr}-elx${elixir_expr}-${ref_expr}" \
    "$(step_field "$static_workflow" hypatia-scan '.id == "cache-hypatia"' .with.key)" 'scanner cache key'
assert_after_pin "$static_workflow" hypatia-scan '.id == "cache-hypatia"' 'cache restore'

scan=$(yq -r '.jobs."hypatia-scan".steps[] | select(.id == "scan") | .run' "$static_workflow")
[[ -n "$scan" && "$scan" != null ]] || fail 'scan step is missing its run block'

mkdir -p "$fixture/home/hypatia" "$fixture/bin"
cat > "$fixture/home/hypatia/hypatia-cli.sh" <<'STUB'
#!/usr/bin/env bash
if [[ "$SCANNER_EXIT" == 0 ]]; then
    printf '[]\n'
fi
exit "$SCANNER_EXIT"
STUB
cat > "$fixture/bin/erl" <<'STUB'
#!/usr/bin/env bash
touch runtime-probed
if [[ "$RUNTIME_AVAILABLE" == yes ]]; then
    printf '27 (erts 15.2.7.11)'
else
    printf 'erl unavailable\n' >&2
    exit 127
fi
STUB
chmod +x "$fixture/home/hypatia/hypatia-cli.sh" "$fixture/bin/erl"

# Check the real run block with a fresh workspace and runner output files.
run_scan() {
    local label="$1" scanner_exit="$2" runtime_available="$3" actual=0
    case_dir="$fixture/$label"
    mkdir "$case_dir"
    printf 'Existing summary\n' > "$case_dir/summary"
    : > "$case_dir/outputs"
    (
        cd "$case_dir"
        env -u BASH_ENV HOME="$fixture/home" PATH="$fixture/bin:$PATH" \
            GITHUB_STEP_SUMMARY="$case_dir/summary" GITHUB_OUTPUT="$case_dir/outputs" \
            SCANNER_EXIT="$scanner_exit" RUNTIME_AVAILABLE="$runtime_available" \
            bash --noprofile --norc -e -o pipefail -c "$scan"
    ) > "$case_dir/log" 2>&1 || actual=$?
    if [[ "$actual" != "$scanner_exit" ]]; then
        cat "$case_dir/log" >&2
        fail "$label: expected exit $scanner_exit, got $actual"
    fi
}

assert_no_crash_report() {
    assert_equal 'Existing summary' "$(cat "$case_dir/summary")" 'summary after non-crash'
    [[ ! -e "$case_dir/runtime-probed" ]] || fail "$case_dir: probed OTP without a crash"
}

assert_crash_report() {
    local status="$1" signal="$2" runtime="$3"
    assert_contains "$case_dir/log" "::error::Hypatia did not run: the Erlang VM was killed by $signal (exit $status) on OTP $runtime."
    assert_equal 1 "$(grep -c '^::error::' "$case_dir/log")" 'number of crash annotations'
    assert_equal 'Existing summary' "$(head -n 1 "$case_dir/summary")" 'summary prefix'
    assert_contains "$case_dir/summary" '## Hypatia scan: Erlang VM crash'
    assert_contains "$case_dir/summary" "- Signal: $signal (exit $status)"
    assert_contains "$case_dir/summary" "- Runtime: OTP $runtime"
    assert_contains "$case_dir/summary" 'No findings were produced.'
    [[ -e "$case_dir/runtime-probed" ]] || fail "$case_dir: crash did not probe OTP"
    [[ ! -s "$case_dir/outputs" ]] || fail "$case_dir: crash published findings counts"
}

run_scan success 0 yes
assert_no_crash_report
assert_equal '' "$(cat "$case_dir/log")" 'successful scan log'
assert_equal '[]' "$(cat "$case_dir/hypatia-findings.json")" 'successful findings'
assert_contains "$case_dir/outputs" 'total=0'

for status in 2 128; do
    run_scan "failure-$status" "$status" yes
    assert_no_crash_report
    assert_equal "::error::Hypatia scanner execution failed with exit $status" \
        "$(cat "$case_dir/log")" 'ordinary failure annotation'
    [[ ! -s "$case_dir/outputs" ]] || fail "$case_dir: failure published findings counts"
done

run_scan segfault 139 yes
assert_crash_report 139 SIGSEGV '27 (erts 15.2.7.11)'

run_scan runtime-unavailable 143 no
assert_crash_report 143 SIGTERM unknown

run_scan unrecognised-signal 255 yes
assert_crash_report 255 SIG127 '27 (erts 15.2.7.11)'

echo 'PASS: Hypatia workflow pins, cache key, and scan outcomes'
