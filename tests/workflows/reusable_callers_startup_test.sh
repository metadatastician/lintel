#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Offline configuration regressions for the caller migration in PR #28.
# Run with Bash and Mike Farah yq v4.
set -euo pipefail

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
workflows="${1:-$repo/.github/workflows}"
lock="$workflows/actions.lock"
audit="$workflows/main-estate-audit.yml"

fail() { echo "FAIL: $*" >&2; exit 1; }
check() {
    local file="$1" expression="$2" message="$3"
    if ! yq -e "$expression" "$file" >/dev/null; then
        fail "${file##*/}: $message"
    fi
}

standards='metadatastician/standards'
composites='hyperpolymath/proven-cicd-and-workflows'
sha='[a-f0-9]{40}'
standards_pin=''
for name in governance rust-ci; do
    ref=$(yq -r ".jobs.\"$name\".uses" "$workflows/$name.yml")
    [[ $ref =~ ^$standards/\.github/workflows/$name-reusable\.yml@($sha)$ ]] ||
        fail "$name must call its reusable workflow at a full SHA under $standards (got $ref)"
    pin="${BASH_REMATCH[1]}"
    [[ -z $standards_pin || $standards_pin == "$pin" ]] ||
        fail 'governance and Rust CI must use the same standards revision'
    standards_pin="$pin"
done

# The expression contains literal GitHub Actions interpolation syntax.
# shellcheck disable=SC2016
check "$audit" '
    ((.on | length) == 3) and (.on | has("workflow_call"))
    and ((.on.push | length) == 1)
    and ((.on.push.branches | length) == 1) and (.on.push.branches[0] == "main")
    and ((.on.pull_request | length) == 1)
    and ((.on.pull_request.branches | length) == 1) and (.on.pull_request.branches[0] == "main")
    and ((.permissions | length) == 1) and (.permissions.contents == "read")
    and (.concurrency.group == "${{ github.workflow }}-${{ github.ref }}")
    and (.concurrency.cancel-in-progress == true)
' 'expected unfiltered main pushes/PRs, reusable entry point, read-only contents, and per-ref cancellation'

# Ordered gate roster per component, as the canonical audit defines it. A
# duplicate or a reorder must not hide a missing gate.
declare -A roster=(
    [governance]='required-files-check spdx-license-check affirmation-check referencing-check'
    [hygiene]='code-hygiene-check formatting-check linguist-check secrets-check vaulted-tokens-check'
    [manifests]='manifest-check recipes-set-check'
    [languages]='idris2-abi-check zig-unified-api-adapter-check boj-cartridge-check'
    [advisory]='www-compliance-check badges-check metrics-check tests-benches-check hosting-check gitsea-check trust-humans-check'
)
components=(governance hygiene manifests languages advisory)

check "$audit" '.jobs | keys | sort | join(",") == "advisory,governance,hygiene,languages,manifests"' \
    'expected exactly the five component jobs'

# shellcheck disable=SC2016
guard='${{ !cancelled() && steps.checkout.outcome == '"'"'success'"'"' }}'
audit_pins=()
manifest_pin=""
for job in "${components[@]}"; do
    check "$audit" ".jobs.$job | (has(\"runs-on\") and ((has(\"uses\") or has(\"if\") or has(\"continue-on-error\") or has(\"permissions\") or has(\"needs\")) | not))" \
        "$job must be an inline runner job with workflow permissions and no job-level gate bypass"
    checkout=$(yq -r ".jobs.$job.steps[0].uses" "$audit")
    [[ $checkout =~ ^actions/checkout@$sha$ ]] || fail "$job must start with a SHA-pinned checkout"
    check "$audit" ".jobs.$job.steps[0] | ((.id == \"checkout\") and (.with | ((.[\"persist-credentials\"] == false) and ((has(\"repository\") or has(\"ref\") or has(\"path\")) | not))) and ((has(\"if\") or has(\"continue-on-error\")) | not))" \
        "$job checkout must fetch the triggering repository without retaining credentials"
    gate_steps=".jobs.$job.steps | to_entries | .[] | select(.key > 0) | .value"
    # Every gate runs unless the run is cancelled or the checkout failed; no other condition.
    check "$audit" "[$gate_steps | select(.if != \"$guard\" or has(\"continue-on-error\"))] | length == 0" \
        "every $job gate must use the cancellation/checkout guard only and keep normal failure behaviour"
    names=()
    while IFS= read -r ref; do
        [[ $ref =~ ^$composites/actions/([^/@]+)@($sha)$ ]] ||
            fail "$job: expected a SHA-pinned composite from $composites (got $ref)"
        names+=("${BASH_REMATCH[1]}")
        audit_pins+=("${BASH_REMATCH[2]}")
        [[ ${BASH_REMATCH[1]} == manifest-check ]] && manifest_pin="${BASH_REMATCH[2]}"
    done < <(yq -r "$gate_steps | .uses" "$audit")
    diff -u --label "canonical $job gates" --label "inline $job gates" \
        <(printf '%s\n' ${roster[$job]}) <(printf '%s\n' "${names[@]}") ||
        fail "$job changed the canonical gate roster"
done

# The pins feed the lock: checkout plus one record per distinct composite revision.
mapfile -t distinct_pins < <(printf '%s\n' "${audit_pins[@]}" | sort -u)
expected_audit_lock=("$checkout")
for pin in "${distinct_pins[@]}"; do expected_audit_lock+=("$composites@$pin"); done
mapfile -t expected_audit_lock < <(printf '%s\n' "${expected_audit_lock[@]}" | sort -u)

standards_key="$standards@$standards_pin"
for name in governance rust-ci; do
    check "$lock" ".workflows[\".github/workflows/$name.yml\"] | ((length == 1) and (.[0] == \"$standards_key\"))" \
        "$name must lock its reusable under its own workflow path"
done
diff -u --label 'expected audit lock refs' --label 'locked audit refs' \
    <(printf '%s\n' "${expected_audit_lock[@]}") \
    <(yq -r '.workflows[".github/workflows/main-estate-audit.yml"][]' "$lock" | sort -u) ||
    fail 'the audit must lock checkout and every composite revision it pins'
check "$lock" ".dependencies[\"$checkout\"].commit == \"sha1-${checkout#*@}\"" \
    'audit checkout must resolve to the selected commit'
check "$lock" ".dependencies[\"$standards_key\"] | ((.owner_id == 297579217) and (.repo_id == 1116521501) and (.commit == \"sha1-$standards_pin\"))" \
    'standards must resolve to the current owner, original repository, and selected commit'
for pin in "${distinct_pins[@]}"; do
    check "$lock" ".dependencies[\"$composites@$pin\"] | ((.owner_id == 6759885) and (.repo_id == 1326697643) and (.commit == \"sha1-$pin\"))" \
        "audit composites at ${pin:0:7} must resolve to the renamed repository and selected commit"
done
check "$lock" '.dependencies | [keys[] | select(test("^hyperpolymath/cicd-suite@"))] | length == 0' \
    'obsolete cicd-suite records must be removed'

audit_key="$composites@$manifest_pin"  # manifest-check pulls the DEED and K9 validators

# Closure alone passes if an edge and its destination are both removed.
# These are required nested repositories of the migrated callers/composites.
check_nested() {
    local parent="$1" child="$2" edge
    edge=$(yq -r ".dependencies[\"$parent\"].uses[] | select(test(\"^$child@$sha\$\"))" "$lock")
    [[ $edge =~ ^$child@($sha)$ ]] || fail "$parent must lock a pinned nested dependency on $child"
    check "$lock" ".dependencies[\"$edge\"].commit == \"sha1-${BASH_REMATCH[1]}\"" \
        "$edge must have a dependency record for the selected commit"
}
for child in actions/cache actions/checkout denoland/setup-deno dtolnay/rust-toolchain \
    editorconfig-checker/action-editorconfig-checker erlef/setup-beam goto-bus-stop/setup-zig \
    oven-sh/setup-bun swatinem/rust-cache; do
    check_nested "$standards_key" "$child"
done
for child in hyperpolymath/deed-ecosystem hyperpolymath/k9-ecosystem; do
    check_nested "$audit_key" "$child"
done

check "$workflows/estate-rules.yml" '
    .jobs."estate-rules" |
    (((has("if") or has("continue-on-error")) | not)
    and ([.steps[] | select(.run == "bash tests/workflows/reusable_callers_startup_test.sh")
        | select((has("if") or has("continue-on-error")) | not)] | length == 1))
' 'Estate Rules must run the caller regression and propagate its failures'

# Exercise the guard itself with one change at a time. A fixture invocation
# runs only the assertions above so it cannot recursively run these controls.
if [[ $# -eq 0 ]]; then
    fixture=$(mktemp -d)
    trap 'rm -rf -- "$fixture"' EXIT
    cp -- "$lock" "$audit" "$workflows/"{governance,rust-ci,estate-rules}.yml "$fixture/"

    expect_rejection() {
        local file="$1" edit="$2" diagnostic="$3" output status=0
        yq -i "$edit" "$fixture/$file"
        output=$(bash "${BASH_SOURCE[0]}" "$fixture" 2>&1) || status=$?
        [[ $status == 1 && $output == *"FAIL: "*"$diagnostic"* ]] ||
            fail "expected $file fixture to fail with '$diagnostic' (exit $status): $output"
        cp -- "$workflows/$file" "$fixture/$file"
    }

    expect_rejection governance.yml '.jobs.governance.uses |= sub("@.*$", "@main")' \
        'governance must call its reusable workflow at a full SHA'
    expect_rejection main-estate-audit.yml '.on.pull_request.paths = ["docs/**"]' \
        'expected unfiltered main pushes/PRs'
    expect_rejection main-estate-audit.yml '.jobs.governance.steps[1].continue-on-error = true' \
        'every governance gate must use the cancellation/checkout guard only and keep normal failure behaviour'
    expect_rejection main-estate-audit.yml 'del(.jobs.advisory.steps[3])' \
        'advisory changed the canonical gate roster'
    expect_rejection main-estate-audit.yml 'del(.jobs.hygiene.steps[1].if)' \
        'every hygiene gate must use the cancellation/checkout guard only'
    expect_rejection actions.lock 'del(.dependencies[] | select(.repo_id == 1326697643).uses[])' \
        'must lock a pinned nested dependency on hyperpolymath/deed-ecosystem'
    expect_rejection estate-rules.yml '
        (.jobs."estate-rules".steps[] | select(.run == "bash tests/workflows/reusable_callers_startup_test.sh")).if = false
    ' 'Estate Rules must run the caller regression and propagate its failures'
fi

echo 'PASS: migrated reusable callers, inline estate audit, and startup lock records'
