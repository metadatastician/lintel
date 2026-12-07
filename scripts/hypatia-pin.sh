#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
#
# hypatia-pin.sh: read .github/hypatia.pin and print its pins as
# `ref=`, `otp=` and `elixir=` lines, the form $GITHUB_OUTPUT takes.
#
# This is the one reader of the pin file. The workflows append its output to
# $GITHUB_OUTPUT and use the step's outputs; the test reads it the same way.
# It fails, and prints nothing, if any line is not a comment, blank, or one
# of the three keys with a well-formed value, or if a key is missing or
# repeated. A value that reaches $GITHUB_OUTPUT has therefore been checked.
#
# Usage: scripts/hypatia-pin.sh [PIN_FILE]   (default: .github/hypatia.pin
#        under the repository that holds this script)
set -euo pipefail

pin_file="${1:-$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/.github/hypatia.pin}"
[[ -f "$pin_file" ]] || { echo "hypatia-pin: no pin file at $pin_file" >&2; exit 1; }

ref='' otp='' elixir=''
seen_ref=0 seen_otp=0 seen_elixir=0
line_no=0
while IFS= read -r line || [[ -n "$line" ]]; do
    line_no=$((line_no + 1))
    [[ -z "$line" || "$line" == \#* ]] && continue
    if [[ "$line" =~ ^HYPATIA_REF=([0-9a-f]{40})$ ]]; then
        ref="${BASH_REMATCH[1]}"; seen_ref=$((seen_ref + 1))
    elif [[ "$line" =~ ^HYPATIA_OTP=([0-9]+(\.[0-9]+)+)$ ]]; then
        otp="${BASH_REMATCH[1]}"; seen_otp=$((seen_otp + 1))
    elif [[ "$line" =~ ^HYPATIA_ELIXIR=([0-9]+(\.[0-9]+)+)$ ]]; then
        elixir="${BASH_REMATCH[1]}"; seen_elixir=$((seen_elixir + 1))
    else
        echo "hypatia-pin: $pin_file:$line_no: not a comment or a valid pin: $line" >&2
        exit 1
    fi
done < "$pin_file"

for key in ref otp elixir; do
    count_var="seen_$key"
    if [[ "${!count_var}" != 1 ]]; then
        echo "hypatia-pin: $pin_file: HYPATIA_${key^^} must appear exactly once (found ${!count_var})" >&2
        exit 1
    fi
done

printf 'ref=%s\notp=%s\nelixir=%s\n' "$ref" "$otp" "$elixir"
