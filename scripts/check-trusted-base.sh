#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
#
# check-trusted-base.sh: the prover's trusted base and the Agda input set of
# the receipt, against what Agda itself reports (PROOF-POLICY §8.4, §8.5.1).
#
# The import cone of src/Lintel/All.agda includes modules that Agda supplies,
# such as Agda.Primitive.  Some declare primitives by postulate, and --safe
# accepts them.  Such a postulate is admissible only if the receipt lists it by
# name with its binding, and the gate checks that exact list.  This script:
#   1. runs the standard's shared gate, scripts/check-agda-trusted-base.sh
#      (pinned by scripts/grade-receipt.sh, with its reader tools/agda-postulates
#      built from the same standards commit by `grade-receipt.sh --build-reader`).
#      It type-checks the root under the gate's flags, reads the postulates
#      Agda itself reports for the cone (no lexical scan of Agda source),
#      refuses any postulate in a Lintel or secret-types module, and requires
#      the prover's postulates to be exactly the receipt's trusted base
#      (`grade-receipt.sh --trusted-base`, from proof_trusted_base in
#      scripts/proof-flags.sh).  Its controls run in the standard; a live
#      control runs here on every call;
#   2. requires the receipt's Agda input set to be exactly the cone that gate
#      reported: the Lintel modules of `grade-receipt.sh --inputs agda`, and
#      the secret-types modules of `grade-receipt.sh --sibling-cone`.
# Any difference fails.  A prover pin bump that changes the list fails here
# until proof_trusted_base is updated and the receipt is earned again.
#
# Needs agda (the pinned version), the secret-types checkout
# (scripts/fetch-siblings.sh), the pinned standards files
# (scripts/grade-receipt.sh --fetch-standards) and the reader built from the
# same commit (scripts/grade-receipt.sh --build-reader; AGDA_POSTULATES
# overrides where it is found).
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LC_ALL=C
. scripts/proof-flags.sh
st="${SECRET_TYPES_SRC:-${DEPENDENCIES_DIR:-_build/dependencies}/secret-types/src}"
root=src/Lintel/All.agda
gate=_build/standards/scripts/check-agda-trusted-base.sh
work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT
[[ -d "$st" ]] || { echo "ERROR: secret-types sources not found at $st (run scripts/fetch-siblings.sh)" >&2; exit 1; }
[[ -f "$gate" ]] || { echo "ERROR: $gate is missing (run bash scripts/grade-receipt.sh --fetch-standards)" >&2; exit 1; }
export AGDA_POSTULATES="${AGDA_POSTULATES:-$PWD/_build/standards/reader/bin/agda-postulates}"
[[ -x "$AGDA_POSTULATES" ]] || { echo "ERROR: the trusted-base reader $AGDA_POSTULATES is missing (run bash scripts/grade-receipt.sh --build-reader)" >&2; exit 1; }

# 1. The shared gate, on the list the receipt writes.  grade-receipt.sh checks
# the sha256 of every pinned standards file before it runs, so a failure there
# stops here too.
bash scripts/grade-receipt.sh --trusted-base > "$work/declared" \
  || { echo 'FAIL: grade-receipt.sh --trusted-base failed' >&2; exit 1; }
mapfile -t flags < <(proof_flags)
bash "$gate" --root "$root" --include src --include "$st" \
  --expect "$work/declared" --cone-out "$work/cone" -- "${flags[@]}"

# 2. The receipt's Agda input set, from the hooks the receipt is written with.
bash scripts/grade-receipt.sh --inputs agda | grep -E '\.agda$' | sort > "$work/scan-home" \
  || { echo 'FAIL: grade-receipt.sh --inputs agda failed' >&2; exit 1; }
bash scripts/grade-receipt.sh --sibling-cone | sort > "$work/scan-import" \
  || { echo 'FAIL: grade-receipt.sh --sibling-cone failed' >&2; exit 1; }
: > "$work/cone-home"; : > "$work/cone-import"
while IFS= read -r m; do
  rel="${m//.//}.agda"
  if [[ -f "src/$rel" ]]; then printf 'src/%s\n' "$rel" >> "$work/cone-home"
  elif [[ -f "$st/$rel" ]]; then printf 'src/%s\n' "$rel" >> "$work/cone-import"; fi
done < "$work/cone"
sort -o "$work/cone-home" "$work/cone-home"; sort -o "$work/cone-import" "$work/cone-import"
for part in home import; do
  if ! diff -u "$work/cone-$part" "$work/scan-$part"; then
    echo "FAIL: the receipt's Agda input set ($part) differs from the cone agda --dependency-graph reports" >&2
    exit 1
  fi
done
echo "PASS: the receipt's Agda input set equals the cone Agda reports ($(wc -l < "$work/cone-home" | tr -d ' ') Lintel, $(wc -l < "$work/cone-import" | tr -d ' ') secret-types modules)"
