#!/usr/bin/env bash
# Regenerate the Lean imports of the CryptoVerif traces of this package and compare them with the committed modules.
#
# For each model of the table below, checks the sha256 of its trace, runs scripts/cv2lean/emit.py
# on it into a temporary directory and diffs the result against the committed directory, leaving
# out the hand modules of the row. Exit 0 when every model matches, 1 on a difference, 2 when a
# trace is missing or has another hash. Needs neither CryptoVerif nor Lean.
#
# Usage: scripts/cv-import-check.sh [--update [MODEL]]
#   --update   write the regenerated modules into the committed directories instead of diffing,
#              for every model or for MODEL only.
#
# Inputs beside each import, read when present: steps-open.tsv (the instructions whose steps the
# checker refuses, --steps-open), families.tsv (the games that differ only in the body of one
# oracle, --families), wfb-open.txt (a comma list of the games emitted without a wfB theorem,
# --wfb-open; lines starting with `#` give the reasons). The equivalences are those of scripts/cv2lean/equivs.tsv.
#
# A trace path starting with `repo:` is relative to the repository root; one starting with `ext:`
# is relative to CV_TRACES (default: the directory cv-export beside the repository), for the
# traces that are not committed.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TRACES="${CV_TRACES:-$ROOT/../cv-export}"
UPDATE=0
ONLY=""
if [[ "${1:-}" == "--update" ]]; then
  UPDATE=1
  ONLY="${2:-}"
fi

# model | trace | trace sha256 | Lean prefix | output directory | emitter flags
#   | coding of the closed instance and its module (CONST:MODULE, may be empty)
#   | hand modules beside the emitted ones (space-separated basename patterns, left out of the diff)
D=CatCryptCore/Crypto/CryptoVerifLogic/Import
MODELS=(
  "FDH|repo:$D/FDH/fdh.trace.json|5e03fde0d67701c1097fcd5e04c9d0d841fcf0e05f1c5a674bcedcc8aaa2bb37|fdhCv|$D/FDH||CatCrypt.GameLang.CodeTest.fdhCoding:CatCryptCore.GameLang.CodeTest|OwSig.lean TabSig.lean RomEquiv.lean"
  "HPKEBase|repo:$D/HPKEBase/hpke.base.trace.json|c6bff29c2c28a4e8aa02fa215f531941545f771ff6b26965962189a67eeb68da|hpkeCv|$D/HPKEBase||CatCrypt.GameLang.CodeTest.hpkeCoding:CatCryptCore.GameLang.CodeTest|"
)

status=0
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for row in "${MODELS[@]}"; do
  IFS='|' read -r model trace sha prefix out flags coding hand <<<"$row"
  [[ -n "$ONLY" && "$ONLY" != "$model" ]] && continue
  case "$trace" in
    repo:*) tpath="$ROOT/${trace#repo:}" ;;
    ext:*) tpath="$TRACES/${trace#ext:}" ;;
    *) echo "cv-import-check: trace $trace has no repo: or ext: prefix" >&2; exit 2 ;;
  esac
  if [[ ! -f "$tpath" ]]; then
    echo "cv-import-check: missing trace $tpath (set CV_TRACES)" >&2
    exit 2
  fi
  got="$(sha256sum "$tpath" | cut -d' ' -f1)"
  if [[ "$got" != "$sha" ]]; then
    echo "cv-import-check: trace $tpath has sha256 $got, the table states $sha" >&2
    exit 2
  fi
  ns="CatCrypt.Crypto.CryptoVerifLogic.Import.$model"
  dest="$tmp/$model"
  [[ $UPDATE -eq 1 ]] && dest="$ROOT/$out"
  args=()
  [[ -f "$ROOT/$out/steps-open.tsv" ]] && args+=(--steps-open "$ROOT/$out/steps-open.tsv")
  [[ -f "$ROOT/$out/families.tsv" ]] && args+=(--families "$ROOT/$out/families.tsv")
  [[ -f "$ROOT/$out/wfb-open.txt" ]] &&
    args+=(--wfb-open "$(grep -v '^#' "$ROOT/$out/wfb-open.txt" | tr -d ' \n')")
  [[ -n "${coding:-}" ]] && args+=(--coding "$coding")
  read -r -a fl <<<"${flags:-}"
  args+=("${fl[@]}")
  python3 -I "$ROOT/scripts/cv2lean/emit.py" "$tpath" --model "$model" \
    --prefix "$prefix" --namespace "$ns" --module-root "CatCryptCore.Crypto.CryptoVerifLogic.Import.$model" --core-imports --out "$dest" "${args[@]}" >/dev/null
  if [[ $UPDATE -eq 0 ]]; then
    excl=(-x '*.json' -x '*.tsv' -x '*.txt')
    read -r -a hm <<<"${hand:-}"
    for h in "${hm[@]}"; do excl+=(-x "$h"); done
    if ! diff -ru "${excl[@]}" "$ROOT/$out" "$dest"; then
      echo "cv-import-check: $model differs from its trace" >&2
      status=1
    else
      echo "cv-import-check: $model matches its trace"
    fi
  fi
done
exit $status
