#!/usr/bin/env bash
set -euo pipefail

build_flags=()
if [[ ${1-} == --no-build ]]; then
  build_flags=(--no-build)
  shift
fi

if [[ $# -ne 1 || ! $1 =~ ^(EffectiveVojta|TruncatedVojta|UnboundedVojta|MinimalFourTermException|ElementaryPositivity)$ ]]; then
  printf 'Usage: %s [--no-build] {EffectiveVojta|TruncatedVojta|UnboundedVojta|MinimalFourTermException|ElementaryPositivity}\n' "$0" >&2
  exit 2
fi

exporter=${LEAN4EXPORT:?Set LEAN4EXPORT to the absolute path to lean4export built with v4.34.1.}
if [[ $exporter != /* || ! -x $exporter ]]; then
  printf 'LEAN4EXPORT must be an absolute path to an executable.\n' >&2
  exit 2
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
config=../ComparatorChallenges/$1.json
challenge=$(jq -er '.challenge_module' "$config")
solution=$(jq -er '.solution_module' "$config")
exports=$(jq -er '(.theorem_names + .definition_names + .permitted_axioms)[]' "$config")
mapfile -t declarations <<< "$exports"

# Include the declarations with special meaning to the v4.36 kernel. Nat.gcd
# was not imported by the v4.34 prelude in every environment.
primitives=(Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow
  Nat.div Nat.mod Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
  Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk
  Char optParam autoParam semiOutParam outParam)

producer=(elan run leanprover/lean4:v4.34.1 lake)
checker=(elan run leanprover/lean4:v4.36.0 lake)
"${producer[@]}" "${build_flags[@]}" build "+$challenge" "+$solution"

work=$(mktemp -d "$PWD/.lake/comparator-exports.XXXXXXXX")
cleanup() {
  rm -f -- "$work/challenge.ndjson" "$work/solution.ndjson"
  rmdir -- "$work"
}
trap cleanup EXIT

"${producer[@]}" env "$exporter" "$challenge" Init.Data.Nat.Gcd -- \
  "${declarations[@]}" "${primitives[@]}" > "$work/challenge.ndjson"
"${producer[@]}" env "$exporter" "$solution" Init.Data.Nat.Gcd -- \
  "${declarations[@]}" "${primitives[@]}" > "$work/solution.ndjson"
"${checker[@]}" comparator --config="$config" \
  --challenge-from-export="$work/challenge.ndjson" \
  --solution-from-export="$work/solution.ndjson"
