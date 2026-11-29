#!/usr/bin/env bash
# Usage: ./recheck.sh /path/to/pequalnp-proofs
set -eu
if [ "$#" -ne 1 ]; then
    echo "Usage: $0 /path/to/pequalnp-proofs" >&2
    exit 2
fi
bundle=$(cd -- "$(dirname -- "$0")" && pwd)
project=$(cd -- "$1/lean" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export ELAN_TOOLCHAIN=$(cat "$project/lean-toolchain")
deps=$(cd "$project" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$deps"
check() {
    local input="$1" name
    name=$(basename "$input" .lean)
    if test -s "$build/$name.olean"; then return; fi
    echo "Checking $name"
    (cd "$(dirname "$input")" && lean -j 2 -o "$build/$name.olean" "$name.lean")
}
check "$bundle/CycleLeaves.lean"
check "$bundle/ShortTheta.lean"
check "$bundle/census/Padding.lean"
check "$bundle/census/Theta233Lower.lean"
check "$bundle/census/SmallLower.lean"
check "$bundle/census/SmallGraphs.lean"
while read -r module; do
    check "$bundle/census/$module.lean"
done < "$bundle/census/modules.txt"
check "$bundle/census/Audit.lean"
python3 "$bundle/verify_census.py"
