#!/usr/bin/env bash
# Run in verification/ with the build and Lean on the search path.
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_ABORT_ON_PANIC=1
case "$1" in
  endpoints|safe)
    if [[ $1 == endpoints ]]; then list=roots.txt; else list=safe.txt; fi
    readarray -t roots < "$list"
    leanexport BoffaMacLane -- "${roots[@]}" > "$1.ndjson"
    sha256sum "$1.ndjson" ;;
  cmp)
    read -ra prim < prim.txt
    readarray -t targets < <(python3 -c 'import json;print(*json.load(open("comparator.json"))["theorem_names"],sep="\n")')
    for unit in Challenge Solution Control; do
      lean --trust=0 -o "$unit.olean" "$unit.lean"
      leanexport "$unit" -- "${targets[@]}" "${prim[@]}" > "$unit.ndjson"
      sha256sum "$unit.ndjson"
    done ;;
  *) exit 1 ;;
esac
