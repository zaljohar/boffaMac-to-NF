#!/usr/bin/env bash
# Run from the unpacked release. This writes fresh logs under verification/.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version | grep 'version 4\.36\.0,'
export LEAN_ABORT_ON_PANIC=1
mode=${1:-rebuild}
case "$mode" in
  rebuild)
    lake build > verification/build.log 2>&1 || { tail -100 verification/build.log; exit 1; }
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
    INVENTORY_EXPORT="$PWD/verification/safe.txt" lean --trust=0 verification/Inventory.lean > verification/inventory.log 2>&1
    python3 verification/trace_check.py > verification/traces.log
    cd verification
    sha256sum -c freeze.sha256
    bash export.sh safe > safe-export.log
    bash export.sh endpoints > endpoints-export.log
    bash export.sh cmp > comparison-export.log
    sha256sum *.ndjson > rebuilt-exports.sha256
    unset LEAN_PATH
    ;;
  replay)
    cd verification
    sha256sum -c freeze.sha256
    sha256sum -c exports.sha256
    ;;
  *) echo "Usage: bash verify.sh [rebuild|replay]" >&2; exit 2 ;;
esac
python3 inspect_export.py endpoints.ndjson safe.ndjson > inspect.log
python3 inspect_export.py Challenge.ndjson Solution.ndjson Control.ndjson > comparison-inspect.log
for job in endpoints safe challenge cmp forbid; do
  bash replay.sh "$job"
done
python3 check_results.py
