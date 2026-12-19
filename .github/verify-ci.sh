#!/usr/bin/env bash
# Run from the repository root. The checkout remains the immutable reference.
set -euo pipefail
mode=${1:?Choose replay or rebuild}
[[ $mode == replay || $mode == rebuild ]]
: "${RUNNER_TEMP:?}" "${REPORT:?}"
root=$PWD
src=$root/Boffa-MacLane-to-NF
ref=$src/verification
work=$(mktemp -d "$RUNNER_TEMP/boffa.XXXXXXXX")
mkdir -p "$work/verification" "$REPORT/logs"
lean --version
lake --version
bwrap --version

# Start without any old replay outputs, including on a failed run.
cp -a "$src"/*.lean "$src"/{StrictHomogeneity,lean-toolchain,lakefile.toml,lake-manifest.json,SHA256SUMS,verify.sh} "$work/"
cp -a "$ref"/*.{lean,sh,py,json,sha256} "$ref"/{bwrap-private-run,roots.txt,prim.txt} "$work/verification/"
cd "$work"
collect_logs() {
  local path
  for path in verification/*.log; do
    [[ -f $path ]] || continue
    case "$mode:$path" in
      replay:verification/build.log|replay:verification/inventory.log|replay:verification/traces.log) continue ;;
    esac
    cp "$path" "$REPORT/logs/"
  done
}
trap collect_logs EXIT

if [[ $mode == rebuild ]]; then
  # Fetch only the dependency closure of the project's Mathlib imports.
  lake exe cache get Mathlib.Tactic Mathlib.ModelTheory.Satisfiability > "$REPORT/cache.log" 2>&1
else
  # The evidence checker also validates these three archived build records.
  cp "$ref"/*.ndjson "$ref"/{safe.txt,build.log,inventory.log,traces.log} verification/
fi
bash verify.sh "$mode"
(
  cd verification
  sha256sum -c "$ref/freeze.sha256"
  sha256sum -c "$ref/exports.sha256"
  sha256sum *.ndjson > "$REPORT/exports.sha256"
)
if [[ $mode == rebuild ]]; then
  python3 "$root/evidence/check_build.py" > "$REPORT/build-check.log"
  python3 "$root/evidence/typecheck.py" "$ref" verification > "$REPORT/signatures.log"
fi

# inspect_export.py has checked that every selected root is a theorem in both exports.
grep '^BoffaAudit\.' verification/roots.txt > "$REPORT/audits.txt"
[[ $(wc -l < "$REPORT/audits.txt") -eq 7 ]]
for audit in language axiom_fidelity schemes single_automorphism recursion dependencies syntactic; do
  grep -Fxq "BoffaAudit.$audit" "$REPORT/audits.txt"
done
cp "$ref"/{comparator.json,freeze.sha256,Challenge.lean} "$REPORT/"
cp "$root/evidence/REPORT.md" "$REPORT/archived-rebuild.md"

{
  if [[ $mode == rebuild ]]; then
    echo "Built 42 modules from source and compared all 17 theorem types. All five regenerated exports match the release hashes."
  else
    echo "Replayed the five archived exports. The build, dependency inventory and compilation traces come from the archived rebuild."
  fi
  cat <<'MD'

## Five verification locks passed

| Check | Evidence in logs/ |
| --- | --- |
| Lake comparator, 17 frozen statements | comparison.log, negative.log |
| Lean paranoid kernel | endpoints-paranoid.log, safe-paranoid.log |
| con-leche in verified mode | endpoints-paranoid.log, safe-paranoid.log |
| con-ron in verified mode | endpoints-paranoid.log, safe-paranoid.log |
| Lean4Lean and strict NanoDa | safe-paranoid.log, endpoints-strict.log, safe-strict.log, forbidden.log |

Both negative controls were rejected as expected. One changes the main statement and the other forbids all axioms.

## Seven formal audit theorems replayed

The selected and full exports contain the following theorems. The kernel checks cover both exports.
MD
  echo
  sed 's/^/- /' "$REPORT/audits.txt"
  echo
  echo "See archived-rebuild.md for the original semantic review and the scope of the conditional consistency result."
} > "$REPORT/checks.md"
