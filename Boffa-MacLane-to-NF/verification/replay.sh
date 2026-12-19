#!/usr/bin/env bash
# No project code is run by the replay steps. Lake sandboxes its checkers.
set -eu
export LEAN_ABORT_ON_PANIC=1
if [[ ! -d /run/user && -z "${COMPARATOR_BWRAP:-}" ]]; then
  export COMPARATOR_BWRAP="$PWD/bwrap-private-run"
fi
record() {
  local log=$1 status=0
  shift
  echo "+ $*" > "$log.log"
  "$@" >> "$log.log" 2>&1 || status=$?
  echo "exit $status" >> "$log.log"
  tail -n 6 "$log.log"
  return "$status"
}
case "$1" in
  endpoints|safe)
    record "$1-paranoid" lake check --paranoid "--from-export=$1.ndjson"
    record "$1-strict" nanoda_bin "strict$([[ $1 = safe ]] && echo -safe).json"
    ;;
  challenge)
    record challenge-paranoid lake check --paranoid --from-export=Challenge.ndjson
    ;;
  cmp)
    record comparison lake comparator --paranoid --challenge-from-export=Challenge.ndjson --solution-from-export=Solution.ndjson
    if record negative lake comparator --challenge-from-export=Challenge.ndjson --solution-from-export=Control.ndjson; then
      echo 'Invalid comparison was accepted' >&2
      exit 1
    fi
    grep -F "theorem statement do not match: 'Frozen.concrete'" negative.log
    ;;
  forbid)
    if record forbidden nanoda_bin forbidden.json; then
      echo 'Forbidden axiom was accepted' >&2
      exit 1
    fi
    grep -Ei 'axiom.*(permit|allow)|(permit|allow).*axiom' forbidden.log
    ;;
  *) exit 1 ;;
esac
