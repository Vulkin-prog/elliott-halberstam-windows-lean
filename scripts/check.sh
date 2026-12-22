#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check_surface.py
lake build WindowSolution WindowChallenge
lake env lean --run scripts/Constants.lean
lake env lean scripts/Audit.lean | awk -v expected="$(grep -c '^#print axioms ' scripts/Audit.lean)" '
  {print}
  /does not depend on any axioms/ {count++}
  /depends on axioms: / {
    count++
    if ($0 !~ /depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$/)
      bad++
  }
  END {
    if (expected == 0 || count != expected || bad > 0) {
      print "Missing declarations or unexpected axioms" > "/dev/stderr"
      exit 1
    }
    print count " declarations audited"
  }'
