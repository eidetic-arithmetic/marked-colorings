#!/usr/bin/env bash
# Run from the staged tree with the pinned dependencies installed.
set -euo pipefail
cd "$(dirname "$0")/../formal"
parts=(Audit{Neighborhood,ProductDual,SharpCurve,RootDemand,HalfMove,PlaneJump}.lean)
mapfile -t roots < <(awk '/^import / {print $2}' "${parts[@]}" | sort -u)
lake build "${roots[@]}"
mkdir -p .build
work=$(mktemp -d .build/prices.XXXXXXXX)
{ printf 'import %s\n' "${roots[@]}"; grep -h '^#print axioms ' "${parts[@]}"; } > "$work/Audit.lean"
lake env lean "$work/Audit.lean" > "$work/receipt"
python3 - "$work" <<'PY'
import re, sys
from pathlib import Path
work = Path(sys.argv[1])
wanted = re.findall(r"^#print axioms (\S+)", (work/'Audit.lean').read_text(), re.M)
result = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", (work/'receipt').read_text(), re.M)
if not wanted or [name for name, _ in result] != wanted:
    raise SystemExit('Audit entries differ from the requested declarations')
for name, entries in result:
    if entries and set(re.split(r',\s*', entries)) - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f'Unexpected dependencies for {name}')
print(f'Checked dependencies of {len(result)} declarations')
PY
ulimit -s 65536
lake env lean --run Replay.lean "${roots[@]}"
