#!/usr/bin/env bash
# Adapted from PalomarRegistry/PalomarTemplate commit
# cb5c79b69a740d2dc299071fc35994627050d77a (Apache-2.0), via the
# attributed bounded-wandering-palomar scripts/verify-comparator.sh.
# This owned wrapper never executes a sibling project's checker.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
unset LEAN_PATH
if [ "$(uname -s)" != Linux ]; then
  echo 'error: protected Comparator requires Linux and bubblewrap' >&2; exit 2
fi
for tool in bwrap lake lean python3; do
  command -v "$tool" >/dev/null || { echo "error: missing $tool" >&2; exit 2; }
done
python3 scripts/portable-verify-source.py --strict-config
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  [ -x "$prefix/bin/$tool" ] || { echo "error: missing bundled $tool" >&2; exit 2; }
done
mkdir -p .lake/portable-comparator verification
config=$(mktemp "$root/.lake/portable-comparator/config.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - "$prefix" "$config" <<'PY'
import json,sys
from pathlib import Path
prefix,destination=sys.argv[1:]
c=json.loads(Path('comparator.json').read_text(encoding='utf-8-sig'))
if 'external_kernels' in c:raise SystemExit('submitter external_kernels forbidden')
c.pop('enable_nanoda',None)
c['external_kernels']={'nanoda':[prefix+'/bin/nanoda_bin'],'con-ron':[prefix+'/bin/con-ron']}
Path(destination).write_text(json.dumps(c,indent=2)+'\n',encoding='utf-8')
PY
lake comparator --config "$config" 2>&1 | tee verification/protected-comparator.log
python3 scripts/portable-verify-source.py --strict-config
