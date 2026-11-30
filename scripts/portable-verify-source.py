#!/usr/bin/env python3
"""Verify the portable source lock; this is not a kernel/comparator check."""
import argparse,json,runpy
from pathlib import Path
C=runpy.run_path(str(Path(__file__).with_name('portable-common.py')))
p=argparse.ArgumentParser();p.add_argument('--stage',type=Path,default=Path(__file__).resolve().parent.parent);p.add_argument('--strict-config',action='store_true');a=p.parse_args()
print(json.dumps(C['verify'](a.stage,a.strict_config),indent=2))
