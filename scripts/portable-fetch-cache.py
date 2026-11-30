#!/usr/bin/env python3
"""Fetch only the pinned public foundation cache into this owned stage."""
import argparse,json,os,runpy,subprocess,time
from pathlib import Path
C=runpy.run_path(str(Path(__file__).with_name('portable-common.py')))
p=argparse.ArgumentParser();p.add_argument('--stage',type=Path,default=Path(__file__).resolve().parent.parent);p.add_argument('--lake',default='lake');a=p.parse_args();r=a.stage.resolve();C['verify'](r)
lock=C['read_json'](r/'portable-lock.json');env=os.environ.copy();env.pop('LEAN_PATH',None);env['MATHLIB_CACHE_DIR']=str(r/'.lake/foundation-downloads')
out=r/'verification';out.mkdir(exist_ok=True)
cmd=[a.lake,'exe','cache','get',*lock['foundation_imports']]
report={'command':cmd,'working_directory':'.','ambient_LEAN_PATH_removed':True,'only_public_pinned_foundation_cache':True,'started_unix':time.time()}
with (out/'foundation-cache.log').open('w',encoding='utf-8') as log:
    result=subprocess.run(cmd,cwd=r,env=env,stdout=log,stderr=subprocess.STDOUT)
report['exit_code']=result.returncode;report['finished_unix']=time.time();report['post_source_check']=C['verify'](r)
(out/'foundation-cache.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2));raise SystemExit(result.returncode)
