#!/usr/bin/env python3
"""Refresh public/config bytes only, refusing changes to the staged proof closure."""
import argparse,datetime,json,runpy
from pathlib import Path
C=runpy.run_path(str(Path(__file__).with_name('portable-common.py')))
p=argparse.ArgumentParser();p.add_argument('--stage',type=Path,required=True);p.add_argument('--project-root',type=Path,required=True);a=p.parse_args();r=a.stage.resolve();source=a.project_root.resolve();before=C['verify'](r);lock=C['read_json'](r/'portable-lock.json')
names=['Challenge.lean','Solution.lean','comparator.json','formalization.yaml'];data={n:(source/n).read_bytes() for n in names};seen=set();foundation=set()
def walk(m):
    if m.split('.')[0] in C['TRUSTED']:
        if m.split('.')[0] not in C['CORE']:foundation.add(m)
        return
    if m in seen:return
    if m not in lock['modules']:raise ValueError('new import requires explicit closure extension: '+m)
    rel=lock['modules'][m]['path'];text=(data[rel].decode('utf-8-sig') if rel in data else (r/rel).read_text(encoding='utf-8-sig'))
    seen.add(m)
    for dep in C['imports'](text):
        if dep=='Challenge':raise ValueError('proof imports Challenge')
        walk(dep)
walk('Solution');walk('Challenge')
if seen!=set(lock['modules']):raise ValueError('module closure changed; use a fresh stage rather than silently pruning sources')
for name,value in data.items():
    if (source/name).read_bytes()!=value:raise ValueError('source changed during refresh '+name)
# Preserve exact prior public/config bytes under owned verification, not in release sources.
out=r/'verification';out.mkdir(exist_ok=True);stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ');backup=out/('public-before-'+stamp);backup.mkdir()
for name,value in data.items():
    (backup/name).write_bytes((r/name).read_bytes());(r/name).write_bytes(value);lock['files'][name]=C['digest'](r/name)
for m in ['Challenge','Solution']:
    lock['modules'][m]['sha256']=lock['files'][m+'.lean'];lock['modules'][m]['imports']=C['imports']((r/(m+'.lean')).read_text(encoding='utf-8-sig'))
lock['foundation_imports']=sorted(foundation)
lock['public_refreshed_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();(r/'portable-lock.json').write_text(json.dumps(lock,indent=2)+'\n',encoding='utf-8')
after=C['verify'](r,strict=True);report={'before':before,'after':after,'unchanged_library_sources':len(seen)-2,'public_hashes':{n:lock['files'][n] for n in names},'build_or_comparator_replay_required':True}
(out/('public-refresh-'+stamp+'.json')).write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2))
