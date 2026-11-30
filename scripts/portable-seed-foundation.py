#!/usr/bin/env python3
"""Optional offline SOURCE checkout seed: shallow git object transfer, never oleans.

Reads existing public foundation repositories only; each owned checkout is set to
its locked public remote. No alternates, hardlinks, worktree copying or sibling
checker is used. Public git pins remain the authority, not sibling build state.
"""
import argparse,json,os,runpy,subprocess,time
from pathlib import Path
C=runpy.run_path(str(Path(__file__).with_name('portable-common.py')))
p=argparse.ArgumentParser();p.add_argument('--stage',type=Path,required=True);p.add_argument('--source-packages',type=Path,required=True);p.add_argument('--git',default='git');p.add_argument('--only',action='append');a=p.parse_args()
r=a.stage.resolve();C['verify'](r);lock=C['read_json'](r/'portable-lock.json');env=os.environ.copy();env.pop('LEAN_PATH',None)
out=r/'verification';out.mkdir(exist_ok=True);report={'source_only':True,'no_working_proof_objects_copied':True,'no_sibling_mutations':True,'started_unix':time.time(),'packages':[]}
with (out/'foundation-source-seed.log').open('a',encoding='utf-8') as log:
 def run(args,cwd=None):
    log.write('RUN '+repr(args)+'\n');log.flush()
    q=subprocess.run([a.git,*args],cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log.write(q.stdout);log.flush()
    if q.returncode:raise RuntimeError('git failed: '+repr(args)+'\n'+q.stdout[-2000:])
    return q.stdout.strip()
 for package in lock['foundation_packages']:
    name=package['name'];rev=package['rev']
    if a.only and name not in a.only:continue
    source=(a.source_packages/name).resolve();dest=r/'.lake/packages'/name
    if dest.exists():raise RuntimeError('refusing existing owned checkout '+str(dest))
    if run(['--no-optional-locks','rev-parse','HEAD'],source)!=rev:raise RuntimeError('source HEAD differs from pin '+name)
    dest.parent.mkdir(parents=True,exist_ok=True)
    run(['clone','--depth','1','--no-local','--no-checkout',str(source),str(dest)])
    run(['checkout','--detach',rev],dest);run(['remote','set-url','origin',package['url']],dest)
    if run(['rev-parse','HEAD'],dest)!=rev:raise RuntimeError('owned pin mismatch')
    if run(['status','--porcelain'],dest):raise RuntimeError('owned checkout is dirty')
    if (dest/'.git/objects/info/alternates').exists():raise RuntimeError('unexpected git object alternate')
    if (dest/'.lake').exists() or next(dest.rglob('*.olean'),None):raise RuntimeError('unexpected compiled object in source tree')
    report['packages'].append({'name':name,'rev':rev,'public_remote':package['url'],'shallow_source_checkout':True,'working_tree_clean':True})
    print('Seeded SOURCE ONLY '+name,flush=True)
report.update(finished_unix=time.time(),post_source_check=C['verify'](r));(out/'foundation-source-seed.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2))
