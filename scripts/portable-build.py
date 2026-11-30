#!/usr/bin/env python3
"""Build the isolated source closure without personal LEAN_PATH or copied proof objects."""
import argparse,json,os,re,runpy,subprocess,time,platform
from pathlib import Path
C=runpy.run_path(str(Path(__file__).with_name('portable-common.py')))
p=argparse.ArgumentParser();p.add_argument('--stage',type=Path,default=Path(__file__).resolve().parent.parent);p.add_argument('--lake',default='lake');p.add_argument('--lean',default='lean');p.add_argument('--resume-owned-build',action='store_true');a=p.parse_args();r=a.stage.resolve();before=C['verify'](r)
existing=list((r/'.lake/build/lib/lean').rglob('*.olean'))
if existing and not a.resume_owned_build:raise SystemExit('owned build objects already exist; use --resume-owned-build for a deliberate source recheck')
env=os.environ.copy();env.pop('LEAN_PATH',None);env.pop('LEAN_SRC_PATH',None);out=r/'verification';out.mkdir(exist_ok=True)
version=subprocess.run([a.lean,'--version'],cwd=r,env=env,capture_output=True,text=True,check=True).stdout.strip()
expected=C['read_json'](r/'portable-lock.json')['lean_toolchain'].split(':v')[-1]
if expected not in version:raise SystemExit('wrong Lean toolchain: '+version)
cmd=[a.lake,'--no-cache','--fail-fast','build','Challenge','Solution'];report={'command':cmd,'platform':platform.platform(),'lean_version':version,'source_before':before,'ambient_LEAN_PATH_removed':True,'started_unix':time.time(),'protected_linux_comparator':False,'initial_owned_nonfoundation_oleans':len(existing),'resume_owned_build':a.resume_owned_build}
with (out/'build.log').open('w',encoding='utf-8') as log:result=subprocess.run(cmd,cwd=r,env=env,stdout=log,stderr=subprocess.STDOUT)
if result.returncode==0:
    config=C['read_json'](r/'comparator.json');names=config['theorem_names']+config.get('definition_names',[])
    audit=out/'PortablePublicAxioms.lean';audit.write_text('import Solution\n'+'\n'.join('#print axioms '+n for n in names)+'\n',encoding='utf-8')
    ax=subprocess.run([a.lake,'env',a.lean,str(audit)],cwd=r,env=env,capture_output=True,text=True,encoding='utf-8',errors='replace')
    (out/'public-axioms.log').write_text(ax.stdout+ax.stderr,encoding='utf-8')
    checked=[];bad=[]
    for name in names:
        m=re.search(re.escape("'"+name+"'")+r' depends on axioms:\s*\[([^]]*)\]',ax.stdout)
        if m:
            used={v.strip() for v in m.group(1).split(',') if v.strip()}
            if not used<=C['AXIOMS']:bad.append({'name':name,'axioms':sorted(used)})
            checked.append(name)
        elif "'"+name+"' does not depend on any axioms" in ax.stdout:checked.append(name)
        else:bad.append({'name':name,'missing_audit_output':True})
    report['public_axioms']={'exit_code':ax.returncode,'checked':len(checked),'requested':len(names),'violations':bad}
    if ax.returncode or bad:result.returncode=1
report.update(exit_code=result.returncode,finished_unix=time.time(),source_after=C['verify'](r));(out/'build.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2));raise SystemExit(result.returncode)
