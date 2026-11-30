"""Source-lock validation shared by the owned portable tools (no Lean acceptance claim)."""
from pathlib import Path
import hashlib,json,re
TRUSTED=set('Mathlib Batteries Aesop Qq ProofWidgets LeanSearchClient ImportGraph Plausible Init Lean Std Lake'.split())
CORE=set('Init Lean Std Lake'.split())
AXIOMS={'propext','Quot.sound','Classical.choice'}
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read_json(p):return json.loads(Path(p).read_text(encoding='utf-8-sig'))
_lean_start=re.compile(r'/-|--|"')
_lean_comment=re.compile(r'/-|-/')
_lean_string=re.compile(r'"(?:[^"\\]|\\.)*"',re.S)
def code_only(s):
    out=[];i=0
    while True:
        token=_lean_start.search(s,i)
        if token is None:out.append(s[i:]);break
        j=token.start();out.append(s[i:j]);kind=token.group()
        if kind=='--':
            end=s.find('\n',token.end());i=len(s) if end<0 else end
        elif kind=='/-':
            depth=1;end=token.end()
            while depth:
                close=_lean_comment.search(s,end)
                if close is None:raise ValueError('unterminated Lean block comment')
                depth+=1 if close.group()=='/-' else -1;end=close.end()
            out.append(' '+'\n'*s[j:end].count('\n')+' ');i=end
        else:
            quoted=_lean_string.match(s,j)
            if quoted is None:raise ValueError('unterminated Lean string')
            end=quoted.end();out.append(' '+'\n'*s[j:end].count('\n')+' ');i=end
    return ''.join(out)

def imports(s):
    return [m for x in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)',code_only(s),re.M) for m in x.split() if m not in {'all'}]
_safe_directories=set()
def safe(root,relative):
    q=Path(relative)
    if q.is_absolute() or q.drive or '..' in q.parts or '\\' in relative or ':' in relative:raise ValueError('nonrelative path: '+relative)
    dest=root/q
    for parent in [dest.parent,*dest.parent.parents]:
        if parent==root.parent:break
        if parent not in _safe_directories:
            if parent.is_symlink():raise ValueError('symlink in locked path '+str(parent))
            _safe_directories.add(parent)
    if dest.is_symlink():raise ValueError('locked file is symlink '+relative)
    return dest
def public_theorems(p):
    return ['MCWDClassificationPalomar.'+n for n in re.findall(r'^theorem\s+(\w+)',code_only(p.read_text(encoding='utf-8-sig')),re.M)]
def verify(root,strict=False):
    root=Path(root).resolve();lock=read_json(root/'portable-lock.json')
    for f,sha in lock['files'].items():
        p=safe(root,f)
        if not p.is_file() or digest(p)!=sha:raise ValueError('source-lock mismatch: '+f)
    if sorted(p.name for p in root.glob('*.lean'))!=['Challenge.lean','Solution.lean']:raise ValueError('top-level Lean layout differs')
    config=read_json(root/'comparator.json');actual=public_theorems(root/'Solution.lean')
    if config.get('challenge_module')!='Challenge' or config.get('solution_module')!='Solution':raise ValueError('unexpected public modules')
    if set(config.get('permitted_axioms',[]))!=AXIOMS:raise ValueError('nonstandard permitted axioms')
    if 'external_kernels' in config:raise ValueError('submitter external_kernels forbidden')
    missing=sorted(set(actual)-set(config.get('theorem_names',[])));extra=sorted(set(config.get('theorem_names',[]))-set(actual))
    if strict and (missing or extra):raise ValueError('comparator theorem selection mismatch: missing='+str(missing)+' extra='+str(extra))
    seen=set();active=set()
    def walk(m):
        if m.split('.')[0] in TRUSTED:return
        if m in active:raise ValueError('cyclic imports at '+m)
        if m in seen:return
        p=safe(root,lock['modules'][m]['path'])
        if not p.is_file():raise ValueError('unresolved source '+m)
        active.add(m);text=p.read_text(encoding='utf-8-sig');clean=code_only(text)
        if m!='Challenge' and re.search(r'\b(sorry|admit|axiom|native_decide)\b',clean):raise ValueError('admission token in '+m)
        for im in imports(text):
            if im=='Challenge':raise ValueError('proof imports Challenge: '+m)
            walk(im)
        active.remove(m);seen.add(m)
    walk('Solution');walk('Challenge')
    # The source inventory includes statement-only companions and the separately
    # proved section interfaces, beyond the selected introduction entry.
    for m,entry in lock['modules'].items():
        text=safe(root,entry['path']).read_text(encoding='utf-8-sig')
        clean=code_only(text)
        statement_only=m=='Challenge' or m.startswith('StatementSections.')
        if not statement_only and re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by)\b',clean):
            raise ValueError('admission or unsafe implementation token in '+m)
        actual_imports=imports(text)
        if actual_imports!=entry['imports']:raise ValueError('import inventory mismatch: '+m)
        for dep in actual_imports:
            if dep.split('.')[0] not in TRUSTED and dep not in lock['modules']:
                raise ValueError('unresolved source import: '+m+' -> '+dep)
            if not statement_only and (dep=='Challenge' or dep.startswith('StatementSections.')):
                raise ValueError('proof imports statement-only module: '+m+' -> '+dep)
    return {'source_modules':len(lock['modules']),'selected_dependency_modules':len(seen),'public_theorems':len(actual),'comparator_missing':missing,'comparator_extra':extra,'static_source_check_only':True,'source_lock_sha256':digest(root/'portable-lock.json')}
