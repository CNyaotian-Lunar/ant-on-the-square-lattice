from pathlib import Path
from collections import Counter
import hashlib, sys, subprocess, re
root=Path(__file__).resolve().parent
def require(test,what):
    if not test: raise ValueError(what)
manifest={}
for l in (root/'SHA256SUMS').read_text(encoding='utf-8-sig').splitlines():
    h,n=l.split('  ')
    f=(root/n).resolve()
    require(f.is_relative_to(root) and n not in manifest,n)
    require(hashlib.sha256(f.read_bytes()).hexdigest()==h,n)
    manifest[n]=h
print('Hashes verified:',len(manifest),flush=True)
for name in ['examples','exchange','exact','flow','poles','endpoint','cuts','fresh','strip','endcount']:
    if name+'.py' not in manifest:
        raise ValueError(name)
        continue
    out=subprocess.check_output([sys.executable,'-B',name+'.py'],cwd=root,text=True,timeout=150)
    require(out.strip()==(root/(name+'.expected')).read_text(encoding='utf-8-sig').strip(),name)
    print(name,'PASS',flush=True)
def check(path):
    lines=[l for l in path.read_text(encoding='utf-8-sig').splitlines() if '--root=' not in l and l.strip()]
    require(lines[-1]=='PASS',path)
    for n,h in manifest.items():
        if n.endswith('.lean'): require(h+' '+Path(n).name in lines,n)
    for l in lines:
        require(not re.search(r'sorryAx|error:|warning:',l),l)
    groups=re.findall(r'depends on axioms:\s*\[([^\]]+)\]','\n'.join(lines))
    require(groups,'missing axiom reports')
    for g in groups:
        require(set(g.replace(' ','').split(',')) <= {'Classical.choice','propext','Quot.sound'},g)
    print(path.name,len(groups),'axiom reports')
    return Counter(lines)
reference=check(root/'joint.expected')
if len(sys.argv)>1:
    require(reference==check(Path(sys.argv[1])),'different log lines')
    print('Rebuild log matches up to line order and dependency paths')
