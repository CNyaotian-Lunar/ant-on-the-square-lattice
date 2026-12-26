"""No network or package installation. Use prebuilt Lean and mathlib v4.24.0."""
from pathlib import Path
import sys,os,subprocess,tempfile,hashlib,shutil,re,time
ROOT=Path(__file__).resolve().parent
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
def run():
    start=time.monotonic()
    exe=shutil.which(os.environ.get("LEAN","lean"))
    require(exe,"set LEAN to the Lean 4.24.0 executable")
    version=subprocess.check_output([exe,'--version'],text=True)
    print(version.strip())
    require("version 4.24.0," in version,"Lean 4.24.0 required")
    entries=[]
    for row in (ROOT/'sources.sha256').read_text(encoding='utf8').splitlines():
        digest,name=row.split()
        require(re.fullmatch(r'[A-Za-z0-9_]+\.lean',name) and name not in entries,'bad module '+name)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'checksum '+name)
        entries.append(name)
    require(len(entries)==194 and entries[-1]=='PaperSpec.lean','wrong graph')
    with tempfile.TemporaryDirectory(prefix='ant-lean-') as tmp:
        D=Path(tmp)
        env=os.environ.copy()
        old=env.get('LEAN_PATH','')
        env['LEAN_PATH']=str(D)+(os.pathsep+old if old else '')
        def invoke(cmd,negative=False):
            p=subprocess.run([exe]+cmd,cwd=D,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
            log=p.stdout.decode('utf8',errors='replace')
            if negative:
                require(p.returncode!=0 and "(kernel) declaration type mismatch, 'Ant.Site.Paper.fullStatement'" in log and "True" in log,log[-1200:])
                print("EXPECTED REJECTION",log[-420:])
            else:
                require(p.returncode==0 and 'sorryAx' not in log and "uses 'sorry'" not in log,cmd[-1]+' '+log[-1400:])
            return log
        for j,name in enumerate(entries,1):
            shutil.copyfile(ROOT/name,D/name)
            print(j,name,round(time.monotonic()-start,2),flush=True)
            log=invoke(['-o',name[:-5]+'.olean',name])
        print(log)
        require("'Ant.Site.Paper.fullStatement' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,"axiom check")
        for name in ['ReplayAnt.lean','external.txt']:
            shutil.copyfile(ROOT/name,D/name)
        r=invoke(['--run','ReplayAnt.lean'])
        print(r,flush=True)
        require('PASS Ant.Site.Paper.fullStatement' in r,'no kernel success')
        invoke(['--run','ReplayAnt.lean','negative'],negative=True)
    print('VERIFIED',len(entries),'modules, seconds',round(time.monotonic()-start,2))
if __name__=='__main__': run()
