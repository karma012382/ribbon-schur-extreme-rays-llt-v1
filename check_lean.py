"""Rebuild the general proofs in independent directories."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import hashlib, os, sys, shutil, re, json, subprocess as sp

root=Path(__file__).resolve().parent
low=0x4000 if os.name=='nt' else 0
def require(ok,*details):
    if not ok:raise ValueError(details)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
    prefix=Path(sp.check_output(['lean','--print-prefix'],cwd=root,creationflags=low).decode().strip())
    base=root/'lean'
    expected={p[:-6].replace('/','.'):h for h,p in (line.split() for line in (base/'expected.sha256').read_text().splitlines())}
    paths={'.'.join(f.relative_to(base/'src').with_suffix('').parts):f for f in (base/'src').rglob('*.lean')}
    require(set(paths)==set(expected) and len(paths)==59,'modules')
    deps={}
    names=[]
    for m,f in sorted(paths.items()):
        text=f.read_text(encoding='utf8')
        deps[m]=set(re.findall(r'^import (\S+)',text,re.M))-{'Init'}
        ns=[]
        for line in text.splitlines():
            if line.startswith('namespace '):ns.append(line.split()[1])
            if line.startswith('end '):ns.pop()
            if line.startswith('theorem '):names.append('.'.join(ns+[line.split()[1].rstrip(':')]))
    require(len(set(names))==len(names)==1068,len(names))
    leaves=sorted(set(paths).difference(*deps.values()))
    print('Leaves',leaves,'theorems',len(names),flush=True)
    def side(d):
        shutil.copytree(base/'src',d)
        env=dict(os.environ,LEAN_PATH=str(d),LEAN_NUM_THREADS='1')
        def run(tool,*args,rc=0):
            exe=shutil.which(tool,path=str(prefix/'bin')) or shutil.which(tool)
            res=sp.run([exe,*args],env=env,cwd=d,capture_output=True,creationflags=low)
            msg=(res.stdout+res.stderr).decode('utf8','replace')
            require(res.returncode==rc,tool,args[:2],msg[:1500],msg[-500:])
            return msg,res.stdout
        require('version 4.37.1' in run('lean','--version')[0],'version')
        def compile(m):
            rel=m.replace('.','/')
            run('lean','-j1','-o',rel+'.olean',rel+'.lean')
            h=digest(d/(rel+'.olean'))
            require(h==expected[m],m,h,expected[m])
        done=set()
        with ThreadPoolExecutor(5) as pool:
            while len(done)<len(paths):
                ready=sorted(m for m in paths if m not in done and deps[m]<=done)
                require(ready,'imports')
                list(pool.map(compile,ready))
                done.update(ready)
        print(d.name,'expected objects 45+14 OK',flush=True)
        if '--force-fail' in sys.argv:
            f=d/'RibbonSharp/Difference.lean'
            s=f.read_text(encoding='utf8')
            old='(count X R:Int)-(count Y R:Int)=sign (i+1) := by'
            require(s.count(old)==1,'mutation site')
            f.write_text(s.replace(old,old.replace('(i+1)','i')),encoding='utf8')
            require('error:' in run('lean','-j1','RibbonSharp/Difference.lean',rc=1)[0],'mutation')
            print('REJECT unit sign EXIT=1')
            return
        imports=''.join('import '+m+'\n' for m in leaves)
        for script in ['AxScan','Probe','All']:
            src=imports+((base/(script+'.lean')).read_text(encoding='utf8') if script!='All' else ''.join('#print axioms '+n+'\n' for n in names))
            (d/(script+'.lean')).write_text(src,encoding='utf8')
            msg=run('lean','-j1',script+'.lean')[0]
            require('depends on axioms' not in msg,'axioms',script)
            if script=='AxScan':
                print([s for s in msg.splitlines() if 'ROOTS=' in s],flush=True)
                require(all(s in msg for s in ('AXIOMS=[]','ODD=[]','DIRTY=[]')),msg[:500])
            if script=='All':require(msg.count('does not depend on any axioms')==len(names),'reports')
        run('leanchecker',*leaves)
        files=[]
        for j in range(0,len(names),450):
            data=run('leanexport',*leaves,'--',*names[j:j+450])[1]
            require(data and b'"axiom"' not in data,'export')
            (d/'proof.ndjson').write_bytes(data)
            run('leanchecker','--from-export','proof.ndjson')
            cfg=dict(export_file_path=str(d/'proof.ndjson'),num_threads=1,permitted_axioms=[],
                     unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
                     print_success_message=True,pp_to_stdout=True,stack_size_bytes=268435456)
            (d/'config.json').write_text(json.dumps(cfg),encoding='utf8')
            msg=run('nanoda_bin','config.json')[0]
            require('declarations with no errors' in msg,msg[-400:])
            files.append(digest(d/'proof.ndjson'))
        print(d.name,'#print axioms clean',len(names),'leanchecker and nanoda [] OK',files,flush=True)
        return files
    with TemporaryDirectory() as tmp:
        left=side(Path(tmp)/'A')
        if '--force-fail' in sys.argv:return 1
        require(left==side(Path(tmp)/'B'),'exports differ')
    return 0
if __name__=='__main__':
    try:sys.exit(main())
    except Exception as e:
        print(repr(e),file=sys.stderr)
        sys.exit(2)
