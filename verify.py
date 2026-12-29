"""Independent replay of the public, named theorems in two fresh trees."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import os,sys,shutil,subprocess as sp,hashlib,re,json

ROOT=Path(__file__).resolve().parent
LOW=0x4000 if os.name=='nt' else 0
SRC=ROOT.joinpath('src','RibbonSchur')
def require(test,*why):
    if not test:raise ValueError(why)
def sha(data):return hashlib.sha256(data).hexdigest()

FACETS={'Separators11':528,'Separators10':272,'Separators9':135,'CutRigidity':11,'Transport':5}
PUBLIC={**FACETS,'HookInequalities':8,'MixedChainWitness':2,'ForbiddenEquivalence':19,'BalanceArithmetic':12}
def altered(name,text):
    if name.startswith('Separators'):
        a,b='valid '+str(PUBLIC[name])+' '+str(PUBLIC[name]-1)+' score0','valid '+str(PUBLIC[name])+' 0 score0'
    else:
        a,b={
            'CutRigidity':('5 * (size x + size y)','6 * (size x + size y)'),
            'Transport':('↔ c = b','↔ c = (!b)'),
            'HookInequalities':('if a < b then 1','if a < b then 2'),
            'MixedChainWitness':('deficitDigit + 2','deficitDigit + 3'),
            'ForbiddenEquivalence':('Unions G n ↔ Free G n','Unions G n ↔ ¬ Free G n'),
            'BalanceArithmetic':('ways (m*2) m = m+1','ways (m*2) m = m+2')}[name]
    require(text.count(a)==1,'mutation site',name)
    result=text.replace(a,b)
    if name.startswith('Separators'):
        # Stop after the changed row. Each row has its own proof.
        return result.split('def score1 :',1)[0]+'end RibbonSchur.'+name+'\n'
    return result

def replay(force):
    tc=ROOT.joinpath('lean-toolchain')
    require(tc.read_text().strip()=='leanprover/lean4:v4.37.1','toolchain pin')
    prefix=Path(sp.check_output(['lean','--print-prefix'],cwd=ROOT,creationflags=LOW).decode('utf8').strip())
    def exe(tool):
        found=shutil.which(tool,path=str(prefix.joinpath('bin'))) or shutil.which(tool)
        require(found,'missing executable',tool)
        return found
    version=sp.check_output([exe('lean'),'--version'],cwd=ROOT,creationflags=LOW).decode()
    require(re.search(r'version 4\.37\.1\b',version),'Lean version',version)
    print(version.strip(),flush=True)
    require({p.stem for p in SRC.glob('*.lean')}==set(PUBLIC),'module set')
    def module(name):
        full='RibbonSchur.'+name
        source=(SRC.joinpath((name+'.lean'))).read_text(encoding='utf8')
        names=re.findall(r'^theorem\s+(\w+)',source,re.M)
        labels=re.findall(r'^#print axioms (\w+)\s*$',source,re.M)
        require(len(set(names))==len(names)==PUBLIC[name] and sorted(names)==sorted(labels),'coverage',name)
        require(re.findall(r'^import (.+)$',source,re.M)==['Init'] and
                not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|implemented_by)\b',source),'source',name)
        targets=[full+'.'+s for s in names]
        stamps=[]
        for build in ('A','B'):
            with TemporaryDirectory() as tmp:
                work=Path(tmp)
                env=dict(os.environ,LEAN_PATH=str(work)+os.pathsep+str(prefix.joinpath('lib','lean')),LEAN_NUM_THREADS='1')
                def run(tool,*args,expected=0):
                    cmd=[exe(tool),*args]
                    res=sp.run(cmd,cwd=work,env=env,capture_output=True,creationflags=LOW)
                    log=(res.stdout+res.stderr).decode('utf8','replace')
                    require(res.returncode==expected,name,tool,res.returncode,log[-1100:])
                    return res.stdout,log
                rel='RibbonSchur/'+name
                (work.joinpath('RibbonSchur')).mkdir()
                src=work.joinpath((rel+'.lean'))
                src.write_bytes(source.encode('utf8'))
                obj=work.joinpath((rel+'.olean'))
                if force:
                    src.write_bytes(altered(name,source).encode('utf8'))
                    _,log=run('lean','-j1',rel+'.lean',expected=1)
                    require('error:' in log,'mutation did not reach elaboration',name)
                    print('REJECT Lean',full,'EXIT=1',flush=True)
                    return
                _,log=run('lean','-j1','-o',rel+'.olean',rel+'.lean')
                actual=re.findall(r"'([^']+)' does not depend on any axioms",log)
                require(sorted(actual)==sorted(targets) and 'depends on axioms' not in log and 'warning:' not in log,'axioms',full,log[-500:])
                _,checker=run('leanchecker','-v',full)
                require('error:' not in checker.lower(),'checker',name)
                nd,_=run('leanexport',full,'--',*targets)
                require(len(nd)>0,'empty export',name)
                (work.joinpath('proof.ndjson')).write_bytes(nd)
                cfg=dict(export_file_path=str(work.joinpath('proof.ndjson')),num_threads=1,permitted_axioms=[],
                    unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
                    print_success_message=True,pp_to_stdout=True)
                (work.joinpath('config.json')).write_bytes(json.dumps(cfg).encode('utf8'))
                _,reply=run('nanoda_bin','config.json')
                require('declarations with no errors' in reply,'nanoda',name,reply[-350:])
                stamps.append((sha(obj.read_bytes()),sha(nd)))
                print(build,full,'axiom-free',len(names),'leanchecker OK nanoda []',reply.strip()[-100:],*stamps[-1],flush=True)
        require(stamps[0]==stamps[1],'non-reproducible',full)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(module,PUBLIC))
    print('Lean',len(PUBLIC),'modules',sum(PUBLIC.values()),'targets', 'mutations rejected' if force else 'two identical builds',flush=True)

import ast, json, sys, math
from collections import Counter
from pathlib import Path
from itertools import combinations, accumulate
from functools import cache

@cache
def partitions(n,top=50):
    if not n:return ((),)
    return tuple((a,)+r for a in range(min(top,n),0,-1)for r in partitions(n-a,a))
def blocks(n,s):
    a=(0,)+tuple(i for i in range(1,n) if (s>>(i-1))&1)+(n,)
    return tuple(v-u for u,v in zip(a,a[1:]))
@cache
def kostka(lam,mu):
    # Remove a horizontal strip assigned the largest letter. No tableau descent enumeration.
    if not mu:return int(not lam)
    if len(lam)>len(mu) or lam[0]<mu[0]:return 0
    return sum(kostka(r,mu[:-1]) for r in partitions(sum(mu[:-1]),lam[0])
               if len(r)<=len(lam)<=len(r)+1 and
               all((lam[i+1] if i+1<len(lam) else 0)<=x<=lam[i] for i,x in enumerate(r)))
@cache
def basis(n):
    P=partitions(n)
    K=[[kostka(x,y)for x in P]for y in P]
    for i,v in enumerate(K):require(v[i:]==[1]+[0]*(len(P)-i-1),'Kostka',n,i)
    # Boolean inclusion-exclusion in the complete homogeneous basis.
    R=[K[P.index(tuple(sorted(blocks(n,s),reverse=True)))][:]for s in range(1<<(n-1))]
    for j in range(n-1):
        for s,v in enumerate(R):
            if s>>j&1:R[s]=[x-y for x,y in zip(v,R[s^(1<<j)])]
    require(min(map(min,R))==0,'negative ribbon',n)
    return P,K,R

def drop(e,jj):
    return tuple(sum(a<=e[j] for a in jj)-1 for j in jj)
@cache
def edges(e):return sum(e)-sum(range(len(e)))
@cache
def top(e,mu):
    # Top colour gets the final mu[-1] vertices chosen as a subset.
    # Base 2^32 holds every partial sum, at most 11!, in one cell.
    if len(mu)==1:return 1
    a=range(len(e))
    res=0
    for z in combinations(a,mu[-1]):
        u=tuple(j for j in a if j not in z)
        t=sum(i<j<=e[i] for i in u for j in z)
        res+=top(drop(e,u),mu[:-1])<<(32*t)
    return res
def vector(e):
    P,K,R=basis(len(e))
    require(math.factorial(len(e))<1<<32,'packing')
    M=[top(e,p)for p in P];V=[]
    for t in range(edges(e)+1):
        a=[]
        for v,row in zip(M,K):
            x=((v>>(32*t))&4294967295)-sum(h*y for h,y in zip(row,a))
            require(x>=0,'colour conversion',e,t);a.append(x)
        V.append(a)
    return V

def D(e):
    l=[sum(v>=i for v in e[:i])for i in range(len(e))]
    s=Counter(l)
    for j,v in enumerate(e):
        for k in range(j+1,v+1):
            h=l[j]+l[k]
            s[h]+=1;s[h-1]-=1
    return s
def clique(r):
    if r==1:return Counter([0])
    return Counter([r-1]+list(range(1,2*r-2,2)))
def add(a,b):
    c=a.copy();c.update(b);return c
def endpoints(w):
    e=tuple(i+int(c)for i,c in enumerate(w))
    require(sorted(e)==list(e) and e[-1]==len(w)-1,'endpoints',w)
    return e
def tri(n,a):
    return '1'*(a-1)+'2'+'1'*(n-a-1)+'0'
def check_triangle(w,V):
    n=len(w);a=w.index('2')+1
    P,K,R=basis(n);q=[[0]*len(P)for _ in range(n+1)]
    for s,r in enumerate(R):
        j=s.bit_count()
        delta=(s&1)-(s>>(a-1)&1)-(s>>a&1)
        for i,x in enumerate(r):
            q[j][i]+=(1+delta)*x
            q[j+1][i]-=delta*x
    require(q==V,'triangle',w)
def cross(W):
    total=positive=negative=triangles=0
    for w,proof in W.items():
        n=len(w);e=endpoints(w)
        P,K,R=basis(n)
        V=vector(e)
        B=D(e)
        # Identity for D and the two hook-supported projections.
        for t,v in enumerate(V):
            require(v[1]-v[2]+v[3]==B[t],'D',w,t)
        if w.count('2')==1 and w==tri(n,w.index('2')+1):
            check_triangle(w,V);triangles+=1
        if 'pass' in proof:
            total+=1
            require(len(proof['pass'])==len(V),'length',w)
            for t,((den,L),v) in enumerate(zip(proof['pass'],V)):
                require(den==1 and L,'integrality',w,t)
                y=[0]*len(P)
                for mask,x in L:
                    require(type(x)==type(mask)==int and x>0 and 0<=mask<len(R),'bad term')
                    for j,u in enumerate(R[mask]):y[j]+=x*u
                require(v==y,'ribbon identity',w,t)
                positive+=1
        else:
            t=proof['fail'];f=proof['normal']
            require(0<=t<len(V)and len(f)==len(P)and all(type(j)==int for j in f),'normal')
            dot=lambda v:sum(x*y for x,y in zip(v,f))
            require(dot(V[t])<0 and min(map(dot,R))>=0,'dual',w)
            negative+=1
    require((len(W),total,positive,negative,triangles)==(71,31,336,40,14),'graph totals')
    print('GRAPHS',len(W),'POSITIVE',total,'INTEGER_EXPANSIONS',positive,'NEGATIVE',negative,'TRIANGLES',triangles)
def boundary(W,change=False):
    X='12110';Y='22210'
    for t in ('110','210'):
        require('fail' in W[X+t],X+t)
        for a in ['0','10','110','210']:
            require('pass'in W.get(X+t+a,W.get(X+a+t,{})),'sufficient',t,a)
    require('pass'in W[Y+'210']and 'fail'in W[Y],'Y')
    for n in range(5,11):
        for m in range(3,n-1):
            for a in range(2,(n-m+2)//2+1):
                b=n-m+2-a
                w='1'*(a-1)+''.join(map(str,range(m-1,0,-1)))+'1'*(b-1)+'0'
                require(w in W,'missing',a,m,b)
                if 'pass'in W[w]:print('PASS (a,m,b)',a,m,b)
    for m in range(3,9):
        w='22'+''.join(map(str,range(m-1,-1,-1)))
        require(('pass'in W[w])==(m==5),'overlap',m)
    x,y=D(endpoints(X)),D(endpoints(Y))
    require((x[2],y[3])==(-1+int(change),-1),'XY')
    for r in range(1,65):
        z=clique(r)
        require(D((r-1,)*r)==z,'K',r)
        for j in range(1,40):require(z[2*j]==int(2*j+1==r),'even',r,j)
        for w in (X,Y,'1112110','12110210'):
            n=len(w);e=endpoints(w)
            require(D(e+(n+r-1,)*r)==add(D(e),z),'union',w,r)
    for m in range(3,82):
        g=(2,3)+(m+1,)*m
        rhs=clique(m)
        rhs.update([2,2,4,m+1,m+1]);rhs.subtract([3,m-1,m])
        require(D(g)==rhs,'overlap D',m)
    for j in range(1,40):
        e=(1,)+(2*j+1,)*(2*j)+(2*j+2,)*2
        require(D(e)[2*j]==-1,'interior',j)
    print('K=1..64 EVEN=2..78 OVERLAP=3..81')
def odd(change=False):
    for k in range(2,10):
        n=2*k+1
        def target(s):return sorted(blocks(n,s))==[2]*(k-1)+[3]
        hook=topc=row=0
        for r in (k-1,k):
            for v in combinations(range(n-1),r):
                s=sum(1<<i for i in v)
                d=(s&1)-(s>>1&1)-(s>>2&1)
                wt=1+d if r==k else -d
                c=int(target(s))if r==k-1 else -sum(target(s^(1<<i)) for i in v)
                z=int(r==k-1 and not s&(s>>1))
                require(c<=z,'cap',k,v)
                topc+=c*wt;row+=z*wt;hook+=wt
        require((topc,row)==(k,k-1+int(change)),'odd',k,topc,row)
    print("ODD n=5,7,...,19 CAP_GAP=-1")

# Independent Boolean zeta transform on all cut sets.
@cache
def unsigned(n):
    parts=tuple(sorted(partitions(n)))
    N=1<<(n-1)
    old=[tuple(sorted(blocks(n,i),reverse=True)) for i in range(N)]
    V=[[int(p==q) for p in parts] for q in old]
    for j in range(n-1):
        for s in range(N):
            if s>>j&1:V[s]=[x+y for x,y in zip(V[s],V[s^(1<<j)])]
    return parts,old,tuple(map(tuple,V))

def fiber_cost(row,others,d,cost):
    # Equal coordinates on the fiber drop out. For cost <=3, lower
    # candidates are zero, a signed unit vector, or two signed units.
    require(0<=cost<=3,'cost range')
    diff={tuple(y-x for x,y in zip(row,r)) for r in others if r!=row}
    require(bool(diff)==bool(cost),'zero cost')
    if not diff:return
    cols=set(zip(*diff))
    cols.discard((0,)*len(diff))
    bound=sum(abs(a) for a,c in zip(d,zip(*diff)) if any(c))
    require(bound==cost,'cost witness',bound,cost)
    if cost<2:return
    options=cols|{tuple(-x for x in c) for c in cols}
    require(all(min(c)<=0 for c in options),'cost one')
    if cost>2:
        for u in options:
            for v in options:
                require(any(x+y<=0 for x,y in zip(u,v)),'cost two')

def separators(n,change=''):
    parts,original,V=unsigned(n)
    lines=(ROOT.joinpath('data',f'separators{n}.tsv')).read_text().splitlines()
    require(lines[0].split()==['mask','fiber_l1','hook']+['.'.join(map(str,t)) for t in parts],'partition order')
    rows=[list(map(int,l.split())) for l in lines[1:]]
    if change=='value':rows[0][-1]+=1
    if change=='cost':rows[0][1]+=1
    C=len(rows)
    reps=sorted({v:i for i,v in reversed(list(enumerate(V)))}.values())
    require([x[0]for x in rows]==reps and C==FACETS['Separators'+str(n)],'class representatives',n,C)
    fibers={}
    for i in reps:fibers.setdefault(original[i],[]).append(V[i])
    pop=[i.bit_count() for i in range(len(V))]
    # Compare every column, score expression and zero location with the formal input.
    text=(SRC.joinpath(f'Separators{n}.lean')).read_text(encoding='utf8')
    if change=='column':text=text.replace('def h0 : Nat := ','def h0 : Nat := 1',1)
    def packed(values):
        return sum(x<<(18*j) for j,x in enumerate(values))
    expected={}
    for p in range(len(parts)):
        for t in range(2):
            expected[f'v{p}p{t}']=packed(V[i][p] if pop[i]%2==t else 0 for i in reps)
    for j in range(n):expected['h'+str(j)]=packed(int(pop[i]!=j) for i in reps)
    columns={k:int(v)for k,v in re.findall(r'^def ([vh]\w+) : Nat := ([\d_]+)$',text,re.M)}
    require(columns=={k:v for k,v in expected.items() if v},'packed inputs',n)
    for z,(i,cost,H,*d) in enumerate(rows):
        j=pop[i]
        require(len(d)==len(parts) and 0<H and H+len(V)*max(map(abs,d))<131072,'digit bound',n,i)
        fiber_cost(V[i],fibers[original[i]],d,cost)
        sparse=[(p,c) for p,c in enumerate(d) if c]
        a,b=[f'{H} * h{j}'],['0']
        for p,c in sparse:
            u=(j+int(c<0))%2
            if expected[f'v{p}p{u}']:a.append(f'{abs(c)} * v{p}p{u}')
            if expected[f'v{p}p{1-u}']:b.append(f'{abs(c)} * v{p}p{1-u}')
        formula=f"def score{z} : Nat := ({' + '.join(a)}) - ({' + '.join(b)})"
        theorem=f'theorem row{z} : valid {C} {C-z-1} score{z} = true := by decide'
        require(formula+'\n'+theorem+'\n' in text,'formal score',n,i)
        for q,v in enumerate(V):
            score=(-1)**(j+pop[q])*sum(v[p]*c for p,c in sparse)+H*(j!=pop[q])
            require(score==0 if v==V[i] else 0<score<131072,'separator',n,i,q,score)
    print('degree',n,'classes',C,'compositions',len(V),'pairings',C*len(V),'costs',sorted(Counter(r[1]for r in rows).items()))

def sharpness(change=False):
    # Count tagged orders with a subset recursion on their labels.
    def count(d,side):
        n=7*3**(d+1)
        a=[7*3**(d-j) for j in range(d+1)]+[2,1,(n+1)//2]
        require(sum(a)==n and len(set(a))==len(a),'parts')
        def cut(x):
            if x==n:return True
            if x%a[0]==0:return x==a[0]*(side+1)
            for m in a[1:d+1]:
                if x%m==0:return (x//m)%9 in (4,5)
            return x%7==1 or x%21 in (9,12)
        @cache
        def orders(s):
            if not s:return 1
            bits=[1<<j for j in range(len(a)) if s>>j&1]
            if not cut(sum(a[b.bit_length()-1]for b in bits)):return 0
            return sum(orders(s^b) for b in bits)
        return orders((1<<len(a))-1)
    for d in range(10):
        require((count(d,0),count(d,1))==(int(change and d==0),1),'sharpness',d)
    print('Sharpness distinguishing coordinates d=0..9')

def chain(b):
    e=[]
    for a,v in zip(b,accumulate(b)):e.extend([v]*a)
    return tuple(e+[sum(b)])

def degrees(e):
    return [sum(h>=j for h in e[:j])for j in range(len(e))]

def packed_forms(e):
    # Polynomial coefficients are bounded in magnitude by 2^(2n)
    # per subset sum. Use balanced radix digits and integer arithmetic.
    n=len(e)
    d=degrees(e)
    M=sum(d)
    Q=1<<(3*n+10)
    hook=[1]+[0]*(n-1)
    for j in d[1:]:
        for i in range(n-1,0,-1):hook[i]+=hook[i-1]*Q**j
    # A[k] = (-1)^(k-1) H[k]. Remove the largest vertex.
    A=[0]*(n+1)
    prev=[1]*(1<<n)
    for s in range(1,1<<n):
        j=s.bit_length()-1
        t=s^(1<<j)
        r=(t>>(j-d[j])).bit_count()
        prev[s]=prev[t]*(Q**d[j]-(Q**(d[j]-r) if t else 0))
        A[s.bit_count()]+=prev[s]
    def digits(v):
        a=[]
        for _ in range(M+1):
            v,x=divmod(v+Q//2,Q)
            a.append(x-Q//2)
        require(v==0,'tail')
        return tuple(a)
    dual={}
    for k in range(2,n):
        z=A[k]+(-1)**k+sum(hook[j]for j in range(k-1,0,-2))
        z+=sum(hook[j]for j in range(2*k-n-1,0,-1) if j%2==k%2)
        dual[k]=digits(z)
    return dual,[digits(v)for v in hook],[digits((-1)**(k+1)*v) for k,v in enumerate(A)]

def chain_tests(change=''):
    count=three=interior=high=0
    for n in range(4,17):
        for s in range(1<<(n-2)):
            b=blocks(n-1,s)
            r=len(b)
            e=chain(b)
            d=D(e)
            criterion=Counter(x+y for x,y in zip(b,b[1:]))
            needed=Counter(x for x in b[1:-1] if x%2==0)
            require((min(d.values())>=0)==(needed<=criterion),'adjacent sums',b)
            count+=1
            if r<3 or min(b[1:-1])<2:continue
            interior+=1
            if r==3:three+=1
            if 2 in b[1:-1]:
                require(d[2]==-b[1:-1].count(2)+int(change=='middle'),'middle two',b)
                continue
            M=edges(e)
            a=int(b[0]==1)+int(b[-1]==1)
            if r==3:
                ell=3 if b[1]==3 else 4
                k,h,value=n-ell,M-ell-1,a-3
            elif r==4 and a==0:
                k,h,value=n-4,M-5,-12-6*b[1:-1].count(3)
            else:
                k,h,value=n-3,M-3,-(r*(r+1)*(r-4))//6-a
            u,_,_=packed_forms(e)
            require(u[k][h]==value+int(change=='high') and value<0,'upper coefficient',b,k,h,value,u[k][h])
            high+=1
    print('D2 chains',count,'interior weights >=2',interior,'of which three blocks',three,'upper coefficients',high)

def dual_test(change=False):
    checked=0
    for n in range(3,13):
        # Start in the h basis and perform inclusion-exclusion.
        for k in range(2,n):
            v=[sum(i>=k for i in blocks(n,s)) for s in range(1<<(n-1))]
            for j in range(n-1):
                for s in range(len(v)):
                    if s>>j&1:v[s]-=v[s^(1<<j)]
            for s,z in enumerate(v):
                c=s.bit_count()
                l=(s&-s).bit_length()
                r=s.bit_length()
                t=(-1)**(c+1)*((r-l<k)-(r<k)-(n-l<k)) if s else 1
                require(z==t+int(change),'endpoint',s)
                y=(-1)**(k-1)*(z-int(s==0))
                y+=int(0<c<k and c%2!=k%2)+int(0<c<=2*k-n-1 and c%2==k%2)
                require(y>=0,'hook correction',n,k,s)
                checked+=1
    print('Endpoint inequalities',checked)

def mixed(change=False):
    b=(1,1,1,3,1,2,1)
    e=chain(b)
    n=len(e)
    dual,hook,H=packed_forms(e)
    require(all(min(v)>=0 for v in dual.values()),'individual forms')
    P,K,R=basis(n)
    V=vector(e)
    def evaluate(v):
        # Invert the triangular Schur expansion of h, then mark long parts.
        a=list(v)
        for i in reversed(range(len(P))):
            for j in range(i):a[j]-=a[i]*K[i][j]
        return sum(x*sum((y>=4)+(y>=8) for y in p) for x,p in zip(a,P))
    lower=[None]*n
    hooks=[P.index((n-j,)+(1,)*j) for j in range(n)]
    for s,v in enumerate(R):
        j=s.bit_count()
        y=evaluate(v)
        lower[j]=y if lower[j] is None else min(lower[j],y)
    require(lower==[2,0,-1,0,-1,0,-1,0,-1,0,0],'hook minima')
    for j,v in enumerate(V):
        require([v[i]for i in hooks]==[h[j]for h in hook],'mixed hooks',j)
        require(evaluate(v)==H[4][j]+H[8][j],'mixed power sums',j)
    value=evaluate(V[6])-sum(x*V[6][i]for i,x in zip(hooks,lower))
    require(value==-2+int(change),'mixed witness',value)
    print('Mixed chain',b,'q^6',value,'cuts',len(R),'color slices',len(V))

def forbidden(change=False):
    # Generate the two end cliques with contiguous deletions and every
    # disjoint concatenation. Compare with avoidance in their natural orders.
    bad={endpoints(x)for x in ('12110','22210','122110','232210','323210')}
    if change:bad.remove(endpoints('323210'))
    def graphs(n,p=()):
        i=len(p)
        if i==n:
            yield p
        else:
            for v in range(max(i,p[-1] if p else 0),n):
                yield from graphs(n,p+(v,))
    good={0:{()}}
    total=passed=0
    for n in range(1,9):
        cand=set()
        for a in range(n):
            for b in range(a,n):
                for s in range(a+1):
                    for t in range(b,n):
                        e=tuple(a-1+(j>=s) if j<a else j+1 if j<b else t if j==b else n-1 for j in range(n))
                        cand.add(e)
        for i in range(1,n):
            cand.update(x+tuple(i+j for j in y)for x in good[i]for y in good[n-i])
        good[n]=cand
        for e in graphs(n):
            avoid=not any(drop(e,v) in bad for k in (5,6) for v in combinations(range(n),k))
            require(avoid==(e in cand),'induced criterion',e)
            passed+=int(avoid)
            total+=1
    require((total,passed)==(2055,1250),'graph counts')
    print('Ordered graphs through eight',total,'avoiding',passed)

def persistent(change=False):
    for t in range(1,13):
        b=[4*j-2 for j in range(1,t+1)]
        val=D(chain([1]+b+[1]))
        require(all(val[i]==-1+int(change) for i in b),'deficit',t)
    for a in range(2,51):
        n=2*a+1
        h=hook=0
        for k in (1,2):
            for S in combinations(range(1,n),k):
                u=(1 in S)-(a in S)-(a+1 in S)
                c=1+u if k==2 else -u
                hook+=c*(k==1)
                h+=(-1)**(k-1)*c*((a in S)+(a+1 in S))
        require((h,hook)==(2,1),'equal tails',a)
    print('Persistent families through 12, equal tails through 50')

def expansion_sheet(W,change=False):
    lines=['# Ribbon expansions and separating forms','',
           'The exponent is the power of q. A term c R[s] has positive integer coefficient c and cut mask s. Each positive line includes its common denominator. Negative cases give the exponent and the complete Schur normal in decreasing lexicographic partition order.','']
    for w,obj in sorted(W.items(),key=lambda a:(len(a[0]),a[0])):
        lines.extend(['## '+w,'','~~~text'])
        if 'pass' in obj:
            require(set(obj)=={'pass'},'expansion schema',w)
            for t,(d,terms) in enumerate(obj['pass']):
                lines.append(f'q^{t}  denominator {d}  '+' + '.join(f'{c} R[{s}]' for s,c in terms))
        else:
            require(set(obj)=={'fail','normal'},'dual schema',w)
            lines.append('q^'+str(obj['fail'])+'  normal  '+' '.join(map(str,obj['normal'])))
        lines.extend(['~~~',''])
    want=('\n'.join(lines)+'\n').encode('utf8')
    got=ROOT.joinpath('data','EXPANSIONS.md').read_bytes()
    if change:got=got.replace(b' R[0]',b' R[1]',1)
    require(want==got,'expansion transcription')
    print('Expansion transcript matches every field for',len(W),'graphs')

def manifest(change=False):
    ignored={'.git'}
    files={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
           if p.is_file() and ignored.isdisjoint(p.relative_to(ROOT).parts)}
    rows=(ROOT.joinpath('SHA256SUMS.txt')).read_text(encoding='utf8').splitlines()
    entries={}
    for line in rows:
        h,name=line.split('  ',1)
        require(name not in entries and re.fullmatch('[a-f0-9]{64}',h),'entry',name)
        entries[name]=h
    require(set(entries)==files-{'SHA256SUMS.txt'},'tree',files^set(entries))
    if change:entries['README.md']='0'*64
    for p,h in entries.items():
        require(sha(ROOT.joinpath(p).read_bytes())==h,'digest',p)
    print('Digests',len(entries))

def exact(change=False):
    code=Path(__file__).read_text(encoding='utf8')
    if change:code+='\nx = 1 / 2\n'
    require(not any(isinstance(x,ast.Div) or isinstance(x,ast.Constant) and type(x.value)==float
                for x in ast.walk(ast.parse(code))),'inexact arithmetic')

def rejection(label,fn,*args):
    try:fn(*args)
    except ValueError as e:
        print('REJECT',label,str(e)[:96],flush=True)
        return
    raise RuntimeError('undetected mutation in '+label)

def main():
    import argparse,copy
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--force-fail',action='store_true',help='try isolated false claims and bad data')
    ap.add_argument('--integer-only',action='store_true',help='run just the data and arithmetic checks')
    args=ap.parse_args()
    exact()
    manifest()
    def extra(script):
        cmd=[sys.executable,'-I','-B','-X','utf8',str(ROOT.joinpath(script))]
        if args.force_fail:cmd.append('--force-fail')
        require(sp.run(cmd,cwd=ROOT,creationflags=LOW).returncode==int(args.force_fail),script)
    extra('depth.py')
    W=json.loads((ROOT.joinpath('data','explicit.json')).read_text(encoding='utf8'))
    if args.force_fail:
        rejection('digest',manifest,True)
        rejection('arithmetic',exact,True)
        x=copy.deepcopy(W)
        x['121102100']['pass'][2][1][0][1]+=1
        rejection('expansion',cross,x)
        x=copy.deepcopy(W)
        x['12110']['normal']=[0]*len(x['12110']['normal'])
        rejection('dual vector',cross,x)
        x=copy.deepcopy(W)
        del x['12110']
        rejection('coverage',cross,x)
        rejection('transcript',expansion_sheet,W,True)
        rejection('components',boundary,W,True)
        rejection('odd degree',odd,True)
        rejection('deficit',persistent,True)
        rejection('forbidden set',forbidden,True)
        rejection('endpoints',dual_test,True)
        for fault in ('middle','high'):rejection(fault,chain_tests,fault)
        rejection('mixed',mixed,True)
        for n in (9,10,11):
            for fault in ('value','cost','column'):
                rejection(f'{n} {fault}',separators,n,fault)
        rejection('sharpness',sharpness,True)
    else:
        expansion_sheet(W)
        cross(W)
        boundary(W)
        odd()
        persistent()
        forbidden()
        dual_test()
        mixed()
        chain_tests()
        for n in (9,10,11):separators(n)
        sharpness()
    print('FloatOps=0',flush=True)
    if args.integer_only:print('Lean replay omitted by request')
    else:
        extra("check_lean.py")
        replay(args.force_fail)
    if args.force_fail:
        print('All injected defects rejected. BAD=1 EXIT=1')
        return 1
    print('BAD=0 EXIT=0')
    return 0
if __name__=='__main__':
    try:sys.exit(main())
    except Exception as error:
        print('Verification error',repr(error),file=sys.stderr)
        sys.exit(2)
