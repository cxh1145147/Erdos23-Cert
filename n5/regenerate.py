"""Encode nine.json as a family of ordinary Lean definitions and proofs.

Usage:
    python regenerate.py                  # compare with the distributed Lean files
    python regenerate.py --out NEW_DIR    # also emit the regenerated modules

Only Python's standard library is used. The Lean proof does not have to trust
this script: every finite predicate is evaluated by the kernel.
"""
import argparse
import hashlib
import json
from collections import defaultdict
from functools import cache
from pathlib import Path
from time import perf_counter
from exactnine import masks, verify, require

if not __debug__:
    raise RuntimeError('Regeneration uses assertion diagnostics. Run without -O.')

emitted = {}
output = None
# All nontrivial paths used by a seven-vertex representative are kept,
# including distinct paths related by an automorphism.
root=Path(__file__).resolve().parent
lean=root.parent/'lean'/'Erdos23'
data=json.loads((root/'nine.json').read_text(encoding='ascii'))
d=data['tables']
S=[[tuple(g) for g,_ in l] for l in d]
W=96
B=1<<W
A=1<<30
Q=1<<84
def atmask(z,p):
    return sum((z>>u&1)<<i for i,u in enumerate(p))
def route(p):
    # From original labels to current labels by a sequence of swaps.
    cur=list(range(len(p)))
    L=[]
    for i,t in enumerate(p):
        j=cur[i]
        if j!=t:
            L.append((min(j,t),max(j,t)))
            k=cur.index(t)
            cur[i],cur[k]=t,j
    assert tuple(cur)==tuple(p)
    return L
def getjoins():
    inc=defaultdict(list)
    for i,(g,c) in enumerate(d[5]):
        for x,(j,p) in zip(masks(tuple(g)),c):
            h,e=d[6][j]
            for t,(k,q) in zip(masks(tuple(h)),e):
                y0=atmask(t,p)
                y=2*(y0&31)+(y0>>5)
                a=tuple(q[r] for r in p)+(q[6],)
                inc[k].append((i,x,y,a))
    return inc
J=getjoins()
def liststr(xs):return '['+','.join(xs)+']'
def hexstr(x):return hex(x)
def digits(vals):return sum(v<<(W*i) for i,v in enumerate(vals))
def lookup(vals,i='i',base=0):
    if len(vals)==1:return str(vals[0])
    mid=len(vals)//2
    return '(if '+i+' < '+str(base+mid)+' then '+lookup(vals[:mid],i,base)+' else '+lookup(vals[mid:],i,base+mid)+')'
def joinstr(r):
    g,x,y,p=r
    return '⟨'+f'{g},{x},{y},'+liststr(f'({a},{b})' for a,b in route(p))+'⟩'
def value(ty,x,y):
    z=y//2
    return ty.get((min(x,z),max(x,z),y%2),0)
@cache
def ft(i):
    g=S[5][i]
    I=masks(g)
    K=[(x,y,e) for x in I for y in I if x<=y for e in range(2-int(bool(x&y)))]
    L=[]
    for j,r in data['pairs']:
        if i!=j:continue
        ty=dict(zip(K,r))
        R=[[value(ty,x,y) for y in range(64)] for x in range(32)]
        assert max(abs(x) for row in R for x in row)<A
        L.append(R)
    return L
@cache
def srcs(i):
    L=[]
    for j,R in enumerate(ft(i)):
        words=[hexstr(digits(x+A for x in row)) for row in R]
        L.append('⟨fun x => '+lookup(words,'x')+'⟩')
    return 'def f'+str(i)+' : List Factor := '+liststr(L)+'\n'

@cache
def dot(i,x,y,z,t):
    return sum(r[x][y]*r[z][t] for r in ft(i))

# Join histories, packed rows and direct kernel checks.
def gcode(g):return sum(t<<(9*i) for i,t in enumerate(g))
def start(imports,ns='Data'):
    return ''.join('import Erdos23.'+s+'\n' for s in imports)+f'''
/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.{ns}
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

'''
def emit(name,s,ns='Data'):
    text=s+'\nend Erdos23.N5.Tower.'+ns+'\n'
    require(name not in emitted,'duplicate module '+name)
    emitted[name]=hashlib.sha256(text.encode('utf-8')).hexdigest()
    if output is not None:
        (output/(name+'.lean')).write_bytes(text.encode('utf-8'))
    else:
        actual=(lean/(name+'.lean')).read_text(encoding='utf-8-sig')
        require(actual == text,'source mismatch in '+name)

def joinproof(A,f='region_join'):
    if len(A)==1:return A[0]
    n=len(A)//2
    return f'({f} {joinproof(A[:n],f)} {joinproof(A[n:],f)})'
def regions(s,name,test,ends):
    terms=[]
    for a,b in zip(ends,ends[1:]):
        label=f'{name}b{a}'
        terms.append(label)
        s+=f'theorem {label} : Region ({test}) {a} {b} := by\n  apply region_ok\n  decide +kernel\n\n'
    s+=f'theorem {name} : Region ({test}) {ends[0]} {ends[-1]} :=\n  {joinproof(terms)}\n\n'
    return s
def factors():
    s=start(['TowerCheck'])
    s+=''.join(srcs(i) for i in range(14))
    s+='def factors (i : Nat) : List Factor := '+lookup(['f'+str(i) for i in range(14)])+'\n'
    for b in [5,7]:
        s+=f'def graph{b} (i : Nat) : Nat := '+lookup([hexstr(gcode(g)) for g in S[b]])+'\n'
    emit('TowerFactors',s)
def safety():
    for b in range(4):
        s=start(['TowerFactors'])
        for i in range(b,14,4):
            s+=f'theorem small{i} : (factors {i}).length ≤ 32 := by decide +kernel\n\n'
            s=regions(s,f'safe{i}',f'goodFactorsAt (factors {i})',list(range(0,2049,256)))
        emit(f'TowerSafe{b}',s)

@cache
def backward(p):
    return [2*atmask(w//2,p)+w%2 for w in range(256)]
def rowamount(h,z):
    total=[0]*256
    for g,x,y,p in J[h]:
        v=atmask(z,p)
        U=dot(g,x,y,x,y);V=dot(g,x,y,y//2,2*(v%32)+v//64)
        a=[Q+380*(2*U+72*V+306*dot(g,x,y,v%32,t)) for t in range(64)]
        total=[q+a[j] for q,j in zip(total,backward(p[:5]))]
    assert min(total)>=0 and max(total)<B
    return total
def bands(n=24):
    pack=[[] for _ in range(n)]
    d=[len(masks(S[7][h]))*(len(J[h])*2+25) for h in range(107)]
    for h in sorted(range(107),key=lambda i:-d[i]):
        min(pack,key=lambda L:sum(d[k] for k in L)).append(h)
    return [sorted(p) for p in pack]
def band(b,ix):
    D=start(['TowerFactors'])
    T=start([f'TowerRows{b:02}'])
    for h in ix:
        vals0=['0']*128
        for z in masks(S[7][h]):vals0[z]=hexstr(digits(rowamount(h,z)))
        D+=f'def j{h} : List Join := '+liststr(joinstr(j) for j in J[h])+'\n'
        D+=f'def w{h} (i : Nat) : Nat := '+lookup(vals0)+'\n'
        R=[0];num=0
        for i in range(128):
            if vals0[i]!='0':
                num+=len(J[h])+5
                if num>850:
                    R.append(i)
                    num=len(J[h])+5
        R.append(128)
        T=regions(T,f'valid{h}',f'RowTest factors (graph7 {h}) j{h} w{h}',R)
    emit(f'TowerRows{b:02}',D)
    emit(f'TowerBundles{b:02}',T)
def all_bands():
    t=perf_counter()
    for i,ix in enumerate(bands()):
        band(i,ix)
        print('batch',i,ix,round(perf_counter()-t,2),flush=True)
    s=start([f'TowerRows{i:02}' for i in range(len(bands()))])
    s+='def incoming7 (i : Nat) : List Join := '+lookup([f'j{i}' for i in range(107)])+'\n'
    s+='def words (i : Nat) : Nat → Nat := '+lookup([f'w{i}' for i in range(107)])+'\n'
    emit('TowerAllRows',s)

# Forward and reverse bijections for one- and two-step extensions.
def ns(l):return len(d[l])
def link(i,t,p):return '⟨'+f'{i},{t},'+hex(sum(r<<(4*j) for j,r in enumerate(p)))+'⟩'

def single(k):
    incoming=[[] for h in d[k]]
    locate=[{} for g in d[k-1]]
    for i,(g,children) in enumerate(d[k-1]):
        for s,(h,p) in zip(masks(tuple(g)),children):
            idx=len(incoming[h])
            assert idx<256
            locate[i][s]=256*h+idx
            incoming[h].append((i,s,(p[-1],*p[:-1])))
    return incoming,locate

def pair_route():
    locate=[{} for g in d[5]]
    for j in range(107):
        assert len(J[j])<=256
        for r,(i,x,y,p) in enumerate(J[j]):
            a=x+32*y
            assert a not in locate[i]
            locate[i][a]=j*256+r
    return locate

def routes(k):
    a=5 if k==7 else k-1
    aux=['TowerAllRows'] if k==7 else ['TowerFactors'] if k in (5,8) else []
    if k in [2,3,4,5,9]:aux.append(f'TowerIndex{k-1}')
    s=start(['TowerRoute']+aux)
    for b in ([0,1] if k==1 else [k]):
        if b not in (5,7):
            s+=f'def graph{b} (i : Nat) : Nat := '+lookup([hex(gcode(g)) for g in S[b]])+'\n'
    if k==7:
        locate=pair_route()
        sizes=[len(J[i]) for i in range(107)]
    else:
        incoming,locate=single(k)
        sizes=list(map(len,incoming))
        s+=f'def incoming{k} (i : Nat) : List Link := '+lookup([liststr(link(*x) for x in l) for l in incoming])+'\n'
    lu=lookup([hex(sum(v<<(20*q) for q,v in t.items())) for t in locate])
    s+=f'def locate{k} (i z : Nat) : Nat := (('+lu+') >>> (20*z)) % 1048576\n'
    maker='joins' if k==7 else f'links {a} {ns(a)} {ns(k)}'
    s+=f'def r{k} := {maker} graph{a} graph{k} incoming{k} locate{k}\n'
    emit(f'TowerIndex{k}',s)
    print('sizes',k,sum(sizes),max(sizes),flush=True)
    return sizes

def steps(start,stop,n):
    return list(range(start,stop,n))+[stop]
def many(k,sizes):
    a=5 if k==7 else k-1
    count=ns(k)
    tests=[]
    x='f'+str(k)
    m=14 if k==7 else 107 if k==8 else 80
    for i in range(0,ns(a),m):
        name=f'TowerFwd{k}a{i}'
        v=f'forward{k}a{i}'
        s=start([f'TowerIndex{k}'])
        s=regions(s,v,f'r{k}.forward',steps(i,min(i+m,ns(a)),1 if k==7 else 9))
        emit(name,s)
        tests.append((name,v,'f'))
    pack=950 if k>=8 else 430 if k==7 else 1100
    i=0
    while i<count:
        j=i+1
        while j<count and sum(sizes[i:j+1])<pack:j+=1
        ends=[i];t=0
        for s0 in range(i,j):
            if t and t+sizes[s0]>96:
                ends.append(s0)
                t=0
            t+=sizes[s0]
        ends.append(j)
        name=f'TowerBack{k}a{i}'
        v=f'back{k}a{i}'
        s=start([f'TowerIndex{k}'])
        s=regions(s,v,f'r{k}.backward',ends)
        emit(name,s)
        tests.append((name,v,'b'))
        i=j
    return tests

def all_maps():
    lists={}
    for k in (1,2,3,4,5,7,8,9):
        sz=routes(k)
        lists[k]=many(k,sz)
    proof=start([name for L in lists.values() for name,_,_ in L])
    for k,L in lists.items():
        f=joinproof([v for _,v,t in L if t=='f'])
        b=joinproof([v for _,v,t in L if t=='b'])
        proof+=f'theorem sound{k} : r{k}.Sound := ⟨{f},{b}⟩\n\n'
    emit('TowerSound',proof)

# Color tests, one-vertex squares and the last two levels.
C=1<<95
def codebits(vals):return sum(int(x)<<j for j,x in enumerate(vals))
def packed(vals):
    assert all(-C<=x<C for x in vals)
    return hex(digits(x+C for x in vals))

@cache
def local(h):
    g=S[7][h]; I=masks(g)
    src=[]; dye=[]; sing=[]; col=[]
    const=[0]*128
    for j,w,c in data['cuts']:
        if j!=h:continue
        b=codebits(c[:7])
        f=[0]*128
        for z,v in zip(I,c[7:]):f[z]=v
        dye.append((w,f))
        src.append(f'⟨{w},{b},{hex(codebits(f))}⟩')
        k=sum(int(c[i]==c[t]) for i,a in enumerate(g) for t in range(7) if a>>t&1)
        for z in I:
            u=sum(int(c[i]==f[z]) for i in range(7) if z>>i&1)
            const[z]+=w*(k-52+36*u)
    for j,R in data['singles']:
        if j!=h:continue
        a=[0]*128
        for z,v in zip(I,R):a[z]=v
        assert all(-(1<<39)<=x<(1<<39) for x in a)
        sing.append(hex(sum((v+(1<<39))<<(40*i) for i,v in enumerate(a))))
        col.append(a)
    txt='⟨'+liststr(src)+','+liststr(sing)+','+packed(const)+'⟩'
    return txt,dye,col,const

def cost(h,s,t):
    _,dye,col,const=local(h)
    return const[s]+(306*sum(w for w,f in dye if f[s]==f[t//2]) if t&1 else 0)+sum(
        18*a[s]*(a[s]+17*a[t//2]) for a in col)

def fees():
    ns7=len(S[7])
    s=start(['TowerRates','TowerAllRows'])
    for i in range(ns7):s+=f'def rate{i} : Test7 := '+local(i)[0]+'\n'
    s+='def rules (i : Nat) : Test7 := '+lookup([f'rate{i}' for i in range(ns7)])+'\n'
    s+='def fees : Fees := ⟨rules,fun i => (incoming7 i).length,words⟩\n'
    s+='def validStart (i : Nat) := (rules i).ok (graph7 i)\n'
    emit('TowerRates7',s)
    txt=start(['TowerRates7'])
    txt=regions(txt,'start7','allAt 128 validStart',steps(0,ns7,4))
    emit('TowerStart7',txt)
    inc=single(8)[0]
    allow=[];totals=[];lens=[]
    for i,g in enumerate(S[8]):
        I=masks(g)
        V=[0]*256
        for j,z,p in inc[i]:
            row=rowamount(j,z)
            for w in I:
                t=atmask(w,p)
                V[w]+=row[t]-len(J[j])*Q+cost(j,z,t)
        allow.append(packed(V))
        totals.append(V)
        lens.append(len(I)*(len(inc[i])+1))
    out=[sum(totals[i][z] for i,z,p in row) for row in single(9)[0]]
    print('range at 8',min(map(min,totals)),max(map(max,totals)),flush=True)
    print('range at 9',min(out),max(out),len(out),flush=True)
    assert out==verify(data,True)[0]
    print('all final sums agree with exactnine',flush=True)
    s=start(['TowerRates7','TowerIndex8'])
    s+='def allow (i : Nat) : Nat := '+lookup(allow)+'\n'
    s+='def finalTest := bound8 fees graph8 incoming8 allow\n'
    emit('TowerRates8',s)
    i=0;batch=[]
    while i<len(lens):
        j=i+1
        while j<len(lens) and sum(lens[i:j+1])<=6600:j+=1
        n=f'TowerSum8a{i}';v=f'check8a{i}'
        s=start(['TowerRates8'])
        s=regions(s,v,'allAt 256 finalTest',steps(i,j,1))
        emit(n,s)
        batch.append((n,v))
        i=j
    s=start(['TowerRates8','TowerIndex9'])
    s=regions(s,'final9','negative9 incoming9 allow',steps(0,len(out),36))
    emit('TowerEnd9',s)
    s=start(['TowerEnd9','TowerStart7']+[n for n,v in batch])
    s+='theorem all8 : Region (allAt 256 finalTest) 0 410 :=\n  '+joinproof([v for n,v in batch])+'\n'
    emit('TowerChecked8',s)

# Collect the proofs in intervals to keep depth logarithmic.
def collect():
    imp=['TowerBlock','TowerAllRows']+[f'TowerSafe{i}' for i in range(4)]+[f'TowerBundles{i:02}' for i in range(24)]
    s=start(imp)+"""
def Span (p : ℕ → Prop) (a b : ℕ) := ∀ i, a ≤ i → i < b → p i

theorem span_one (p : ℕ → Prop) (a : ℕ) (h : p a) : Span p a (a+1) := by
  intro i lo hi
  rwa [show i = a by omega]

theorem span_join {p : ℕ → Prop} {a b c : ℕ} (l : Span p a b) (r : Span p b c) :
    Span p a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (by omega) hi

def validFactors (i : ℕ) := Safe (factors i)
def validWords (i : ℕ) := Region (RowTest factors (graph7 i) (incoming7 i) (words i)) 0 128

"""
    for i in range(14):
        s+=f'theorem fac{i} : validFactors {i} := safe_of_tests small{i} safe{i}\n'
    s+='\ntheorem allFactors : Span validFactors 0 14 :=\n  '+joinproof([f'(span_one validFactors {i} fac{i})' for i in range(14)],'span_join')+'\n\n'
    for i in range(107):
        s+=f'theorem row{i} : validWords {i} := valid{i}\n'
    s+='\ntheorem allWords : Span validWords 0 107 :=\n  '+joinproof([f'(span_one validWords {i} row{i})' for i in range(107)],'span_join')+'\n'
    emit('TowerTables',s)


def main():
    global output
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path,help='optional new directory for generated modules')
    a=p.parse_args()
    if a.out is not None:
        output=a.out.resolve()
        output.mkdir(parents=True,exist_ok=False)
    require(hashlib.sha256((root/'nine.json').read_bytes()).hexdigest() ==
            '7be9fe2d7b86a1e88f0dc0140c5a1eb4091dc03665ee1aafbad595052f43afed',
            'the certificate differs from the published one')
    factors()
    safety()
    all_bands()
    all_maps()
    fees()
    collect()
    require(len(emitted)==183,'unexpected number of generated modules')
    digest=hashlib.sha256(''.join(f'{k} {emitted[k]}\n' for k in sorted(emitted)).encode()).hexdigest()
    print('Generated module manifest SHA-256',digest)
    print('Wrote' if output is not None else 'Matched',len(emitted),'Lean modules.')

if __name__=='__main__':
    main()
