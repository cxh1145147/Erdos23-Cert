"""Independent audit of the integer totals, summing scores in reverse order.

For every terminal graph H this program evaluates the scores on *all* 9!
orders of its vertices, including zero contributions.  Prefix lookup is by
brute force over permutations of each base, without using certificate
transitions.  The aggregate must be |Aut(H)| times the forward coefficient.
"""
import json
import sys
from itertools import combinations, permutations
from collections import defaultdict
from functools import cache
from pathlib import Path
from math import factorial

def require(valid,reason):
    if not valid:raise ValueError(reason)

def bit(g,i,j):
    return g[i]>>j&1

def aut(g):
    n=len(g)
    keys=[(r.bit_count(),tuple(sorted(g[j].bit_count() for j in range(n) if r>>j&1))) for r in g]
    pool=[[j for j in range(n) if keys[i]==keys[j]] for i in range(n)]
    order=sorted(range(n),key=lambda i:len(pool[i]))
    f=[-1]*n
    def visit(k,avail):
        if k==n:return 1
        i=order[k]
        cnt=0
        for j in pool[i]:
            if (avail>>j)&1 and all(bit(g,i,h)==bit(g,j,f[h]) for h in order[:k]):
                f[i]=j
                cnt+=visit(k+1,avail^(1<<j))
        return cnt
    return visit(0,(1<<n)-1)

def induced(g,p):
    return tuple(sum(bit(g,x,y)<<j for j,y in enumerate(p)) for x in p)

def subgraphs(g,b):
    for S in combinations(range(9),b):
        T=tuple(i for i in range(9) if i not in S)
        W=[sum(bit(g,x,y)<<i for i,y in enumerate(S)) for x in T]
        A=induced(g,S)
        yield T,W,A

def independent(g):
    return [x for x in range(2**len(g)) if all(
        not bit(g,i,j) for i,j in combinations([k for k in range(len(g)) if x>>k&1],2))]

@cache
def pull(p):
    return bytes(sum(((x>>j)&1)<<i for i,j in enumerate(p)) for x in range(2**len(p)))

def lookup(b,reps):
    table=defaultdict(list)
    for i,g in enumerate(reps[b]):
        for p in permutations(range(b)):
            inv=tuple(p.index(j) for j in range(b))
            table[induced(g,p)].append((i,inv))
    require(all(len(set(i for i,p in group))==1 for group in table.values()),'duplicate base')
    print('prefixes',b,len(table),flush=True)
    return table

def single_table(data,g,i):
    I=independent(g)
    ix={x:j for j,x in enumerate(I)}
    C=[(w,c) for k,w,c in data['cuts'] if k==i]
    F=[a for k,a in data['singles'] if k==i]
    def evaluate(x,y,edge):
        s=0
        for w,c in C:
            col=c[:7]+[c[7+ix[x]],c[7+ix[y]]]
            inner=sum(bit(g,a,b) for a,b in combinations(range(7),2) if col[a]==col[b])
            arms=sum(m>>j&1 for m,k in [(x,7),(y,8)] for j in range(7) if col[j]==col[k])
            last=edge*int(col[7]==col[8])
            s+=w*(4*(inner-26)+36*arms+612*last)
        for a in F:
            r,t=a[ix[x]],a[ix[y]]
            s+=18*(r*r+t*t+34*r*t)
        return s
    return {(x,y,e):evaluate(x,y,e) for x in I for y in I if x<=y for e in [0,1] if not e or not x&y}

def pair_table(data,g,i):
    I=independent(g)
    classes=[(x,y,e) for x in I for y in I if x<=y for e in [0,1] if not e or not x&y]
    ix={(x,y,e):j for j,(x,y,e) in enumerate(classes)}
    for j,(x,y,e) in enumerate(classes):ix[y,x,e]=j
    F=[a for k,a in data['pairs'] if k==i]
    C=list(zip(*F)) if F else [()]*len(classes)
    M=[[380*sum(a*b for a,b in zip(r,t)) for r in C] for t in C]
    return ix,M

def four(ix,M,w,e):
    # Six unordered pairs listed so complementary edges have index sum 5.
    a,b,c,d=w
    p=ix[a,b,e[0]];q=ix[a,c,e[1]];r=ix[a,d,e[2]]
    s=ix[b,c,e[3]];t=ix[b,d,e[4]];u=ix[c,d,e[5]]
    P,Q,R,S,T,U=M[p],M[q],M[r],M[s],M[t],M[u]
    # Among 24 orders each pair occurs first four times, each unordered
    # adjacent pair of edges twice, and each complementary pair eight times.
    same=P[p]+Q[q]+R[r]+S[s]+T[t]+U[u]
    adjacent=P[q]+P[r]+P[s]+P[t]+Q[r]+Q[s]+Q[u]+R[t]+R[u]+S[t]+S[u]+T[u]
    disjoint=P[u]+Q[t]+R[s]
    return 8*same+144*adjacent+2448*disjoint

def reverse(data):
    reps=[[tuple(g) for g,_ in lev] for lev in data['tables']]
    single=lookup(7,reps);pair=lookup(5,reps)
    S=[single_table(data,g,i) for i,g in enumerate(reps[7])]
    P=[pair_table(data,g,i) for i,g in enumerate(reps[5])]
    first=[];totals=[];mult=[]
    for j,H in enumerate(reps[9]):
        s=0
        for (a,b),(x,y),g in subgraphs(H,7):
            e=bit(H,a,b)
            for i,p in single[g]:
                q=pull(p)
                c,d=q[x],q[y]
                s+=S[i][min(c,d),max(c,d),e]
        m=aut(H)
        require(m>0 and factorial(9)%m==0 and s%m==0,'orbit divisibility')
        first.append(s//m);mult.append(factorial(9)//m)
        for T,W,g in subgraphs(H,5):
            e=tuple(bit(H,a,b) for a,b in combinations(T,2))
            for i,p in pair[g]:
                q=pull(p)
                ix,M=P[i]
                s+=four(ix,M,[q[x] for x in W],e)
        require(s%m==0 and s<0,(j,m,s))
        totals.append(s//m)
        if (j+1)%500==0:print('checked',j+1,flush=True)
    print('reverse sums',len(totals),sum(mult),min(totals),max(totals),flush=True)
    return totals,mult,first

if __name__=='__main__':
    p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('nine.json')
    data=json.loads(p.read_text(encoding='ascii'))
    from exactnine import verify
    fwd=verify(data,True)
    rev=reverse(data)
    require(rev==fwd,'forward and reverse results differ')
    print('Agreement on every coefficient, every orbit size and every cut/single subtotal.')
