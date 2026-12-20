"""Check an order-nine certificate for triangle-free simple graphs on 25 vertices.

Run with python exactnine.py nine.json. Python standard library only.
All operations on certificate coefficients are exact, signed integer operations.
"""
from collections import defaultdict
from functools import cache
from pathlib import Path
import json
import sys

@cache
def masks(g):
    return tuple(s for s in range(1<<len(g))
                 if all(not (s>>i&1 and s&t) for i,t in enumerate(g)))

def extend(g,s):
    return tuple(t+((s>>i&1)<<len(g)) for i,t in enumerate(g))+(s,)

def require(valid,reason):
    if not valid:raise ValueError(reason)

def integer(x):
    return type(x) is int

def validate(tables):
    require(len(tables)==10 and len(tables[0])==1,'bad number of levels or roots')
    shapes=[]
    for b,lev in enumerate(tables):
        shapes.append([])
        for g,children in lev:
            require(len(g)==b and all(integer(x) and 0<=x<1<<b for x in g),'bad row length or range')
            for i,r in enumerate(g):
                require(not r>>i&1,'loop')
                for j,t in enumerate(g):
                    require((r>>j&1)==(t>>i&1),'nonsymmetric adjacency')
                    require(not (r>>j&1 and r&t),'triangle')
            shapes[b].append(tuple(g))
            if b==9:require(children==[],'terminal with children')
    # Multiplicities need not be supplied. Each extension of every prefix
    # has its own label. A validated permutation preserves its embedding count.
    weight=[1]
    levels=[]
    for b in range(9):
        nxt=[0]*len(shapes[b+1])
        layer=[]
        for i,(_,children) in enumerate(tables[b]):
            g=shapes[b][i]
            steps=[]
            require(len(children)==len(masks(g)),'wrong number of independent masks')
            for s,(j,p) in zip(masks(g),children):
                require(integer(j) and 0<=j<len(nxt),'child index out of bounds')
                require(all(integer(a) for a in p) and sorted(p)==list(range(b+1)),'bad permutation')
                h=shapes[b+1][j]
                for k,t in enumerate(extend(g,s)):
                    require(t==sum(((h[p[k]]>>r)&1)<<a for a,r in enumerate(p)),'relabeling mismatch')
                # Pull back the neighbours of a later vertex to the old labels.
                # Labels not yet present are unchanged.
                if b==8:
                    inv=None
                else:
                    perm=p+list(range(b+1,8))
                    inv=bytes(sum(((t>>r)&1)<<a for a,r in enumerate(perm)) for t in range(256))
                steps.append((s,j,inv))
                nxt[j]+=weight[i]
            layer.append(steps)
        require(min(nxt)>0,'unreachable entry')
        print(b+1,'labels',sum(nxt),'representatives',len(nxt),'extensions',sum(map(len,layer)))
        levels.append(layer)
        weight=nxt
    return shapes,levels,weight

def paths(step,b,i):
    for x,j,p in step[b][i]:
        for y,k,q in step[b+1][j]:
            yield x,p[y],k,p,q

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def columns(rows,n):
    require(all(len(a)==n and all(map(integer,a)) for a in rows),'bad integer vector')
    return list(zip(*rows)) if rows else [()]*n

def group(entries,n):
    out=[[] for _ in range(n)]
    for i,a in entries:
        require(integer(i) and 0<=i<n,'unknown base')
        out[i].append(a)
    return out

def verify(data,detail=False):
    shapes,step,mult=validate(data['tables'])
    out=[0]*len(mult)
    print('rules',*(len(data[key]) for key in ('cuts','singles','pairs')),flush=True)
    single=group(data['singles'],len(shapes[7]))
    pair=group(data['pairs'],len(shapes[5]))
    cut=group([(i,(w,c)) for i,w,c in data['cuts']],len(shapes[7]))
    count2=0
    for i,g in enumerate(shapes[7]):
        # The 18 remaining vertices give a cut test and ordinary squares.
        I=masks(g)
        C=dict(zip(I,columns(single[i],len(I))))
        constant=0
        fee=defaultdict(int)
        mono=defaultdict(int)
        for w,c in cut[i]:
            require(integer(w) and w>0 and len(c)==7+len(I),'bad cut weight or size')
            require(all(integer(x) and x in (0,1) for x in c),'nonbinary coloring')
            color=dict(zip(I,c[7:]))
            A=sum(c[j]==c[k] for j,r in enumerate(g) for k in range(j) if r>>k&1)
            constant+=2*w*(A-26)
            for x in I:
                fee[x]+=36*w*sum(c[j]==color[x] for j in range(7) if x>>j&1)
                for y in I:
                    if not x&y and color[x]==color[y]:mono[x,y]+=306*w
        Q={(x,y):18*dot(C[x],C[y]) for x in I for y in I}
        for x,t,h,_,_ in paths(step,7,i):
            count2+=1
            y=t&127
            out[h]+=constant+fee[x]+(mono[x,y] if t>>7 else 0)+Q[x,x]+17*Q[x,y]
    print('two-vertex extensions',count2,'bases traversed',len(shapes[7]))
    print('bases with pair rules',sum(bool(a) for a in pair))
    pre=out.copy()
    count=0
    for i,g in enumerate(shapes[5]):
        # The 20 remaining vertices give squares of sums over ordered pairs.
        if not pair[i]:continue
        I=masks(g)
        types=[(x,y,e) for x in I for y in I if x<=y for e in range(2-int(bool(x&y)))]
        C=columns(pair[i],len(types))
        index=[-1]*2048
        for a,(x,y,e) in enumerate(types):
            index[x+32*y+1024*e]=index[y+32*x+1024*e]=a
        def key(x,y,k):
            j=index[(x&31)+32*(y&31)+1024*((y>>k)&1)]
            require(j>=0,'invalid pair type')
            return j
        Q=[[380*dot(a,b) for b in C] for a in C]
        for x,y,k,p,q in paths(step,5,i):
            u=key(x,y,5)
            row=Q[u]
            for z,l,r in step[7][k]:
                a=p[q[z]]
                const=2*row[u]+72*row[key(y,a,6)]
                for w,h,_ in step[8][l]:
                    d=p[q[r[w]]]
                    out[h]+=const+306*row[key(a,d,7)]
                    count+=1
    print('four-vertex extensions used (active pair bases)',count)
    print('minimum coefficient',min(out))
    print('maximum coefficient',max(out))
    print('nonnegative coefficients',sum(v>=0 for v in out))
    require(max(out)<0,'a terminal coefficient is nonnegative')
    if detail:return out,mult,pre
    return True

if __name__=='__main__':
    file=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('nine.json')
    verify(json.loads(file.read_text(encoding='ascii')))
    print('Verified. All coefficients are strictly negative.')
