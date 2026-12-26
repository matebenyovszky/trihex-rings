"""Independent standard-library replay. Run inside gen19 with assertions enabled."""
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from pathlib import Path
import json
I=(0,0,0)
U=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
B=frozenset([(0,0),(1,0),(0,1)])
def neighbors(z):
    x,y=z
    return {(x+i,y+j)for i,j in U}
def grow(B):return set(B).union(*(neighbors(u) for u in B))
W=grow(B)
def act(p,z):
    g,x,y=p;i,j=z
    a,b=U[(g+(g>=6))%6];c,d=U[(g+(g<6))%6]
    return x+a*i+c*j,y+b*i+d*j
def mul(p,q):
    g,h=p[0],q[0]
    return (g+(h if g<6 else -h))%6+6*((g>=6)^(h>=6)),*act(p,q[1:])
def inv(p):
    g,x,y=p
    g=g if g>=6 else (-g)%6
    return (g,*act((g,0,0),(-x,-y)))
@lru_cache(None)
def solid(p):return frozenset(act(p,u) for u in B)
@lru_cache(None)
def outer(p):return frozenset(grow(solid(p))-solid(p))
D=set(map(tuple,json.loads(Path('rules19.json').read_text())))
assert len(D)==23 and all(solid(t).isdisjoint(B) and outer(t)&B for t in D)
D|={inv(p) for p in D}
@lru_cache(None)
def choices(p):return {mul(p,t) for t in D}
def extensions(L):
    P=sum(L,())
    occupied=set().union(*(solid(p) for p in P))
    target=grow(occupied)-occupied
    owner={c:p for p in P for c in solid(p)}
    candidates=set().union(*(choices(p) for p in L[-1]))
    accepted=[]
    for q in sorted(candidates):
        if not (solid(q)&target) or solid(q)&occupied:continue
        if any(owner[c]not in choices(q) for c in outer(q)&occupied):continue
        accepted.append(q)
    options={c:{p for p in accepted if c in solid(p)}for c in target}
    @lru_cache(None)
    def incompatible(p):
        return {q for q in accepted if solid(q)&solid(p) or (outer(p)&solid(q) and q not in choices(p))}
    def exact(F,R,A):
        if not F:
            yield L+(tuple(sorted(A)),)
            return
        i=min(F,key=lambda c:(len(options[c]&R),c))
        for p in sorted(options[i]&R):
            yield from exact(F-solid(p),R-incompatible(p),A+[p])
    yield from exact(target,set(accepted),[])
def generate():
    stages=[((I,),)]
    for i in range(3):
        stages=[T for L in stages for T in extensions(L)]
        print('depth',i+1,len(stages),flush=True)
    return stages
N=[(g,*z) for g in range(12)for z in sorted(W)]
def audit(L,R,F):
    P=sum(L,())
    bad={act(p,u)for p in L[-1]for u in W}
    openCells={act(p,u) for p in P for u in W}-bad
    assert (0,0) in openCells
    core={(0,0)}
    while (H:=grow(core)&openCells)!=core:core=H
    assert all(any(act(p,u)in core for p in P)for u in W)
    # Forward incidences. Preserve distinct source indices and actual placement collisions.
    hits=defaultdict(list)
    for p in P:
        for i,col in enumerate(N):hits[mul(p,col)].append(i)
    assert R<={tuple(sorted(J)) for p,J in hits.items() if p[1:] in core}
    assert F<={tuple(sorted(t))for J in hits.values()for t in combinations(J,2)}
def standalone(R,F,T):
    # Check the three gap cases and each coincident pair with bit sets.
    masks=sorted(sum(1<<j for j in r)for r in R)
    conflict=[0]*144
    for i,j in F:conflict[i]|=1<<j;conflict[j]|=1<<i
    def possible(on,off):
        best=145
        for r in masks:
            if r&on:continue
            u=r&~off
            if not u:return False
            if u.bit_count()<best:
                best=u.bit_count();b=u
        if best==145:return True
        while b:
            x=b&-b;b-=x
            if possible(on|x,off|conflict[x.bit_length()-1]):return True
        return False
    for a in T:
        assert not possible(0,sum(1<<i for i in a))
        for i,j in combinations(a,2):
            assert conflict[i]>>j&1 or not possible((1<<i)|(1<<j),conflict[i]|conflict[j])
def kaplan(L):
    motions=L[1]
    shapes=[solid(p)for p in sum(L,())]
    sym=[(g,*u)for g in range(12)for u in B if solid((g,*u))==B]
    assert len(sym)==6
    def works(p):
        return all(A==C or not A&C for A in shapes for t in motions for C in [solid(mul(p,t))])
    return all(map(works,motions)),all(any(works(mul(p,q)) for q in sym)for p in motions)
if __name__=='__main__':
    assert __debug__
    A=generate()
    assert len(A)==len(set(A))==686 and sorted(A)==sorted(tuple(tuple(map(tuple,l))for l in L)for L in json.load(open('d3.json')))
    roots=sorted({L[:2]for L in A});assert len(roots)==15
    print('Kaplan on first surrounds',Counter(map(kaplan,roots)),flush=True)
    for i,root in enumerate(roots):
        data=[tuple(map(int,z.split()))for z in Path(f'proofs/g{i:02}.table').read_text().splitlines()]
        R={r[1:]for r in data if r[0]==1};F={r[1:]for r in data if r[0]==2};T=[r[1:]for r in data if r[0]==3]
        assert len(data)==len(R)+len(F)+len(T)
        assert T==[tuple(j for j,(g,x,y) in enumerate(N)if g==0 and (x-y)%3==k)for k in range(3)]
        standalone(R,F,T)
        Z=[L for L in A if L[:2]==root]
        for L in Z:audit(L,R,F)
        print(i,len(Z),len(R),len(F),'checked',flush=True)
    print('All 686 placements and 15 common tables checked.')
