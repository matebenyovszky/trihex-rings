"""Generate one cross-parity contact per reflected patch, 42 bit-pair witnesses.
The result is untrusted. Pairs26.lean checks the frame equalities itself.
"""
from audit19 import *
V=sorted(grow({(0,0)}))
@lru_cache(None)
def bits(u,v):
    return [i for i,(g,x,y) in enumerate(N)
            if (x,y) in {act((g,a,b),u if g<6 else v)for a,b in B}]
def witness(p,q):
    for u in V:
        for v in V:
            if u==v:continue
            R=bits(u,v)
            A={mul(p,N[i]):i for i in R}
            j=next(j for j in R if mul(q,N[j]) in A)
            yield A[mul(q,N[j])]*144+j
def data():
    for k in range(15):
        for line in Path('cases20/g%d.txt'%k).read_text().splitlines():
            P=[tuple(map(int,t.split(','))) for z in line.split(';')[:2]for t in z.split()]
            if not any(g>=6 for g,x,y in P):continue
            i,j=next((i,j)for i,p in enumerate(P)if p[0]<6 for j,q in enumerate(P)if q[0]>=6 and q in choices(p))
            yield ' '.join(map(str,[64*i+j,*witness(P[i],P[j])]))
if __name__=='__main__':
    A=list(data())
    assert len(A)==573
    Path('pairs26.txt').write_bytes(('\n'.join(A)+'\n').encode())
