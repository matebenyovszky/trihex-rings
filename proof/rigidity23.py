"""No SAT library. Exhaust all solutions by positive exact-cover branching."""
from audit19 import *
ALL=(1<<144)-1
def bitset(v):return sum(1<<j for j in v)
def shifts(ref):
    V=grow({(0,0)})
    half=(1<<72)-1
    patterns=[bitset(i for i,(g,x,y) in enumerate(N)
                     if (x,y) in {act((g,a,b),u) for a,b in B})for u in V]
    return set(patterns)if ref else {(p&half)|(q&~half)for p in patterns for q in patterns}
def incidence(L):
    P=sum(L,())
    forbidden={act(p,u) for p in L[-1] for u in W}
    openCells={act(p,u) for p in P for u in W}-forbidden
    C={(0,0)}
    while (H:=grow(C)&openCells)!=C:C=H
    assert C<=openCells and all(any(act(p,w) in C for p in P) for w in W)
    hits=defaultdict(list)
    for p in P:
        for i,col in enumerate(N):hits[mul(p,col)].append(i)
    rows=set();bad=[0]*144
    for p,idx in hits.items():
        m=bitset(idx)
        assert m.bit_count()==len(idx)
        if p[1:] in C:rows.add(m)
        for i in idx:bad[i]|=m^(1<<i)
    return sorted(rows,key=int.bit_count),bad
def solve(rows,bad):
    def go(on,off):
        best=145
        for r in rows:
            if r&on:continue
            u=r&~off
            if not u:return
            if u.bit_count()<best:
                best=u.bit_count();b=u
                if best==1:break
        if best==145:
            # No conflict-free variable may still be undecided.
            assert (on|off)==ALL
            yield on
            return
        while b:
            x=b&-b;b-=x
            yield from go(on|x,off|bad[x.bit_length()-1])
    return set(go(0,0))
if __name__=='__main__':
    assert __debug__
    A=generate()
    count=Counter()
    for i,L in enumerate(A):
        ref=any(p[0]>=6 for p in sum(L,()))
        d=solve(*incidence(L))
        assert d==shifts(ref),(i,ref,len(d))
        count[ref,len(d)]+=1
        if i%100==0:print(i,count,flush=True)
    print(count)
    assert count=={(True,7):573,(False,49):113}
