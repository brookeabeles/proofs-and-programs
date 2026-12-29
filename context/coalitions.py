"""Reference calculation for the separate, relaxed theorem in the note.
Exponential in the number of sections. No compiler verification of this file.
Each bit corresponds to one section, least significant first.
"""
from itertools import product

def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

def check_table(f):
    if not f or len(f)&(len(f)-1) or f[0]!=0 or any(type(x)!=int or x<0 for x in f):
        raise ValueError("expected a normalized table on all subsets")
    if not all(f[t]<=f[s] for s in range(len(f)) for t in subsets(s)):
        raise ValueError("loss budget must be monotone")

def closure(f):
    """Optimal partition cost. For monotone tables this equals cover cost."""
    check_table(f)
    g = list(f)
    for s in range(1,len(f)):
        for t in subsets(s):
            if t and t!=s:
                g[s] = min(g[s],g[t]+g[s^t])
    return tuple(g)

def submodular(g):
    return all(g[x]+g[y]>=g[x|y]+g[x&y] for x in range(len(g)) for y in range(len(g)))

def caps(n,r,d,g):
    k=len(r)
    if len(d)!=k or len(g)!=1<<k or sum(r)>n:
        raise ValueError("inconsistent problem")
    D=[max(x-y,0) for x,y in zip(r,d)]
    b=[]
    for i in range(k):
        S=(1<<k)-(1<<(i+1))
        H=min(g[t]+sum(D[j] for j in range(i+1,k) if not (t>>j)&1)
              for t in subsets(S))
        b.append(n-sum(r[i+1:])+H)
    return tuple(b)

def greedy(n,r,d,g):
    """Returns the candidate. Only guaranteed when g is closed and submodular."""
    a=[]
    for v,b in zip(d,caps(n,r,d,g)):
        a.append(min(v,b-sum(a)))
    return tuple(a)

def verify():
    if not __debug__:
        raise RuntimeError("run without -O")
    # Exhaust all normalized monotone tables on three sections, values 0..3.
    tables=set()
    total=0
    for tail in product(range(4),repeat=7):
        try:
            g=closure((0,)+tail)
        except ValueError:
            continue
        total+=1
        tables.add(g)
    good=[g for g in sorted(tables) if submodular(g)]
    pairs=inputs=0
    for g in good:
        for r in [(1,1,1),(0,2,1),(1,2,0),(0,0,2),(2,1,2)]:
            for n in (sum(r),sum(r)+1):
                values={d:greedy(n,r,d,g) for d in product(range(4),repeat=3)}
                for d,a in values.items():
                    inputs+=1
                    assert sum(a)<=n and all(min(t,u)<=v<=u for t,u,v in zip(r,d,a))
                    # Check every simultaneous increase, up to the first change.
                    for e in product(*(range(x,4) for x in d)):
                        if d==e:
                            continue
                        C=sum(1<<i for i in range(3) if d[i]<e[i])
                        t=(C&-C).bit_length()-1
                        if t:
                            pairs+=1
                            assert sum(max(a[j]-values[e][j],0) for j in range(t))<=g[C]
    print(f"PASS  {total} monotone tables, {len(tables)} closures, {len(good)} submodular closures")
    print(f"PASS  {inputs} allocations, {pairs} multi-input comparisons with nonempty prefix")
    # Test the necessity argument for each non-submodular closed table.
    bad=0
    for g in sorted(tables):
        if submodular(g):
            continue
        B,x,y=next((a,x,y) for a in range(8) for x in (1,2,4) for y in (1,2,4)
                   if x!=y and not a&(x|y) and g[a|x]+g[a|y]<g[a]+g[a|x|y])
        assert B and B&(B-1)==0
        f6=tuple(g[(x if s&2 else 0)|(B if s&8 else 0)|(y if s&32 else 0)]
                 for s in range(64))
        M=max(g)+1
        r=(0,M,0,M,0,M)
        low=(3*M,0,3*M,0,3*M,0)
        high=low[:-1]+(M,)
        a=greedy(3*M,r,low,f6)
        b=greedy(3*M,r,high,f6)
        assert sum(max(a[j]-b[j],0) for j in range(5))>g[y]
        bad+=1
    print(f"PASS  all {bad} non-submodular closures produce a strict three-receiver obstruction")

if __name__=="__main__":
    verify()
