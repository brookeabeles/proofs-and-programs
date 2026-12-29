"""Independent, optional check. z3-solver 4.15.4.0, no Dafny imports.
Each possible input gets independent integer variables. Constraints are ONLY
the problem axioms. No cut, recurrence or equality of shared prefixes is
assumed. All examples use finite demand domains. Run without python -O.
"""
import z3 as z
from itertools import product,accumulate
from coalitions import greedy


def model(n,r,domains,f):
    s=z.Solver()
    A={d:z.IntVector("v%d"%j,len(r)) for j,d in enumerate(product(*domains))}
    for d,v in A.items():
        s.add(z.Sum(v)<=n)
        for l,u,x in zip(r,d,v):
            s.add(min(l,u)<=x,x<=u)
        for e,w in A.items():
            if d==e or any(x>y for x,y in zip(d,e)):
                continue
            C=sum(1<<i for i,(x,y) in enumerate(zip(d,e)) if x<y)
            t=(C&-C).bit_length()-1
            # Maximal unchanged leading prefix. Its loss dominates all shorter ones.
            if t:
                s.add(z.Sum([z.If(v[i]>w[i],v[i]-w[i],0) for i in range(t)])<=f[C])
    assert s.check()==z.sat
    return s,A

def query(s,*cs):
    s.push()
    s.add(*cs)
    result=s.check()
    s.pop()
    assert result!=z.unknown
    return result

def positive(n,r,f):
    s,A=model(n,r,[range(4)]*3,f)
    exact=[]
    better=[]
    for d,v in A.items():
        candidate=greedy(n,r,d,f)
        exact.extend(x==y for x,y in zip(v,candidate))
        better.extend(x>y for x,y in zip(accumulate(v),accumulate(candidate)))
    assert query(s,*exact)==z.sat
    assert query(s,z.Or(*better))==z.unsat
    print(f"PASS  n={n}, r={r}, f={f}  feasible and no better prefix on {len(A)} vectors")

def obstruction():
    # Three receivers with fixed request 3 interleaved with three binary demands.
    # Loss allowance one for a nonempty proper coalition of sources, two for all.
    f=tuple((0 if s&42==0 else 2 if s&42==42 else 1) for s in range(64))
    s,A=model(3,(0,1,0,1,0,1),[[3],[0,1]]*3,f)
    claims=[]
    for u in [0,1]:
        d=(3,0,3,0,3,u)
        for t in [1,3,5]:
            x=z.Sum(A[d][:t])
            best=next(v for v in range(3,-1,-1) if query(s,x>=v)==z.sat)
            claims.append(x==best)
            print(f"y={u}, prefix={t}, independently maximized total={best}")
    assert query(s,*claims)==z.unsat
    print("PASS  no single policy can attain those six optima simultaneously")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    print("Z3",z.get_version_string())
    positive(3,(0,1,1),(0,)*8)
    positive(4,(1,1,1),(0,1,1,1,1,1,1,1))
    positive(4,(0,2,1),(0,0,1,1,2,2,2,2))
    obstruction()
