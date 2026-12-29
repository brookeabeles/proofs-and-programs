"""Independent 100-digit score oracle and exhaustive small-vector tests."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from collections import Counter
from stateless import sample, plan, draw, _core
from test_radius import counts
from prism_check import CASES
from radius import radius


def dec(x):
    v=F(x)
    return D(v.numerator)/v.denominator


def reference(x,h,t,k,p):
    order=sorted(range(len(x)),key=lambda j:(-x[j],j))[:k]
    z=[dec(u)/dec(t) for u in x]
    w=[(v-max(z)).exp() for v in z]
    tot=sum(w[i] for i in order)
    take=[]
    for i in order:
        take.append(i)
        if sum(w[j] for j in take)*p.denominator>=tot*p.numerator:
            break
    return take,z,w


def check(x,h,t,k,p):
    m=1<<h
    out,r=plan(x,bits=h,temperature=t,top_k=k,top_p=p)
    take,z,w=reference(x,h,t,k,p)
    assert all(out[i]==0 for i in range(len(x)) if i not in take)
    cost=[[D(0)]+[a*(D(a).ln()-z[j]) for a in range(1,m+1)] for j in take]
    value=sum(cost[i][out[j]] for i,j in enumerate(take))
    best=min(sum(cost[i][a] for i,a in enumerate(v)) for v in counts(len(take),m))
    assert abs(best-value)<D("1e-80"),(x,h,t,k,p,out,value,best)
    kl=(value/m+max(z)+(sum(w[j] for j in take)/m).ln())
    assert -D("1e-80")<=kl<=radius(len(take),m)[0]+D("1e-40")
    freq=Counter(draw(out,j) for j in range(m))
    assert tuple(freq[i] for i in range(len(x)))==out
    return m


def reject(x,seed=0,**opts):
    try:
        sample(x,seed,**opts)
    except ValueError:
        return
    raise AssertionError("invalid input was accepted")


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    number=seeds=0
    with localcontext() as ctx:
        ctx.prec=100
        for x in product((-1,0,1),repeat=3):
            for h,t,k,p in product(range(4),(F(1),F(3,2)),range(1,4),
                                   (F(1,3),F(1,2),F(2,3),F(9,10),F(1))):
                seeds+=check(x,h,t,k,p)
                number+=1
        for _,x,h,t,k,p in CASES:
            seeds+=check(x,h,t,k,F(p))
            number+=1
        print(f"PASS {number} plans vs exhaustive objective at 100 digits, {seeds} seed draws")
        boxcount=0
        for r in (1,2,6,12,30,64):
            for a,b in product(range(0,40),(1,2,3,7,100)):
                box=_core.Weight(a,b,1<<r,r)
                v=(-D(a)/b).exp()*(1<<r)
                assert box.lo<=v<=box.hi
                boxcount+=1
            for c in [0,1,2,4,5,17,63,100,1234567,2**32,2**64]:
                box=_core.Key(5,7,c,r,1<<r)
                v=(((c+1)*D(c+1).ln()-(c*D(c).ln() if c else 0))*7-5)*(1<<r)
                assert box.lo<=v<=box.hi
                boxcount+=1
        print(f"PASS {boxcount} numerical enclosure cross-checks")
        for h in [16,32,64]:
            c,r=plan((2,1,0,-1),bits=h)
            assert sum(c)==1<<h
            take,z,_=reference((2,1,0,-1),h,1,4,F(1))
            def key(j,i):
                return (j+1)*D(j+1).ln()-(j*D(j).ln() if j else 0)-z[i]
            assert max(key(c[i]-1,i) for i in take if c[i])<=min(key(c[i],i) for i in take)
            assert c==plan((12,11,10,9),bits=h)[0]
            print(f"PASS {h}-bit marginal checks and shift invariance, tickets={c}")
        assert plan((1.0,0.1,-2.5),bits=4)[0]==plan(tuple(map(F,(1.0,0.1,-2.5))),bits=4)[0]
        assert plan((1,0),bits=0,top_k=1)[0]==(1,0)
        assert plan((0,-10**20),bits=2)[0]==(4,0)
        assert sample((2,1,0,-1),10,bits=4)==1
    for x in ((), [], (float("inf"),), (float("nan"),), (True,)):
        reject(x,bits=1)
    for seed in (-1,2):
        reject((0,1),seed,bits=1)
    for opts in (dict(top_k=0),dict(top_p=0),dict(temperature=0),dict(top_p=2)):
        reject((0,1),bits=4,**opts)
    print("PASS boundary, interface, invalid-input and extreme-logit tests")


if __name__=="__main__":
    main()
