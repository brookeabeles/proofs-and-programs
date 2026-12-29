"""All comparisons in this file use integers or rational numbers only."""
from fractions import Fraction as F
from itertools import product
from math import prod,comb
from radius import A,C,exact
from functools import lru_cache

def partitions(s,limit,cap):
    if s==0:
        yield ()
    elif limit:
        for x in range(min(cap,s),0,-1):
            for rest in partitions(s-x,limit-1,x):
                yield (x,)+rest

def counts(n,m):
    if n==1:
        yield (m,)
    else:
        for x in range(m+1):
            for t in counts(n-1,m-x):
                yield (x,)+t

def brute(n,m,w):
    # Evaluate exp(m D) for every possible output law. No thresholds assumed.
    z=sum(w)
    factors=[[F(1)]+[(F(i,m)*z/v)**i for i in range(1,m+1)] for v in w]
    return min(prod(factors[i][c] for i,c in enumerate(t)) for t in counts(n,m))

def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    total=rows=0
    for n,m in product(range(1,11),range(1,23)):
        target,j=exact(n,m)
        best=F(0)
        for s in range(max(m-n,0),m+1):
            for r in partitions(s,n,m):
                arr=r+(0,)*(n-len(r))
                value=(sum(A(k) for k in arr)/m)**m*prod(C(k) for k in arr)
                best=max(best,value)
                assert value<=target
                if len(r)>1:
                    merged=((A(s)+n-1)/m)**m*C(s)
                    assert value<merged
                total+=1
        assert best==target
        rows+=1
    print(f"PASS {rows} parameter pairs, {total} exact corner classes modulo permutation")
    witnesses=grids=trials=0
    for n,m in product(range(1,6),range(1,10)):
        target,j=exact(n,m)
        w=(A(j),)+(F(1),)*(n-1)
        assert brute(n,m,w)==target
        witnesses+=1
        trials+=comb(m+n-1,n-1)
        for v in partitions(12,n,12):
            if len(v)==n:
                assert brute(n,m,tuple(map(F,v)))<=target
                trials+=comb(m+n-1,n-1)
                grids+=1
    print(f"PASS {witnesses} extremizers, {grids} positive target grids up to permutation, {trials} direct output-law comparisons")
    assert exact(2,2)[0]==F(25,16)
    assert exact(4,4)[0]==F(39,16)**4*F(2,3)**6
    print("PASS exact binary and four-token examples")

if __name__=="__main__":
    main()
