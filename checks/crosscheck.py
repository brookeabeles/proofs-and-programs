"""Small exact checks independent of the two packages. Run with Python 3.12."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
if not __debug__:
    raise RuntimeError("Enable assertions")

# Submodular examples given by union cardinalities, including overlaps.
cases=inputs=0
for k in range(1,5):
    for masks in [(0,)*k,(1,)*k,(1,3,2,6)[:k],(3,5,6,9)[:k]]:
        subsets=[[a for size in range(k-i+1) for a in combinations(range(i,k),size)] for i in range(1,k+1)]
        def price(a):
            u=0
            for j in a: u |= masks[j]
            return u.bit_count()
        costs={a:price(a) for a in subsets[0]}
        for r in product(range(3),repeat=k):
            N=sum(r)+1
            predicted=max(sum(r[j] for j in a)-costs[a] for a in subsets[0])
            largest=0
            for d in product(sorted({0,1,2,N}),repeat=k):
                held=0
                for i,sets in enumerate(subsets):
                    # Direct cut bound after forcing any subset up to its reservation.
                    cap=min(N+costs[a]-sum(r[j] if j in a else min(r[j],d[j]) for j in range(i+1,k)) for a in sets)
                    grant=min(d[i],cap-held)
                    assert grant>=min(d[i],r[i])
                    held+=grant
                assert held<=N
                largest=max(largest,min(N,sum(d))-held)
                inputs+=1
            assert largest==predicted
            cases+=1
print('PASS worst unused capacity:',cases,'configurations,',inputs,'request vectors')

# Compare exp(M D(q||p)) exactly over all count vectors at each one-index target.
def counts(n,m):
    if n==1:
        yield (m,)
    else:
        for a in range(m+1):
            for t in counts(n-1,m-a):
                yield (a,)+t
pairs=targets=laws=0
for n,m in product(range(1,6),range(1,10)):
    values=[]
    for j in range(max(0,m-n),m+1):
        a=F((j+1)**(j+1),j**j)
        z=a+n-1
        predicted=(z/m)**m*(F(j,j+1)**(j*(j+1)) if j else 1)
        weights=(a,)+(1,)*(n-1)
        actual=min(prod((c*z/(m*w))**c for c,w in zip(v,weights)) for v in counts(n,m))
        assert actual==predicted
        values.append(actual)
        targets+=1
    for w in product(range(1,4),repeat=n):
        z=sum(w)
        costs=[prod(F(c*z,m*b)**c for c,b in zip(v,w)) for v in counts(n,m)]
        assert min(costs)<=max(values)
        laws+=len(costs)
    pairs+=1
print('PASS output-to-target divergence:',pairs,'parameter pairs,',targets,'corner targets,',laws,'grid-law comparisons')
