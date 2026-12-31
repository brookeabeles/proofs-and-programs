"""Exact finite checks for the reconstruction theorem. Python 3.9+, stdlib only.

Every connected unicyclic graph can be built from its cycle by adding leaves.
We cover all these constructions through seven vertices, including repeated
isomorphism types. We also test some larger cases. For each induced graph
we average the squared Pfaffian directly over ranks, with no cycle formulas.
"""
from functools import cache
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial

def cycle(g):
    return tuple(sorted((i, (i+1) % g)) for i in range(g))

def canonical(S, edges):
    index = {v: i for i, v in enumerate(S)}
    return tuple(sorted((index[i], index[j]) for i,j in edges if i in index and j in index))

def pf_terms(V, edges):
    if not V:
        yield 1, ()
        return
    i = V[0]
    for k, j in enumerate(V[1:], 1):
        if (i, j) in edges:
            for a, rest in pf_terms(V[1:k]+V[k+1:], edges):
                yield a*(-1)**(k+1), ((i, j),) + rest

@cache
def D(n, E):
    if n % 2:
        return F(0)
    terms = list(pf_terms(tuple(range(n)), E))
    if len(terms) <= 1:
        return F(len(terms))  # each summand has modulus one
    s = 0
    for r in permutations(range(n)):
        pf = sum(a*(-1)**sum(r[i] > r[j] for i,j in pairs) for a,pairs in terms)
        s += pf**2
    return F(s, factorial(n))

def coeffs(V, E):
    return tuple(sum((D(k, canonical(S, E)) for S in combinations(V, k)), F(0))
                 for k in range(len(V)+1))

def check(n, E):
    V = tuple(range(n))
    original = coeffs(V, E)
    cards = sorted(coeffs(V[:v]+V[v+1:], E) for v in V)
    ans = [sum(t[k] for t in cards)/(n-k) for k in range(n)]
    if n % 2:
        ans.append(F(0))
    elif any(t[2] == n-1 for t in cards):
        ans.append(min(t[n-2] for t in cards))
    else:
        ans.append(D(n, canonical(V, cycle(n))))
    assert tuple(ans) == original, (n, E, cards, original, ans)

count = 0
for n in range(3, 8):
    for g in range(3, n+1):
        for parents in product(*(range(i) for i in range(g, n))):
            check(n, cycle(g)+tuple(zip(parents, range(g,n))))
            count += 1
print('Unicyclic constructions of orders 3 through 7 verified:',count)
for g in range(3,9):
    check(8,cycle(g)+tuple((i-1,i) for i in range(g,8)))
print('Verified an eight-vertex construction of each girth from 3 to 8.')
for g,t in [(4,F(4,3)),(6,F(34,15))]:
    assert D(g,canonical(tuple(range(g)),cycle(g))) == t
print('Checked cycle weights 4/3 and 34/15 by exact averaging.')
