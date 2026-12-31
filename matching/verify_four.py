"""Independently enumerate all 1,680 extensions. Python 3, standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import permutations

cycles = [(1, 5, 3, 6), (2, 7, 4, 8)]
edges = {frozenset((u, v)) for c in cycles for u, v in zip(c, (*c[1:], c[0]))}
n = 8

def charpoly(order):
    """Leibniz expansion of det(xI+iB) by column subsets, low degree first.

    For a term of degree k, its complex factor i^(n-k) can be applied at
    the end, since every entry off the diagonal contributes exactly one i.
    """
    rank = {v: j for j, v in enumerate(order)}
    partial = {0: [1] + [0] * n}
    for row in range(1, n + 1):
        nxt = {}
        for mask, coeff in partial.items():
            for col in range(1, n + 1):
                bit = 1 << (col - 1)
                if mask & bit:
                    continue
                shift = int(col == row)
                if not shift and frozenset((row, col)) not in edges:
                    continue
                inversions = bin(mask >> col).count('1')
                sign = (-1) ** (inversions + (rank[row] > rank[col]))
                output = nxt.setdefault(mask | bit, [0] * (n + 1))
                for k in range(row):
                    output[k + shift] += sign * coeff[k]
        partial = nxt
    result = partial[(1 << n) - 1]
    assert not any(result[1::2])
    return tuple(c * (-1) ** ((n - k) // 2) for k, c in enumerate(result))

distribution = Counter(charpoly(p) for p in permutations(range(1, n + 1))
                       if [i for i in p if i <= 4] == [1, 2, 3, 4])
total = sum(distribution.values())
assert total == 1680
average = [Fraction(sum(c[k] * count for c, count in distribution.items()), total)
           for k in range(n + 1)]
# Square q + 8/5 by direct convolution and add 16/525.
square_root = [Fraction(8, 5), 0, -4, 0, 1]
target = [Fraction(16, 525)] + [0] * 8
for a, u in enumerate(square_root):
    for b, v in enumerate(square_root):
        target[a+b] += u * v
assert average == target
print('Counts by coefficient vector (constant term first):')
for coeff, count in sorted(distribution.items()):
    print(count, coeff)
print('Average (constant term first):', ', '.join(map(str, average)))
print('Verified exactly: (x^4 - 4 x^2 + 8/5)^2 + 16/525')
