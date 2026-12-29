"""Two reproducible examples. Python 3.12, no pip packages required."""
from fractions import Fraction
from math import isclose, log
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path[:0] = [str(root / p) for p in
                ("context", "context/Context-py", "sampler", "sampler/Sampler-py")]
from allocator import allocate
from radius import exact
from stateless import plan, draw


def main():
    print("One fair bit, two outcomes")
    # Compute D(q || p) for all three realizable laws at the extremal target.
    target = (Fraction(4, 5), Fraction(1, 5))
    costs = []
    for i in range(3):
        q = (Fraction(i, 2), Fraction(2 - i, 2))
        cost = sum(float(x) * log(x / y) for x, y in zip(q, target) if x)
        print(f"  P(first) = {str(q[0]):>3}   error = {cost:.9f} nats")
        costs.append(cost)
    assert isclose(costs[1], costs[2]) and costs[1] < costs[0]
    assert exact(2, 2) == (Fraction(25, 16), 1)
    assert isclose(min(costs), log(5 / 4))
    # Separate rational-logit example. The exact 80/20 split needs log(4).
    counts, _ = plan((2, 1, 0, -1), bits=4)
    outcomes = [draw(counts, u) for u in range(16)]
    assert tuple(outcomes.count(i) for i in range(4)) == counts == (10, 4, 1, 1)
    print("Four logits (2, 1, 0, -1) with 16 seeds:", counts)
    print("Ten tokens, two reservations (3, 2)")
    for d, expected in [((10, 0), (8, 0)), ((10, 2), (8, 2)), ((1, 10), (1, 9))]:
        kept = allocate(10, (3, 2), d, slots=False)
        assert kept == expected
        print(f"  requests {d} -> retained {kept}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
