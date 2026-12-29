"""Deterministic reference. Put Sampler-py on PYTHONPATH. Python >=3.10."""
from fractions import Fraction
from math import lcm, isfinite
from Sampler import default__ as _core
from _dafny import Seq as _Seq


def _rational(x):
    if type(x) is float and isfinite(x):
        return Fraction.from_float(x)
    if type(x) is int or type(x) is Fraction:
        return Fraction(x)
    raise ValueError("expected a finite float, int or Fraction")


def plan(logits, *, bits, temperature=1, top_k=None, top_p=1):
    """Return ticket counts in original token order, then the successful precision."""
    if type(logits) is not tuple or not logits:
        raise ValueError("use a nonempty immutable tuple of finite logits")
    if type(bits) is not int or bits < 0:
        raise ValueError("bits must be a nonnegative integer")
    k = len(logits) if top_k is None else top_k
    t, p = _rational(temperature), _rational(top_p)
    if type(k) is not int or not 1 <= k <= len(logits) or t <= 0 or not 0 < p <= 1:
        raise ValueError("require 1 <= k <= vocabulary, temperature > 0 and 0 < top_p <= 1")
    z = tuple(_rational(x) / t for x in logits)
    scale = lcm(*(v.denominator for v in z))
    x = _Seq([v.numerator * (scale // v.denominator) for v in z])
    precision = 2 * bits + 16
    while True:
        c = _core.Plan(x, scale, k, p.numerator, p.denominator, 1 << bits, precision)
        if len(c):
            return tuple(c), precision
        precision *= 2


def draw(tickets, seed):
    """For repeated draws from an already computed plan. No random state."""
    if type(tickets) is not tuple or any(type(c) is not int or c < 0 for c in tickets):
        raise ValueError("expected an immutable tuple of nonnegative integer counts")
    if type(seed) is not int or not 0 <= seed < sum(tickets):
        raise ValueError("seed outside ticket range")
    return _core.Draw(_Seq(tickets), 0, seed)


def sample(logits, seed, *, bits, temperature=1, top_k=None, top_p=1):
    """The distributional guarantee is over an independent uniform b-bit seed."""
    counts, _ = plan(logits, bits=bits, temperature=temperature, top_k=top_k, top_p=top_p)
    return draw(counts, seed)

