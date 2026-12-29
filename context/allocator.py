"""Call the Python output of Dafny 4.11.0. This adapter is tested separately.
Put this directory AND Context-py on PYTHONPATH as described in README.md.
"""
from Context import default__ as _verified
from _dafny import Seq as _Seq


def _nat(x):
    if type(x) is not int or x < 0:
        raise ValueError("expected nonnegative integer token counts")
    return x


def allocate(budget, reservations, requests, *, slots=True):
    """Return caps from highest to lowest priority. False returns retained lengths."""
    n = _nat(budget)
    r = tuple(map(_nat, reservations))
    d = tuple(map(_nat, requests))
    if type(slots) is not bool or len(r) != len(d) or sum(r) > n:
        raise ValueError("invalid mode, mismatched lengths or infeasible reservations")
    return tuple(_verified.Allocate(n, _Seq(r), _Seq(d), slots))


def pack(budget, reservations, token_sections, *, required=0):
    """Keep prefix slices of pre-framed token payloads, with required sections intact.

    Budget excludes all fixed wrapper tokens. No re-tokenization is performed.
    Returns separate tuples so the caller can preserve roles and other framing.
    Refuse a configuration that reserves too little for any mandatory section.
    """
    r = tuple(map(_nat, reservations))
    data = tuple(tuple(block) for block in token_sections)
    d = tuple(map(len, data))
    if _nat(required) > len(data) or len(data) != len(r):
        raise ValueError("inconsistent section count")
    if any(r[i] < d[i] for i in range(required)):
        raise ValueError("a mandatory section is not fully reserved")
    sizes = allocate(budget, r, d, slots=False)
    return tuple(block[:size] for block, size in zip(data, sizes))

