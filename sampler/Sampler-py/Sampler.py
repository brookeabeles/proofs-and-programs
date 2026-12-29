import sys
from typing import Callable, Any, TypeVar, NamedTuple
from math import floor
from itertools import count

import module_ as module_
import _dafny as _dafny
import System_ as System_

# Module: Sampler

class default__:
    def  __init__(self):
        pass

    @staticmethod
    def Pow2(r, acc):
        while True:
            with _dafny.label():
                if (r) == (0):
                    return acc
                elif True:
                    in0_ = (r) - (1)
                    in1_ = (acc) * (2)
                    r = in0_
                    acc = in1_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def Taylor(a, b, q, i, left, N, D, L):
        while True:
            with _dafny.label():
                if (left) == (0):
                    return Box_I(_dafny.euclidian_division((q) * (D), (N) + (L)), _dafny.euclidian_division((((q) * (D)) + (N)) - (1), N))
                elif True:
                    d_0_u_ = ((i) + (1)) * (b)
                    in0_ = a
                    in1_ = b
                    in2_ = q
                    in3_ = (i) + (1)
                    in4_ = (left) - (1)
                    in5_ = ((N) * (d_0_u_)) + ((L) * (a))
                    in6_ = (D) * (d_0_u_)
                    in7_ = (L) * (a)
                    a = in0_
                    b = in1_
                    q = in2_
                    i = in3_
                    left = in4_
                    N = in5_
                    D = in6_
                    L = in7_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def Weight(a, b, q, r):
        if (a) == (0):
            return Box_I(q, q)
        elif (a) >= ((r) * (b)):
            return Box_I(0, 1)
        elif True:
            return default__.Taylor(a, b, q, 0, (6) * (r), 1, 1, 1)

    @staticmethod
    def Series(a, b, q, left, j, u, v, acc):
        while True:
            with _dafny.label():
                if ((left) == (0)) or ((u) == (0)):
                    return acc
                elif True:
                    in0_ = a
                    in1_ = b
                    in2_ = q
                    in3_ = (left) - (1)
                    in4_ = (j) + (2)
                    in5_ = ((u) * (a)) * (a)
                    in6_ = ((v) * (b)) * (b)
                    in7_ = (acc) + (_dafny.euclidian_division(((2) * (q)) * (u), (v) * (j)))
                    a = in0_
                    b = in1_
                    q = in2_
                    left = in3_
                    j = in4_
                    u = in5_
                    v = in6_
                    acc = in7_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def LogLoop(x, r, q, h, y):
        while True:
            with _dafny.label():
                if ((2) * (y)) <= (x):
                    in0_ = x
                    in1_ = r
                    in2_ = q
                    in3_ = (h) + (1)
                    in4_ = (2) * (y)
                    x = in0_
                    r = in1_
                    q = in2_
                    h = in3_
                    y = in4_
                    raise _dafny.TailCall()
                elif True:
                    d_0_lo_ = ((h) * (default__.Series(1, 3, q, r, 1, 1, 3, 0))) + (default__.Series((x) - (y), (x) + (y), q, r, 1, (x) - (y), (x) + (y), 0))
                    return Box_I(d_0_lo_, (d_0_lo_) + (((h) + (1)) * ((r) + (1))))
                break

    @staticmethod
    def Key(x, b, c, r, q):
        if (c) == (0):
            return Box_I((0) - ((q) * (x)), (0) - ((q) * (x)))
        elif True:
            d_0_hi_ = default__.LogLoop((c) + (1), r, q, 0, 1)
            d_1_lo_ = default__.LogLoop(c, r, q, 0, 1)
            return Box_I(((b) * ((((c) + (1)) * ((d_0_hi_).lo)) - ((c) * ((d_1_lo_).hi)))) - ((q) * (x)), ((b) * ((((c) + (1)) * ((d_0_hi_).hi)) - ((c) * ((d_1_lo_).lo)))) - ((q) * (x)))

    @staticmethod
    def MaxScore(x, i, m):
        while True:
            with _dafny.label():
                if (i) >= (len(x)):
                    return m
                elif True:
                    in0_ = x
                    in1_ = (i) + (1)
                    in2_ = ((x)[i] if ((x)[i]) > (m) else m)
                    x = in0_
                    i = in1_
                    m = in2_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def Rank(x, i, j, acc):
        while True:
            with _dafny.label():
                if (j) >= (len(x)):
                    return acc
                elif True:
                    in0_ = x
                    in1_ = i
                    in2_ = (j) + (1)
                    in3_ = (acc) + ((1 if (((x)[j]) > ((x)[i])) or ((((x)[j]) == ((x)[i])) and ((j) < (i))) else 0))
                    x = in0_
                    i = in1_
                    j = in2_
                    acc = in3_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def Mass(w, ranks, k, i, l, u):
        while True:
            with _dafny.label():
                if (i) >= (len(w)):
                    return Box_I(l, u)
                elif ((ranks)[i]) < (k):
                    in0_ = w
                    in1_ = ranks
                    in2_ = k
                    in3_ = (i) + (1)
                    in4_ = (l) + (((w)[i]).lo)
                    in5_ = (u) + (((w)[i]).hi)
                    w = in0_
                    ranks = in1_
                    k = in2_
                    i = in3_
                    l = in4_
                    u = in5_
                    raise _dafny.TailCall()
                elif True:
                    in6_ = w
                    in7_ = ranks
                    in8_ = k
                    in9_ = (i) + (1)
                    in10_ = l
                    in11_ = u
                    w = in6_
                    ranks = in7_
                    k = in8_
                    i = in9_
                    l = in10_
                    u = in11_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def Mark(w, ranks, k, a, b, total, i):
        if ((ranks)[i]) >= (k):
            return 0
        elif (a) == (b):
            return 1
        elif True:
            d_0_prev_ = default__.Mass(w, ranks, (ranks)[i], 0, 0, 0)
            if ((b) * ((d_0_prev_).hi)) < ((a) * ((total).lo)):
                return 1
            elif ((b) * ((d_0_prev_).lo)) >= ((a) * ((total).hi)):
                return 0
            elif True:
                return 2

    @staticmethod
    def Stats(mask, w, i, n, u):
        while True:
            with _dafny.label():
                if (i) >= (len(w)):
                    return (n, u)
                elif ((mask)[i]) == (1):
                    in0_ = mask
                    in1_ = w
                    in2_ = (i) + (1)
                    in3_ = (n) + (1)
                    in4_ = (u) + (((w)[i]).hi)
                    mask = in0_
                    w = in1_
                    i = in2_
                    n = in3_
                    u = in4_
                    raise _dafny.TailCall()
                elif True:
                    in5_ = mask
                    in6_ = w
                    in7_ = (i) + (1)
                    in8_ = n
                    in9_ = u
                    mask = in5_
                    w = in6_
                    i = in7_
                    n = in8_
                    u = in9_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def Better(x, b, c, r, q, i, j):
        if ((x)[i]) == ((x)[j]):
            if (((c)[i]) < ((c)[j])) or ((((c)[i]) == ((c)[j])) and ((i) < (j))):
                return i
            elif True:
                return j
        elif ((c)[i]) == ((c)[j]):
            if ((x)[i]) > ((x)[j]):
                return i
            elif True:
                return j
        elif True:
            d_0_a_ = default__.Key((x)[i], b, (c)[i], r, q)
            d_1_z_ = default__.Key((x)[j], b, (c)[j], r, q)
            if ((d_0_a_).hi) < ((d_1_z_).lo):
                return i
            elif ((d_1_z_).hi) < ((d_0_a_).lo):
                return j
            elif True:
                return (len(x)) + (1)

    @staticmethod
    def Winner(x, b, c, mask, r, q, i, j):
        while True:
            with _dafny.label():
                if ((i) >= (len(x))) or ((j) > (len(x))):
                    return j
                elif True:
                    in0_ = x
                    in1_ = b
                    in2_ = c
                    in3_ = mask
                    in4_ = r
                    in5_ = q
                    in6_ = (i) + (1)
                    in7_ = (j if ((mask)[i]) != (1) else (i if (j) == (len(x)) else default__.Better(x, b, c, r, q, i, j)))
                    x = in0_
                    b = in1_
                    c = in2_
                    mask = in3_
                    r = in4_
                    q = in5_
                    i = in6_
                    j = in7_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def Total(c, i, acc):
        while True:
            with _dafny.label():
                if (i) >= (len(c)):
                    return acc
                elif True:
                    in0_ = c
                    in1_ = (i) + (1)
                    in2_ = (acc) + ((c)[i])
                    c = in0_
                    i = in1_
                    acc = in2_
                    raise _dafny.TailCall()
                break

    @staticmethod
    def Fill(x, b, c, mask, r, q, left):
        while True:
            with _dafny.label():
                if (left) == (0):
                    return c
                elif True:
                    d_0_j_ = default__.Winner(x, b, c, mask, r, q, 0, len(x))
                    if (d_0_j_) >= (len(x)):
                        return _dafny.SeqWithoutIsStrInference([])
                    elif True:
                        in0_ = x
                        in1_ = b
                        in2_ = (c).set(d_0_j_, ((c)[d_0_j_]) + (1))
                        in3_ = mask
                        in4_ = r
                        in5_ = q
                        in6_ = (left) - (1)
                        x = in0_
                        b = in1_
                        c = in2_
                        mask = in3_
                        r = in4_
                        q = in5_
                        left = in6_
                        raise _dafny.TailCall()
                break

    @staticmethod
    def FloorGrant(M, n, mark, l, u):
        if ((((M) > (n)) and ((mark) == (1))) and ((l) > (0))) and ((u) > (0)):
            return _dafny.euclidian_division(((M) - (n)) * (l), u)
        elif True:
            return 0

    @staticmethod
    def Plan(x, scale, k, a, b, M, r):
        d_0_q_ = default__.Pow2(r, 1)
        d_1_top_ = default__.MaxScore(x, 0, (x)[0])
        d_2_ranks_ = _dafny.SeqWithoutIsStrInference([default__.Rank(x, d_3_i_, 0, 0) for d_3_i_ in range(len(x))])
        d_4_w_ = _dafny.SeqWithoutIsStrInference([default__.Weight(((d_1_top_) - ((x)[d_5_i_]) if ((x)[d_5_i_]) <= (d_1_top_) else 0), scale, d_0_q_, r) for d_5_i_ in range(len(x))])
        d_6_z_ = default__.Mass(d_4_w_, d_2_ranks_, k, 0, 0, 0)
        d_7_mask_ = _dafny.SeqWithoutIsStrInference([default__.Mark(d_4_w_, d_2_ranks_, k, a, b, d_6_z_, d_8_i_) for d_8_i_ in range(len(x))])
        d_9_stats_ = default__.Stats(d_7_mask_, d_4_w_, 0, 0, 0)
        d_10_n_ = (d_9_stats_)[0]
        d_11_u_ = (d_9_stats_)[1]
        if (((2) in (d_7_mask_)) or ((d_11_u_) <= (0))) or ((d_10_n_) == (0)):
            return _dafny.SeqWithoutIsStrInference([])
        elif True:
            d_12_c_ = _dafny.SeqWithoutIsStrInference([default__.FloorGrant(M, d_10_n_, (d_7_mask_)[d_13_i_], ((d_4_w_)[d_13_i_]).lo, d_11_u_) for d_13_i_ in range(len(x))])
            d_14_s_ = default__.Total(d_12_c_, 0, 0)
            if (d_14_s_) > (M):
                return _dafny.SeqWithoutIsStrInference([])
            elif True:
                d_15_out_ = default__.Fill(x, scale, d_12_c_, d_7_mask_, r, d_0_q_, (M) - (d_14_s_))
                if ((len(d_15_out_)) == (len(x))) and ((default__.Total(d_15_out_, 0, 0)) == (M)):
                    return d_15_out_
                elif True:
                    return _dafny.SeqWithoutIsStrInference([])

    @staticmethod
    def Draw(c, i, u):
        while True:
            with _dafny.label():
                if ((i) >= (len(c))) or ((u) < ((c)[i])):
                    return i
                elif True:
                    in0_ = c
                    in1_ = (i) + (1)
                    in2_ = (u) - ((c)[i])
                    c = in0_
                    i = in1_
                    u = in2_
                    raise _dafny.TailCall()
                break


class Pos:
    def  __init__(self):
        pass

    @staticmethod
    def default():
        return 1
    def _Is(source__):
        d_0_x_: int = source__
        if System_.nat._Is(d_0_x_):
            return (d_0_x_) > (0)
        return False

class Box:
    @classmethod
    def default(cls, ):
        return lambda: Box_I(int(0), int(0))
    def __ne__(self, __o: object) -> bool:
        return not self.__eq__(__o)
    @property
    def is_I(self) -> bool:
        return isinstance(self, Box_I)

class Box_I(Box, NamedTuple('I', [('lo', Any), ('hi', Any)])):
    def __dafnystr__(self) -> str:
        return f'Sampler.Box.I({_dafny.string_of(self.lo)}, {_dafny.string_of(self.hi)})'
    def __eq__(self, __o: object) -> bool:
        return isinstance(__o, Box_I) and self.lo == __o.lo and self.hi == __o.hi
    def __hash__(self) -> int:
        return super().__hash__()

