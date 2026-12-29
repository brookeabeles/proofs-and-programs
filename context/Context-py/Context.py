import sys
from typing import Callable, Any, TypeVar, NamedTuple
from math import floor
from itertools import count

import module_ as module_
import _dafny as _dafny
import System_ as System_

# Module: Context

class default__:
    def  __init__(self):
        pass

    @staticmethod
    def Min(x, y):
        if (x) < (y):
            return x
        elif True:
            return y

    @staticmethod
    def Target(hold, d, r):
        if (hold) and ((d) < (r)):
            return r
        elif True:
            return d

    @staticmethod
    def Allocate(n, r, d, hold):
        a: _dafny.Seq = _dafny.Seq({})
        d_0_i_: int
        d_0_i_ = 0
        d_1_total_: int
        d_1_total_ = 0
        while (d_0_i_) < (len(r)):
            d_1_total_ = (d_1_total_) + ((r)[d_0_i_])
            d_0_i_ = (d_0_i_) + (1)
        d_2_free_: int
        d_2_free_ = (n) - (d_1_total_)
        a = _dafny.SeqWithoutIsStrInference([])
        d_0_i_ = 0
        while (d_0_i_) < (len(r)):
            d_3_grant_: int
            d_3_grant_ = default__.Min((d_2_free_) + ((r)[d_0_i_]), default__.Target(hold, (d)[d_0_i_], (r)[d_0_i_]))
            d_4_next_: _dafny.Seq
            d_4_next_ = (a) + (_dafny.SeqWithoutIsStrInference([d_3_grant_]))
            d_2_free_ = ((d_2_free_) + ((r)[d_0_i_])) - (d_3_grant_)
            a = d_4_next_
            d_0_i_ = (d_0_i_) + (1)
        return a

