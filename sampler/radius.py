"""Sharp output-to-target KL radius. Units are nats. Exact and decimal versions."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from functools import lru_cache
from math import prod

@lru_cache(maxsize=None)
def A(j):
    return F((j+1)**(j+1), j**j) if j else F(1)

@lru_cache(maxsize=None)
def C(j):
    # exp(-B_j)
    return F(j,j+1)**(j*(j+1)) if j else F(1)

def exact(n,m):
    """Return (exp(m R), maximizer index) using exact rational arithmetic.
    Suitable for small m. The integers can grow very large."""
    if min(n,m)<1:
        raise ValueError
    return max((((A(j)+n-1)/m)**m*C(j),j) for j in range(max(0,m-n),m+1))

def radius(n,m,places=45):
    """High-precision evaluation, not an interval proof."""
    if min(n,m)<1:
        raise ValueError
    with localcontext() as ctx:
        ctx.prec=places+3*len(str(m))+10
        if n==1:
            return D(0),m
        def one(j):
            t=D(j)
            v=(1+1/t).ln() if j else D(0)
            a=(t+1)*(t*v).exp()
            return ((a+n-1)/m).ln()-t*(t+1)*v/m
        return max((one(j),j) for j in range(max(0,m-n),m+1))

if __name__=="__main__":
    print("n   bits   radius (nats)    M-j")
    for n,b in [(2,1),(3,2),(4,2),(8,8),(50,8),(50,16),(50,32),(50,64),(1000,8),(1000,16)]:
        r,j=radius(n,2**b)
        print(n,b,f"{r:.12g}",2**b-j)

