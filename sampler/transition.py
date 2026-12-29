"""Verify onset of uniform extremality with rational inequalities only.
The asymptotic diagnostic printed last uses floating point."""
from math import exp, log1p, expm1, sqrt, e

def uniform(n,m):
    if n<m:
        return False
    for j in range(1,m+1):
        a=(j+1)**(j+1)
        b=j**j
        # ((a+(n-1)b)/(n b))^m <= ((j+1)/j)^(j(j+1))
        if (a+(n-1)*b)**m * b**(j+1) > (n*b)**m * a**j:
            return False
    return True

def proposal(m):
    def t(j):
        v=log1p(1/j)
        return ((j+1)*exp(j*v)-1)/expm1(j*(j+1)*v/m)
    return max(t(j) for j in range(1,m+1))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    for m,n in ((1,1),(2,3),(4,8),(8,17),(16,36),(64,157),(256,660)):
        assert uniform(n,m) and not uniform(n-1,m)
        print(f"PASS first uniform worst case: M={m}, n={n} (exact)")
    for m in (256,1024,4096,65536):
        t=proposal(m)
        approx=e*m-sqrt(2*e*m)+2/3+e**2/16
        print(f"floating diagnostic only: M={m} T={t:.8f}, expansion={approx:.8f}")
