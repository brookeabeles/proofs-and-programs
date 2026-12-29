"""Independent finite checks of the *generated* routines, using the cut bounds."""
from itertools import product, accumulate
from allocator import allocate, pack

def rejected(f, *args, **kw):
    try:
        f(*args, **kw)
    except ValueError:
        return
    raise AssertionError((f.__name__, args, kw))

def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    cases = calls = pairs = 0
    # For each possible vector of grants obeying all prefix cuts, record
    # each prefix's maximum separately. No implementation recurrence here.
    for k in range(5):
        for r in product(range(3), repeat=k):
            for slack in range(3):
                n = sum(r)+slack
                bounds = tuple(n-sum(r[i+1:]) for i in range(k))
                seen = {}
                for d in product(range(4), repeat=k):
                    cases += 1
                    for slots in [False,True]:
                        a = allocate(n,r,d,slots=slots)
                        calls += 1
                        lo = r if slots else tuple(map(min,r,d))
                        hi = tuple(map(max,r,d)) if slots else d
                        assert len(a)==k and sum(a)<=n
                        assert all(l<=v<=u for l,v,u in zip(lo,a,hi))
                        assert all(min(x,y)>=min(x,z) for x,y,z in zip(d,a,r))
                        # Independent brute-force optimization at every cut.
                        best = [0]*k
                        for v in product(*(range(l,u+1) for l,u in zip(lo,hi))):
                            prefix = tuple(accumulate(v))
                            if all(x<=b for x,b in zip(prefix,bounds)):
                                best = list(map(max,best,prefix))
                        assert list(accumulate(a))==best, (n,r,d,a,best)
                        # Compare requests with each other possible shorter length.
                        for j in range(k):
                            for z in range(d[j]):
                                e = d[:j]+(z,)+d[j+1:]
                                assert a[:j]==seen[slots,e][:j]
                                pairs += 1
                        seen[slots,d]=a
    print(f"PASS  {cases} inputs, {calls} compiled calls, {pairs} prefix comparisons")
    assert allocate(10,(3,2),(1,10))==(3,7)
    assert allocate(10,(3,2),(1,10),slots=False)==(1,9)
    assert allocate(10,(0,2),(10,0),slots=False)==(8,0)
    assert allocate(10,(0,2),(10,2),slots=False)==(8,2)
    assert allocate(10**60,[1,3],[10**100,1],slots=False)==(10**60-3,1)
    assert pack(4,[2,1],[[21,22],[41,42,43]],required=1)==((21,22),(41,42))
    assert allocate(10_000,[1]*10_000,[2]*10_000)==(1,)*10_000
    rejected(pack,4,[1,1],[[21,22],[41,42,43]],required=1)
    rejected(allocate,1,[2],[1])
    rejected(allocate,2,[1],[])
    rejected(allocate,2,[1],[-1])
    rejected(allocate,2,[1],[True])
    rejected(allocate,2.5,[1],[0])
    rejected(allocate,2,[1],[0],slots=1)
    print("PASS  boundary, mandatory-content, large-input and rejection checks")

if __name__=="__main__":
    main()

