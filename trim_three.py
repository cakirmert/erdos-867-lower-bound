"""Exhaustively check every integer anchor and hole charge at moderate endpoints."""
from collections import Counter
from fractions import Fraction


def audit(n):
    rows = ((32,24,(1,4,6,24)),(24,16,(1,3,4,12)))
    windows = ((-2,3),(-4,4),(-3,4),(-5,7))
    cutoffs = ((32,16),(8,4),(8,4),(2,1))
    hits = Counter()
    centers = Counter()
    admitted = 0
    for lo,hi,ks in rows:
        for y in range(n//lo+4, (n-1)//hi-2):
            assert lo*(y-3)>n and hi*(y+3)<n
            admitted += 1
            centers[y+(y%2)] += 1
            for k,(a,b),(lower,upper) in zip(ks,windows,cutoffs):
                for z in range(k*y+a,k*y+b+1):
                    assert lower*z>n and upper*z<=n
                    hits[z] += 1
    assert 32*admitted >= n-32*14
    assert all(v<=2 for v in centers.values())
    assert all(v <= (2 if 2*z>n else 6) for z,v in hits.items())
    return admitted,max(hits.values(),default=0)


if __name__=="__main__":
    for n in range(1,4097):
        audit(n)
    print("Every endpoint 1 through 4096 passed")
    for n in (8191,16001,32768,65535,177701):
        print(n,audit(n))
