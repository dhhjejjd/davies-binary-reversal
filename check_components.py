"""Generate labeled edge orbits directly and enumerate their proper colorings."""
from itertools import combinations, permutations, product
from functools import lru_cache
from math import gcd


def cycle(p, u):
    seq = [u]
    while p[seq[-1]] != u:
        seq.append(p[seq[-1]])
    return seq


@lru_cache(None)
def direct(n, edges, k):
    return sum(all(c[a] != c[b] for a,b in edges)
               for c in product(range(k), repeat=n))


def verify():
    checks = 0
    for n in range(2,7):
        for p in permutations(range(n)):
            for u,v in combinations(range(n),2):
                a,b = u,v
                edges = set()
                while (edge := tuple(sorted((a,b)))) not in edges:
                    edges.add(edge)
                    a,b = p[a],p[b]
                left = cycle(p,u)
                if v in left:
                    length, step = len(left), left.index(v)
                    expected = {tuple(sorted((w,left[(i+step)%length])))
                                for i,w in enumerate(left)}
                else:
                    right = cycle(p,v)
                    g = gcd(len(left),len(right))
                    expected = {tuple(sorted((a,b))) for i,a in enumerate(left)
                                for j,b in enumerate(right) if (i-j)%g == 0}
                if edges != expected:
                    raise AssertionError((p,u,v,"edges"))
                for k in (3,4):
                    if v in left:
                        t = length//gcd(length,step)
                        ring = (k-1)**t + (-1)**t*(k-1)
                        count = k**(n-length)*ring**(length//t)
                    else:
                        x,y = len(left)//g,len(right)//g
                        block = sum((k-len(set(c)))**y
                                    for c in product(range(k),repeat=x))
                        count = k**(n-len(left)-len(right))*block**g
                    if direct(n,tuple(sorted(edges)),k) != count:
                        raise AssertionError((p,u,v,k))
                    checks += 1
    return checks, direct.cache_info().currsize


if __name__ == "__main__":
    print("checks, distinct cases:", verify())
