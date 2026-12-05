"""Integer checks for Sections 3 and 7 of proof.zh.md (Python 3.9+)."""
from functools import lru_cache
from math import gcd, lcm


def verify(limit=127):
    order = [1]
    for h in range(1, limit + 1):
        order.append(max(j * order[h-j] for j in range(1, h+1)))
    cases = checks = 0
    for k in range(3, limit):
        v = k - 1
        power = [[i**j for j in range(limit+1)] for i in range(k+1)]
        # ways[a][i] counts left-side words using exactly i of k colors.
        ways = [[1] + [0]*k]
        for a in range(1, limit//2+1):
            prev = ways[-1]
            ways.append([0] + [i*prev[i] + (k-i+1)*prev[i-1]
                               for i in range(1, k+1)])

        @lru_cache(None)
        def bip(a, b):
            return sum(ways[a][i]*power[k-i][b]
                       for i in range(1, min(a, k-1)+1))

        for n in range(max(7, k+1), limit+1):
            cases += 1
            left = max(a for a in range(2, (n-1)//2+1) if gcd(a,n) == 1)
            right = n-left
            bound = bip(left,right) - (right if k == 3 else left*right)
            if power[k][n] - bound <= power[k][n-1]:
                raise AssertionError((n,k,"witness size"))

            def check(deficit, *case):
                nonlocal checks
                checks += 1
                if deficit < bound:
                    raise AssertionError((n,k,case,deficit,bound))

            check(power[v][n], "two permutations")
            check(v*v*power[k][n-2]-1, "two singular maps")
            for a in range(2,n+1):
                for t in range(2,a+1):
                    if a % t == 0:
                        cycle = power[v][t] + (-v if t%2 else v)
                        check(power[k][n-a]*cycle**(a//t)-a*order[n-a], a,t)
            for a in range(1,n//2+1):
                for b in range(a,n-a+1):
                    h, g = n-a-b, gcd(a,b)
                    pure = lcm(a,b)*order[h]
                    if k == 3 and g == 1 and h <= 1:
                        pure = b
                    check(power[k][h]*bip(a//g,b//g)**g-pure, a,b,h)
        bip.cache_clear()
    return cases, checks


if __name__ == "__main__":
    print("parameter pairs, inequalities:", verify())
