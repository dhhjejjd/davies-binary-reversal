"""Summation-by-parts certificates for the isolated-vertex comparison."""
from collections import Counter
from math import comb


def expansion(k):
    coeff = Counter()
    for i in range(1, k):
        j = k - i
        for h in range(1, i + 1):
            coeff[h*j] += ((-1)**(i-h) * comb(k, i) * comb(i, h)
                           * j**2 * (k*h - j**2))
    return coeff


def bipartite(k, a, b):
    words = [1] + [0]*k
    for _ in range(a):
        words = [0] + [i*words[i] + (k-i+1)*words[i-1]
                       for i in range(1, k+1)]
    return sum(w * (k-i)**b for i, w in enumerate(words))


def verify():
    checks = 0
    for k in range(5, 40):
        c = expansion(k)
        for x in (1, 2, 7, 63, 64):
            direct = k*bipartite(k, x+1, x+2) - bipartite(k, x, x+4)
            if sum(v*b**x for b, v in c.items()) != direct:
                raise ArithmeticError(("expansion", k, x))
        tail = 0
        for b in range(k*k//4, 0, -1):
            tail += c[b] * b**63
            if tail < 0:
                raise ArithmeticError(("negative tail", k, b))
            checks += 1
    print(f"35 palettes; {checks} nonnegative suffix sums at exponent 63")


if __name__ == "__main__":
    verify()
