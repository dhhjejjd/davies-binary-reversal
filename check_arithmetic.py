"""Independent integer checks for the finite certificates in arithmetic.zh.md."""

from functools import lru_cache
from math import gcd


@lru_cache(None)
def partitions(n, i):
    """Partitions of n labeled vertices into i nonempty unlabeled classes."""
    if n == 0:
        return int(i == 0)
    if not 0 < i <= n:
        return 0
    return i * partitions(n - 1, i) + partitions(n - 1, i - 1)


@lru_cache(None)
def class_counts(a, b):
    # No color class can meet both sides. First forget all color labels.
    counts = [0] * (a + b + 1)
    for i in range(1, a + 1):
        for j in range(1, b + 1):
            counts[i + j] += partitions(a, i) * partitions(b, j)
    return counts


def bip(k, a, b):
    falling = 1
    total = 0
    for m, count in enumerate(class_counts(a, b)[: k + 1]):
        total += falling * count
        falling *= k - m
    return total


def reserve(n):
    return 3 ** ((n + 1) // 2)


def base_polynomial(n, left, k):
    v = k - 1
    q = v * (v - 1) + 1
    anchor = k * v * q ** (left - 1) * v ** (n - 2 * left)
    return (v**3 - v) ** n - (anchor + reserve(n)) ** 3


def polynomial_bases():
    for n, left in ((31, 15), (32, 15), (33, 16), (34, 15)):
        # At most degree 3n. Forward differences are its exact coefficients
        # in the basis binom(k-3, j), nonnegative at every integer k >= 3.
        row = [base_polynomial(n, left, k) for k in range(3, 3 + 3 * n + 1)]
        for j in range(len(row)):
            if row[0] < 0:
                raise AssertionError(("coefficient", n, j))
            row = [b - a for a, b in zip(row, row[1:])]


def small_machines():
    pairs = 0
    for n in range(7, 31):
        left = max(a for a in range(2, (n + 1) // 2) if gcd(a, n) == 1)
        right = n - left
        for k in range(3, n):
            pairs += 1
            v = k - 1
            deficit = bip(k, left, right) - (right if k == 3 else left * right)
            if min(v**n, v**2 * k ** (n - 2) - 1) < deficit:
                raise AssertionError(("same letter type", n, k))
            for a in range(2, n + 1):
                for t in range(2, a + 1):
                    if a % t == 0:
                        ring = v**t + (-1) ** t * v
                        p = k ** (n - a) * ring ** (a // t)
                        if p - a * reserve(n - a) < deficit:
                            raise AssertionError(("same cycle", n, k, a, t))
    return pairs


def small_isolated():
    pairs = 0
    for s in range(2, 32):
        for k in range(4, 4 * s + 2):
            pairs += 1
            if bip(k, 2 * s - 1, 2 * s + 3) > k * bip(k, 2 * s, 2 * s + 1):
                raise AssertionError(("isolated vertex", s, k))
    return pairs


if __name__ == "__main__":
    polynomial_bases()
    print("polynomial bases: 4")
    print("small state and color pairs:", small_machines())
    print("small isolated-vertex pairs:", small_isolated())
