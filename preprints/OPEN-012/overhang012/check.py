#!/usr/bin/env python3
"""Check the multiplier formula against exact row-word counts."""

from math import comb, prod


def falling(z, n):
    return prod(range(z - n + 1, z + 1))


def multiplier(p, q, a, r, k):
    return (
        (k + 1) * falling(q + a - k, a) * falling(p, a - 1)
        - k * falling(q + a - 1, a - 1) * falling(p - k, a)
    ) * falling(q + a + r - k, r)


def row_word_counts(p, q, a):
    # Each state records bottom count, top count, last letter, and descents.
    layer = {(0, 0, False, 0): 1}
    for _ in range(p + q):
        following = {}
        for (bottom, top, last_bottom, descents), count in layer.items():
            if bottom < p and bottom + 1 <= top + a:
                state = (bottom + 1, top, True, descents)
                following[state] = following.get(state, 0) + count
            if top < q:
                state = (bottom, top + 1, False, descents + last_bottom)
                following[state] = following.get(state, 0) + count
        layer = following
    counts = [0] * (p + 1)
    for (_, _, _, descents), count in layer.items():
        counts[descents] += count
    return counts


def check(p, a, d, r):
    q = p + d
    values = [multiplier(p, q, a, r, k) for k in range(p + 1)]
    denominator = (p + 1) * falling(p, a - 1) * falling(q + a + r, a + r)
    differences = values[:]
    h = []
    for i in range(p + 1):
        h.append(comb(p, i) * differences[0])
        differences = [right - left for left, right in zip(differences, differences[1:])]

    for k, count in enumerate(row_word_counts(p, q, a)):
        numerator = comb(p + 1, k + 1) * comb(q + a + r, k) * values[k]
        if numerator != denominator * count:
            raise AssertionError((p, a, d, r, k, 'row-word count', numerator, denominator * count))

        # After substitution each term is h[i] * t**i * (1 + t)**(p-i).
        expanded = sum(h[i] * comb(p - i, k - i) for i in range(k + 1))
        expected = comb(p, k) * values[k]
        if expanded != expected:
            raise AssertionError((p, a, d, r, k, 'Newton transform', expanded, expected))


def main():
    cases = [(3, d, r) for d, r in enumerate([0, 0, 0, 3, 7, 12, 22, 35, 55])]
    cases.extend([(4, 0, 3), (4, 1, 11), (4, 2, 40), (5, 0, 70)])
    parameter_sets = 0
    coefficients = 0
    for a, d, r in cases:
        for p in sorted(set(range(a + 1, 16)) | {a + 1 + r}):
            check(p, a, d, r)
            parameter_sets += 1
            coefficients += p + 1
    print(f'Checked {parameter_sets} parameter sets and {coefficients} coefficients per identity.')


if __name__ == '__main__':
    main()
