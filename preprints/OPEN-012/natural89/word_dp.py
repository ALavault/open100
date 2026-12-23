import json
from collections import defaultdict


def count_words(max_u, max_d, slack):
    # Each layer counts prefixes by U count, D count, last letter, and DU turns.
    prefixes = {(0, 0, False, 0): 1}
    for _ in range(max_u + max_d):
        next_prefixes = defaultdict(int)
        for (u, d, last_d, turns), count in prefixes.items():
            if u < max_u:
                next_prefixes[u + 1, d, False, turns + int(last_d)] += count
            if d < max_d and d + 1 <= u + slack:
                next_prefixes[u, d + 1, True, turns] += count
        prefixes = next_prefixes

    coefficients = [0] * (min(max_u, max_d) + 1)
    for (_, _, _, turns), count in prefixes.items():
        coefficients[turns] += count
    return coefficients


def evaluate(coefficients, x):
    value = sum(c * x**k for k, c in enumerate(coefficients))
    first = sum(k * c * x**(k - 1) for k, c in enumerate(coefficients) if k >= 1)
    second = sum(
        k * (k - 1) * c * x**(k - 2)
        for k, c in enumerate(coefficients)
        if k >= 2
    )
    return [value, first, second, first**2 - value * second]


if __name__ == "__main__":
    coefficients = count_words(45, 44, 6)
    print(json.dumps(coefficients))
    print(json.dumps(evaluate(coefficients, -36)))
