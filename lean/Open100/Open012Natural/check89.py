"""Count valid row words and check the Laguerre inequality at x = -36."""

from collections import Counter


def row_word_polynomial(bottom_total, top_total, offset):
    # State: row counts, whether the last letter is bottom, and descent count.
    states = Counter({(0, 0, False, 0): 1})
    for _ in range(bottom_total + top_total):
        next_states = Counter()
        for (bottom, top, last_bottom, descents), count in states.items():
            if bottom < bottom_total and bottom + 1 <= top + offset:
                next_states[bottom + 1, top, True, descents] += count
            if top < top_total:
                next_states[bottom, top + 1, False, descents + last_bottom] += count
        states = next_states

    coefficients = Counter()
    for (_, _, _, descents), count in states.items():
        coefficients[descents] += count
    return [coefficients[degree] for degree in range(max(coefficients) + 1)]


def horner_with_derivatives(coefficients, x):
    value = first = second = 0
    for coefficient in reversed(coefficients):
        second = x * second + 2 * first
        first = x * first + value
        value = x * value + coefficient
    return value, first, second


def main():
    coefficients = row_word_polynomial(bottom_total=44, top_total=45, offset=6)
    degree = len(coefficients) - 1
    assert degree == 44
    assert coefficients[0] == 1
    assert coefficients[1] == 1239

    value, first, second = horner_with_derivatives(coefficients, -36)
    turan = first**2 - value * second
    assert turan < 0

    # Independent bracketing on a coarser grid than the original 10^12 certificate.
    import ast
    from pathlib import Path
    source = Path(__file__).resolve().parents[3] / "problems/OPEN-012/natural89/points.txt"
    with source.open() as stream:
        points = ast.literal_eval(next(line[8:] for line in stream if line.startswith("44 45 6 ")))
    grid = [-10000000, *((x + 500000000) // 1000000000 for x in points), 0]
    assert len(grid) == 43
    assert all(a < b for a, b in zip(grid, grid[1:]))
    for index, z in enumerate(grid):
        scaled = sum(c * z**k * 1000**(degree-k) for k, c in enumerate(coefficients))
        assert (-1)**index * scaled > 0
    print("42 disjoint negative-root brackets verified")
    print(f"degree = {degree}")
    print(f"constant = {coefficients[0]}")
    print(f"linear = {coefficients[1]}")
    print(f"P(-36) = {value}")
    print(f"P'(-36) = {first}")
    print(f"P''(-36) = {second}")
    print(f"P'(-36)^2 - P(-36) * P''(-36) = {turan}")


if __name__ == "__main__":
    main()
