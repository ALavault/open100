from itertools import product
from pathlib import Path
import sys


def trim(coefficients):
    end = len(coefficients)
    while end and coefficients[end - 1] == 0:
        end -= 1
    return coefficients[:end]


def distribution(widths, b, c):
    i, j, k = widths
    middle_offset = j - b
    bottom_offset = k - c
    # Each layer stores counts by prefix row counts, last row and descent count.
    layer = {(0, 0, 0, -1): [1]}
    for _ in range(i + j + k):
        next_layer = {}
        for (top, middle, bottom, last), coefficients in layer.items():
            moves = []
            if top < i:
                moves.append((top + 1, middle, bottom, 0))
            if middle < j and middle + 1 <= top + middle_offset:
                moves.append((top, middle + 1, bottom, 1))
            if bottom < k and bottom + 1 <= middle + bottom_offset:
                moves.append((top, middle, bottom + 1, 2))
            for state in moves:
                shift = int(state[3] < last)
                target = next_layer.setdefault(state, [])
                target.extend([0] * (len(coefficients) + shift - len(target)))
                for degree, count in enumerate(coefficients, shift):
                    target[degree] += count
        layer = next_layer

    result = [0] * (i + j + k + 1)
    for last in range(3):
        for degree, count in enumerate(layer.get((*widths, last), ())):
            result[degree] += count
    return trim(result)


def exhaustive_distribution(widths, b, c):
    _, j, k = widths
    size = sum(widths)
    coefficients = [0] * (size + 1)
    for word in product(range(3), repeat=size):
        if tuple(word.count(row) for row in range(3)) != widths:
            continue
        for end in range(1, size + 1):
            prefix = word[:end]
            if prefix.count(1) > prefix.count(0) + j - b:
                break
            if prefix.count(2) > prefix.count(1) + k - c:
                break
        else:
            drops = sum(left > right for left, right in zip(word, word[1:]))
            coefficients[drops] += 1
    return trim(coefficients)


def read_case(line):
    dimensions, coefficients = line.split(":")
    i, j, k, b, c = map(int, dimensions.split())
    expected = list(map(int, coefficients.split()))
    if min(i, j, k) <= 0 or not (0 <= b <= min(i, j) and 0 <= c <= min(j, k)):
        raise ValueError("invalid widths or overlaps")
    if not expected or any(count < 0 for count in expected):
        raise ValueError("expected a nonempty coefficient list of nonnegative integers")
    return (i, j, k), b, c, trim(expected)


def main():
    tested = 0
    for widths in product((1, 2), repeat=3):
        i, j, k = widths
        for b in range(min(i, j) + 1):
            for c in range(min(j, k) + 1):
                expected = exhaustive_distribution(widths, b, c)
                actual = distribution(widths, b, c)
                if actual != expected:
                    print(f"SELF-TEST FAIL {widths} {b} {c}: {actual} != {expected}")
                    return 1
                tested += 1
    if read_case("1 1 1 1 1 : 1 0 0")[3] != [1]:
        print("SELF-TEST FAIL trailing zeros")
        return 1
    print(f"SELF-TEST PASS {tested} exhaustive comparisons and trailing zeros")

    passed = failed = 0
    with Path(__file__).with_name("cases3.txt").open(encoding="utf-8") as cases:
        for number, line in enumerate(cases, 1):
            if not line.strip():
                continue
            try:
                widths, b, c, expected = read_case(line)
            except ValueError as error:
                print(f"FAIL line {number}: {error}")
                failed += 1
                continue
            actual = distribution(widths, b, c)
            case = " ".join(map(str, (*widths, b, c)))
            if actual == expected:
                print(f"PASS line {number}: {case}")
                passed += 1
            else:
                print(f"FAIL line {number}: {case}")
                print(f"  expected: {expected}")
                print(f"  actual:   {actual}")
                failed += 1
    print(f"SUMMARY {passed} passed, {failed} failed")
    return int(failed > 0 or passed == 0)


if __name__ == "__main__":
    sys.exit(main())
