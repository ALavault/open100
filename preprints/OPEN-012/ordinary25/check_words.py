#!/usr/bin/python3
"""Audit ordinary descent polynomials by counting skew tableau row words."""

import argparse
from pathlib import Path


def descent_counts(outer, inner, size):
    height = len(outer)
    prefixes = {(inner, height): [1]}
    for placed in range(size):
        extensions = {}
        for (ends, last), counts in prefixes.items():
            for row, end in enumerate(ends):
                if end == outer[row]:
                    continue
                # The next cell may have a skew cell immediately above it.
                # Its column must already be filled in the preceding row.
                if row and end >= ends[row - 1]:
                    continue
                next_ends = ends[:row] + (end + 1,) + ends[row + 1:]
                key = (next_ends, row)
                if key not in extensions:
                    extensions[key] = [0] * (placed + 1)
                target = extensions[key]
                shift = int(row > last)
                for degree, count in enumerate(counts):
                    target[degree + shift] += count
        prefixes = extensions

    totals = [0] * size
    for counts in prefixes.values():
        for degree, count in enumerate(counts):
            totals[degree] += count
    return totals


def check_example(line):
    metadata, coefficients = line.split(":")
    size, height, width, valuation, orbit_size, *parts = map(int, metadata.split()[1:])
    outer = tuple(parts[::2])
    inner = tuple(parts[1::2])
    expected = list(map(int, coefficients.split()))
    if (
        not (size > 0 and height > 0 and len(parts) == 2 * height)
        or outer[0] != width
        or sum(outer) - sum(inner) != size
        or any(not 0 <= start <= end for end, start in zip(outer, inner))
        or any(a < b for a, b in zip(outer, outer[1:]))
        or any(a < b for a, b in zip(inner, inner[1:]))
        or not 0 <= valuation < size
        or not expected
        or expected[0] <= 0
    ):
        raise ValueError("invalid EX metadata or coefficient list")

    counts = descent_counts(outer, inner, size)
    actual_valuation = next(i for i, count in enumerate(counts) if count)
    actual = counts[actual_valuation:]
    length = max(len(expected), len(actual))
    expected += [0] * (length - len(expected))
    actual += [0] * (length - len(actual))
    if (valuation, expected) != (actual_valuation, actual):
        raise ValueError(
            f"logged valuation {valuation}, coefficients {expected}; "
            f"DP valuation {actual_valuation}, coefficients {actual}"
        )
    return f"n={size} height={height} width={width} valuation={valuation} orbit={orbit_size}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", nargs="?", type=Path)
    args = parser.parse_args()
    path = args.log or Path(__file__).with_name("ordinary.log")
    try:
        rows = path.read_text().splitlines()
    except OSError as exc:
        parser.exit(1, f"{path}: {exc}\n")
    last = next((row for row in reversed(rows) if row.strip()), "")
    if args.log is None and not last.startswith("23 "):
        parser.exit(1, f"{path}: missing final 23 summary row\n")
    if not last.split() or not last.split()[0].isdecimal():
        parser.exit(1, f"{path}: missing final numeric summary row\n")

    print(f"Input {path.name}, final summary n={last.split()[0]}")
    passed = failed = 0
    for line_number, row in enumerate(rows, 1):
        if row.split(maxsplit=1)[:1] != ["EX"]:
            continue
        try:
            result = check_example(row)
        except ValueError as exc:
            failed += 1
            print(f"FAIL line {line_number}: {exc}")
        else:
            passed += 1
            print(f"PASS line {line_number}: {result}")
    print(f"EX checked={passed + failed} passed={passed} failed={failed}")
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
