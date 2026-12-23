"""Compute ribbon descent polynomials by bounded-filling endpoint transfer."""

from itertools import accumulate
from math import comb
from pathlib import Path
from runpy import run_path


def _bounded_count(w: tuple[int, ...], m: int, natural: bool) -> int:
    # At the bottom-left cell there is one filling for each endpoint value.
    endpoints = [1] * (m + 1)
    for row, width in enumerate(reversed(w)):
        if row:
            # A north step admits old values >= the new value.
            endpoints = list(accumulate(reversed(endpoints)))[::-1]
            if not natural:
                # Exclude equality by starting the suffix one position later.
                endpoints = endpoints[1:] + [0]
        for _ in range(width - 1):
            # An east step admits old values <= the new value.
            endpoints = list(accumulate(endpoints))
    return sum(endpoints)


def poly(w: tuple[int, ...], natural: bool) -> tuple[int, ...]:
    """Return ascending coefficients for ribbon row widths w, top to bottom."""
    if any(width <= 0 for width in w):
        raise ValueError("expected positive row widths")
    if not w:
        return (1,)

    n = sum(w)
    counts = [_bounded_count(w, m, natural) for m in range(n)]
    # The descent degree is at most n-1, so only these terms are needed.
    factor = [(-1) ** j * comb(n + 1, j) for j in range(n)]
    coefficients = [
        sum(factor[j] * counts[k - j] for j in range(k + 1))
        for k in range(n)
    ]
    while coefficients[-1] == 0:
        coefficients.pop()
    return tuple(coefficients)


def _compositions(n: int):
    if n == 0:
        yield ()
        return
    for first in range(1, n + 1):
        for tail in _compositions(n - first):
            yield (first,) + tail


def main() -> None:
    directory = Path(__file__).resolve().parent
    reference = directory / "word.py"
    if not reference.is_file():
        reference = directory.parent / "closure" / "word.py"
    dist = run_path(str(reference))["dist"]
    print(f"Reference: {reference.relative_to(directory.parent)}")

    total = 0
    for n in range(1, 11):
        checked = 0
        for w in _compositions(n):
            overlaps = (1,) * (len(w) - 1)
            for natural in (True, False):
                actual = poly(w, natural)
                expected = dist(w, overlaps, natural)
                if actual != expected:
                    raise AssertionError(
                        f"w={w}, natural={natural}: got {actual}, expected {expected}"
                    )
            checked += 1
        total += checked
        print(f"n={n}: {checked} compositions, {2 * checked} comparisons passed")
    print(f"AUDIT_PASS: {total} compositions, {2 * total} comparisons, 0 mismatches")


if __name__ == "__main__":
    main()
