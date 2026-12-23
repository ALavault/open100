from itertools import product
from pathlib import Path
from runpy import run_path


def assert_strict_ulc(coefficients, shape, statistic):
    nonzero = [i for i, coefficient in enumerate(coefficients) if coefficient]
    assert nonzero, (shape, statistic, coefficients)
    support = coefficients[nonzero[0]:nonzero[-1] + 1]
    assert all(coefficient > 0 for coefficient in support), (shape, statistic, coefficients)
    degree = len(support) - 1
    for k in range(1, degree):
        left = support[k] ** 2 * k * (degree - k)
        right = support[k - 1] * support[k + 1] * (k + 1) * (degree - k + 1)
        assert left > right, (shape, statistic, k, coefficients)


def main():
    directory = Path(__file__).resolve().parent
    word_path = directory / "word.py"
    if not word_path.is_file():
        word_path = directory.parent / "closure" / "word.py"
    dist = run_path(str(word_path))["dist"]

    lines = []
    for p, q, r in product(range(1, 10), range(1, 10), range(8)):
        shape = (p, q, r)
        w = (p,) + (1,) * r + (q,)
        o = (1,) * (len(w) - 1)
        ordinary = dist(w, o, natural=False)
        natural = dist(w, o, natural=True)
        assert_strict_ulc(ordinary, shape, "ordinary")
        assert_strict_ulc(natural, shape, "natural")
        ordinary_text = " ".join(map(str, ordinary))
        natural_text = " ".join(map(str, natural))
        lines.append(f"{p} {q} {r} : {ordinary_text} : {natural_text}\n")

    (directory / "check.txt").write_text("".join(lines), encoding="utf-8")


if __name__ == "__main__":
    main()
