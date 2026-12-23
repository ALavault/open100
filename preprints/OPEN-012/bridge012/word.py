"""Count descents of skew tableaux by their row words."""


def dist(w: tuple[int, ...], o: tuple[int, ...], natural: bool) -> tuple[int, ...]:
    """Return the descent coefficients in ascending degree for lengths w and overlaps o.

    Rows are indexed from top to bottom. Count decreases in row index when
    natural is true and increases otherwise. The first entry adds no descent.
    """
    height = len(w)
    if len(o) != max(0, height - 1) or any(length <= 0 for length in w):
        raise ValueError("expected positive row lengths and one overlap per adjacent pair")
    if any(not 0 <= overlap <= min(upper, lower) for overlap, upper, lower in zip(o, w, w[1:])):
        raise ValueError("overlaps must be between zero and the shorter row length")
    if height == 0:
        return (1,)

    # Each overlap is a suffix of the lower row and a prefix of the upper row.
    # A lower row may fill its nonoverlapping cells plus one cell per upper cell filled.
    free = (w[0],) + tuple(length - overlap for length, overlap in zip(w[1:], o))
    initial_last = -1 if natural else height
    prefixes = {((0,) * height, initial_last): [1]}
    size = sum(w)
    for placed in range(size):
        extensions = {}
        for (used, last), coefficients in prefixes.items():
            for row, count in enumerate(used):
                if count == w[row] or (row > 0 and count >= free[row] + used[row - 1]):
                    continue
                next_used = used[:row] + (count + 1,) + used[row + 1:]
                key = (next_used, row)
                if key not in extensions:
                    extensions[key] = [0] * (placed + 1)
                target = extensions[key]
                shift = int(row < last if natural else row > last)
                for degree, coefficient in enumerate(coefficients):
                    target[degree + shift] += coefficient
        prefixes = extensions

    result = [0] * size
    for coefficients in prefixes.values():
        for degree, coefficient in enumerate(coefficients):
            result[degree] += coefficient
    while result[-1] == 0:
        result.pop()
    return tuple(result)
