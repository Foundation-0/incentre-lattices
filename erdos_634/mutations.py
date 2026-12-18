"""Alter actual pieces, bypassing the builder, and demand geometric rejection."""


def cases(target, pieces):
    a, b, c = target
    yield "orientation", (b, a, c), pieces
    yield "base", (a, (b[0] + 1, b[1]), c), pieces
    yield "apex", (a, b, (c[0], c[1] - 1)), pieces
    yield "gap", target, pieces[:-1]
    yield "double cover", target, pieces + [pieces[-1]]
    yield "missing grid", target, [p for p in pieces if not p.rows]

    def altered(i, **fields):
        copy = pieces.copy()
        copy[i] = copy[i]._replace(**fields)
        return copy

    index = next(i for i, p in enumerate(pieces) if p.rows)
    grid = pieces[index]
    triangle = pieces[-1]
    for value in (0, -1, True, grid.cols + 1):
        yield f"columns {value}", target, altered(index, cols=value)
    for value in (-1, 0, False, grid.rows + 1):
        yield f"rows {value}", target, altered(index, rows=value)
    yield "diagonal", target, altered(index, q=tuple(
        2 * x - y for x, y in zip(grid.p, grid.q)))
    yield "flat", target, altered(index, q=grid.p)
    yield "scale", target, altered(-1, cols=triangle.cols + 1)
    yield "type", target, altered(-1, p=(False, 0))
    for field, point in zip("pqr", triangle[:3]):
        yield f"vertex {field}", target, altered(-1, **{field: (point[0], point[1] - 1)})
    # Preserve SSS and area. Translate a whole piece, or substitute one of equal area.
    for dx in (1, 10**9):
        changed = {k: (x + dx, y) for k, (x, y) in zip("pqr", triangle[:3])}
        yield f"translation {dx}", target, altered(-1, **changed)
    i, j = [i for i, p in enumerate(pieces) if not p.rows and p.cols == 2][:2]
    copy = pieces.copy()
    copy[i] = pieces[j]
    yield "equal area substitution", target, copy


def test(build, verify, rejection):
    target, groups = build(2, 3, 7)
    pieces = sum(groups, [])
    verify(2, 3, 7, target, pieces)
    killed = {}
    for label, outer, changed in cases(target, pieces):
        try:
            verify(2, 3, 7, outer, changed)
        except rejection as exc:
            killed[label] = str(exc)
        else:
            raise ValueError(f"Surviving mutant {label}")
    if len(killed) != 24 or killed["equal area substitution"] != "overlap":
        raise ValueError("Mutation coverage changed")
    return killed
