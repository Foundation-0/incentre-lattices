"""Change one expression at a time in memory and demand a mathematical discrepancy."""

from pathlib import Path
from types import ModuleType

import geometry
import motion
import oracle
import rigidity
import shell


def mutate(module, before, after):
    path = Path(module.__file__)
    source = path.read_text(encoding="utf-8")
    if source.count(before) != 1:
        raise AssertionError(("ambiguous replacement", before))
    variant = ModuleType("variant")
    exec(compile(source.replace(before, after), path.name, "exec"), vars(variant))
    return variant


def run():
    seed, forum = geometry.SEED, geometry.FORUM
    probes = (seed, forum, shell.SHARP, ((0, 0), (2, 0), (0, 1), (1, -1)))
    truth = [oracle.audit(x) for x in probes]
    killed = []
    for name, before, after in (
        ("orthogonal", "else a*b", "else 0"),
        ("obtuse", "else a*b", "else -a*b"),
        ("double product", "else a*b", "else 2*a*b"),
        ("missing square", "a*a + b*b", "a*a"),
        ("wrong displacement", "p[1] - q[1]", "p[1] + q[1]"),
        ("unsigned area", " - (q[1] - p[1])", " + (q[1] - p[1])"),
        ("wrong base", "r[0] - p[0]", "r[0] + p[0]"),
        ("first cofactor", "heights[p] *", "-heights[p] *"),
        ("second cofactor", "- heights[q]", "+ heights[q]"),
        ("third cofactor", "+ heights[r]", "- heights[r]"),
        ("fourth cofactor", "- heights[s]", "+ heights[s]"),
        ("omit lift", "heights[r] *", "0 *"),
    ):
        variant = mutate(geometry, before, after)
        if [variant.audit(x) for x in probes] == truth:
            raise AssertionError(("survived", name))
        killed.append(name)
    for name, before, after in (
        ("Gram sign", "max(i, j)], -1", "max(i, j)], 1"),
        ("permanent", "(w, v, -1)", "(w, v, 1)"),
    ):
        variant = mutate(rigidity, before, after)
        if variant.certify(seed) == rigidity.certify(seed):
            raise AssertionError(("survived", name))
        killed.append(name)
    for name, before, after, test in (
        ("Gale sign", "(-1)**j", "1", "tangent"),
        ("edge centring", "- q[i][i]*q[j][j]", "+ q[i][i]*q[j][j]", "top_colour"),
        ("incidence sign", "q[j][i] += 1", "q[j][i] -= 1", "top_colour"),
    ):
        variant = mutate(motion, before, after)
        try:
            getattr(variant, test)(seed)
        except AssertionError:
            killed.append(name)
        else:
            raise AssertionError(("survived", name))
    return killed
