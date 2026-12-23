#!/usr/bin/env python3
"""Independent input reconstruction and RUP replay for five E=2 orbits.

Uses Python's standard library and a C++17 compiler; no SAT solver.
This does not import the search generator. The listed anchors are checked
directly for disjointness and their actual post-loss demands.
"""

from hashlib import sha256
from itertools import combinations
import gzip
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
CASES = {
    "double-inside": ((2,), (0, 1), ((0, 2, 3, 4), (1, 5, 6, 7)), 41470),
    "double-outside": ((2,), (1, 2), ((0, 1, 3, 4), (2, 5, 6, 7)), 41302),
    "split-both": ((1, 1), (0, 1), ((0, 2, 3, 4), (1, 5, 6, 7)), 41974),
    "split-one": ((1, 1), (0, 2), ((0, 1, 3, 4), (2, 5, 6, 7)), 41806),
    "split-neither": ((1, 1), (2, 3), ((0, 1, 2, 4), (3, 5, 6, 7)), 41764),
}


def audit_formula(raw, case):
    parts, pair, anchors, expected_count = CASES[case]
    marks = dict(enumerate(parts))
    pair = set(pair)
    vertices = list(combinations(range(11), 4))

    def demand(vertex):
        return 1 + sum(marks.get(point, 0) for point in vertex) - int(pair.issubset(vertex))

    def variable(index, color):
        return 1 + 6*index + color

    expected = []
    histogram = {}
    for i, vertex in enumerate(vertices):
        d = demand(vertex)
        histogram[str(d)] = histogram.get(str(d), 0) + 1
        names = tuple(variable(i, color) for color in range(6))
        block = [list(row) for row in combinations(names, 7-d)]
        block += [[-name for name in row] for row in combinations(names, d+1)]
        # Check every assignment independently against the desired meaning.
        for mask in range(64):
            values = {names[color]: bool(mask & (1 << color)) for color in range(6)}
            satisfied = all(any(values[abs(literal)] == (literal > 0)
                                for literal in row) for row in block)
            assert satisfied == (mask.bit_count() == d)
        expected.extend(block)

    edges = 0
    for i, vertex in enumerate(vertices):
        for j, previous in enumerate(vertices[:i]):
            if set(vertex).isdisjoint(previous):
                edges += 1
                expected.extend([[-variable(i, color), -variable(j, color)]
                                 for color in range(6)])
    assert edges == 5775
    assert set(anchors[0]).isdisjoint(anchors[1])
    next_name = 0
    anchor_demands = []
    for anchor in anchors:
        d = demand(anchor)
        assert d > 0
        anchor_demands.append(d)
        index = vertices.index(anchor)
        expected.extend([[variable(index, color)] for color in range(next_name, next_name+d)])
        next_name += d
    assert next_name == 4 <= 6

    lines = raw.decode().splitlines()
    assert lines[0] == f"p cnf 1980 {expected_count}"
    actual = []
    for line in lines[1:]:
        literals = list(map(int, line.split()))
        assert literals.pop() == 0
        assert all(1 <= abs(literal) <= 1980 for literal in literals)
        actual.append(literals)
    assert len(actual) == expected_count
    assert actual == expected
    return {
        "marks": list(parts), "pair": sorted(pair), "anchors": anchors,
        "anchor_demands": anchor_demands, "demand_histogram": histogram,
        "variables": 1980, "clauses": expected_count, "disjoint_pairs": edges,
        "input_audit": "independent exact clause-for-clause reconstruction",
        "cardinality_audit": "all 64 assignments at each of 330 vertices, including zero demand",
        "palette_audit": "four positive units on disjoint vertices with their actual demands",
    }


def main():
    certificates = HERE / "certificates"
    build = HERE / ".build" / "two-mark-pair-loss"
    build.mkdir(parents=True, exist_ok=True)
    source = HERE / "check_drup.cpp"
    checker = build / "check_drup"
    if not checker.exists() or checker.stat().st_mtime < source.stat().st_mtime:
        subprocess.run(["g++", "-O3", "-std=c++17", str(source), "-o", str(checker)], check=True)
    result = {}
    for case in CASES:
        name = "n11-e2-pair-loss-" + case
        receipt = json.loads((certificates / (name + ".json")).read_text())
        assert receipt["answer"] == "UNSAT"
        raw = {}
        for suffix in ("cnf", "drup"):
            data = gzip.decompress((certificates / (name + "." + suffix + ".gz")).read_bytes())
            key = "cnf_sha256" if suffix == "cnf" else "proof_sha256"
            assert sha256(data).hexdigest() == receipt[key]
            (build / (name + "." + suffix)).write_bytes(data)
            raw[suffix] = data
        audit = audit_formula(raw["cnf"], case)
        assert audit["demand_histogram"] == receipt["demand_histogram"]
        replay = subprocess.run(
            [str(checker), str(build / (name + ".cnf")), str(build / (name + ".drup"))],
            text=True, capture_output=True, check=True,
        )
        assert "RUP additions" in replay.stdout and "final empty clause" in replay.stdout
        audit["proof_replay"] = replay.stdout.strip()
        audit["cnf_sha256"] = sha256(raw["cnf"]).hexdigest()
        audit["proof_sha256"] = sha256(raw["drup"]).hexdigest()
        result[case] = audit
        print("PASS:", name, replay.stdout.strip(), flush=True)
    report = {
        "status": "all five orbits independently verified",
        "theorem": "For every nonnegative integral mark vector of total two on eleven points and every fixed pair T, the demand 1+e(S)-1[T subset S] has no cover by six intersecting families.",
        "orbits": result,
    }
    (HERE / "two-mark-pair-loss-certificates.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
