#!/usr/bin/env python3
"""Independent reconstruction and RUP replay of seven clipped two-pair losses.

Only Python's standard library and a C++17 compiler are required.
The search generator is neither imported nor executed.
"""

from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from itertools import combinations
import gzip
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
CASES = {
    "equal-inside": (((0, 1), (0, 1)), ((0, 2, 3, 4), (1, 5, 6, 7)), 32628, 11378),
    "equal-outside": (((1, 2), (1, 2)), ((0, 1, 3, 4), (2, 5, 6, 7)), 32740, 9935),
    "overlap-center": (((0, 1), (0, 2)), ((0, 3, 4, 5), (1, 2, 6, 7)), 32684, 16932),
    "overlap-leaf": (((0, 1), (1, 2)), ((0, 2, 3, 4), (1, 5, 6, 7)), 32628, 12339),
    "overlap-outside": (((1, 2), (1, 3)), ((0, 1, 4, 5), (2, 3, 6, 7)), 32628, 8512),
    "disjoint-inside": (((0, 1), (2, 3)), ((0, 2, 4, 5), (1, 3, 6, 7)), 32642, 8158),
    "disjoint-outside": (((1, 2), (3, 4)), ((0, 1, 3, 5), (2, 4, 6, 7)), 32594, 11413),
}


def audit_formula(raw, case):
    pairs, anchors, clause_count, _ = CASES[case]
    vertices = list(combinations(range(11), 4))

    def demand(vertex):
        removed = sum(set(pair).issubset(vertex) for pair in pairs)
        return max(0, 1 + int(0 in vertex) - removed)

    def var(index, color):
        return 5*index + color + 1

    expected = []
    histogram = {}
    for i, vertex in enumerate(vertices):
        d = demand(vertex)
        histogram[str(d)] = histogram.get(str(d), 0) + 1
        names = [var(i, color) for color in range(5)]
        block = [list(row) for row in combinations(names, 6-d)]
        block += [[-name for name in row] for row in combinations(names, d+1)]
        for mask in range(32):
            truth = {names[color]: bool(mask & (1 << color)) for color in range(5)}
            satisfied = all(any(truth[abs(literal)] == (literal > 0)
                                for literal in row) for row in block)
            assert satisfied == (mask.bit_count() == d)
        expected.extend(block)

    edge_count = 0
    for i, vertex in enumerate(vertices):
        for j, previous in enumerate(vertices[:i]):
            if set(vertex).isdisjoint(previous):
                edge_count += 1
                expected.extend([[-var(i, color), -var(j, color)] for color in range(5)])
    assert edge_count == 5775
    assert set(anchors[0]).isdisjoint(anchors[1])
    assert [demand(vertex) for vertex in anchors] == [2, 1]
    a, b = [vertices.index(anchor) for anchor in anchors]
    expected += [[var(a, 0)], [var(a, 1)], [var(b, 2)]]

    lines = raw.decode().splitlines()
    assert lines[0] == f"p cnf 1650 {clause_count}"
    actual = []
    for line in lines[1:]:
        row = list(map(int, line.split()))
        assert row.pop() == 0
        assert all(1 <= abs(literal) <= 1650 for literal in row)
        actual.append(row)
    assert actual == expected and len(actual) == clause_count
    return {
        "pairs": pairs, "anchors": anchors, "anchor_demands": [2, 1],
        "demand_histogram": histogram, "variables": 1650,
        "clauses": clause_count, "disjoint_pairs": edge_count,
        "input_audit": "independent exact clause-for-clause reconstruction",
        "cardinality_audit": "all 32 assignments at each of 330 vertices, including clipped zero demands",
        "palette_audit": "three units on disjoint vertices with demands two and one",
    }


def main():
    certificates = HERE / "certificates"
    build = HERE / ".build" / "two-pair-loss"
    build.mkdir(parents=True, exist_ok=True)
    source = HERE / "check_drup.cpp"
    checker = build / "check_drup"
    if not checker.exists() or checker.stat().st_mtime < source.stat().st_mtime:
        subprocess.run(["g++", "-O3", "-std=c++17", str(source), "-o", str(checker)], check=True)
    results = {}
    for case in CASES:
        stem = "n11-e1-two-pair-loss-" + case
        receipt = json.loads((certificates / (stem + ".json")).read_text())
        assert receipt["answer"] == "UNSAT"
        raw = {}
        for suffix in ("cnf", "drup"):
            data = gzip.decompress((certificates / (stem + "." + suffix + ".gz")).read_bytes())
            key = "cnf_sha256" if suffix == "cnf" else "proof_sha256"
            assert sha256(data).hexdigest() == receipt[key]
            (build / (stem + "." + suffix)).write_bytes(data)
            raw[suffix] = data
        audit = audit_formula(raw["cnf"], case)
        assert audit["demand_histogram"] == receipt["demand_histogram"]
        audit["cnf_sha256"] = sha256(raw["cnf"]).hexdigest()
        audit["proof_sha256"] = sha256(raw["drup"]).hexdigest()
        results[case] = audit

    def replay(case):
        stem = "n11-e1-two-pair-loss-" + case
        result = subprocess.run(
            [str(checker), str(build / (stem + ".cnf")), str(build / (stem + ".drup"))],
            text=True, capture_output=True, check=True,
        )
        assert f"{CASES[case][3]} RUP additions" in result.stdout
        assert "final empty clause" in result.stdout
        return case, result.stdout.strip()

    with ThreadPoolExecutor(max_workers=4) as pool:
        pending = [pool.submit(replay, case) for case in CASES]
        for future in as_completed(pending):
            case, result = future.result()
            results[case]["proof_replay"] = result
            print("PASS:", case, result, flush=True)
    report = {
        "status": "all seven orbits independently verified",
        "theorem": "For every marked point x and pairs T,U on eleven points, possibly equal, max(0,1+1[x in S]-1[T subset S]-1[U subset S]) cannot be covered by five intersecting families.",
        "orbits": results,
    }
    (HERE / "two-pair-loss-certificates.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
