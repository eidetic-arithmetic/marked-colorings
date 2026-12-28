#!/usr/bin/env python3
"""Replay the three-row propagation lemma through ordinary dimension five.

Run with the rank-five audit's python-sat dependency and a C++17 compiler.
The Glucose proof for each exported CNF is checked by rank-five-audit/rup-check.cpp.
Use --output-dir to retain the input CNFs and proof streams.
"""

import argparse
from itertools import combinations
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pysat.solvers import Solver


ROWS = range(3)
CASES = ((1, 1), (2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2), (5, 3))
CHECKER_SOURCE = Path(__file__).resolve().parent / "rank-five-audit" / "rup-check.cpp"


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def extend(source, left, right, offset):
    """Force the right endpoint reachable whenever a good prefix can extend."""
    previous, reached = offset + left, offset + right
    if source == left:
        yield (-previous, reached)
        return
    # Either the prefix is monochromatic, or the new edge preserves color.
    yield (-previous, -source, -left, reached)
    yield (-previous, source, left, reached)
    yield (-previous, -left, -right, reached)
    yield (-previous, left, right, reached)


def clauses(dimension, change):
    """Encode the normalized path and the absence of a mixed cross path.

    The canonical matching is (i, d+i), paired by ordinary exchanges along
    the given row-0 path. Keep transversals and sets with one full pair.
    All ordinary sets have size d, so a full pair entails one empty pair.
    """
    left = (1 << dimension) - 1
    ground = (1 << (2 * dimension)) - 1
    ordinary = []
    starts = []
    for points in combinations(range(2 * dimension), dimension):
        mask = sum(1 << point for point in points)
        full_pairs = (mask & (mask >> dimension)).bit_count()
        if full_pairs <= 1:
            ordinary.append(mask)
        # Reversing a cross path lets us start at the transversal with point 0.
        if full_pairs == 0 and mask & 1:
            starts.append(mask)

    assert len(starts) == 2 ** (dimension - 1)
    assert len(ordinary) == 2**dimension + dimension * (dimension - 1) * 2**max(0, dimension - 2)
    index = {mask: i for i, mask in enumerate(ordinary, start=1)}
    width = len(ordinary)
    color_count = len(ROWS) * width

    for step in range(dimension + 1):
        moved = (1 << step) - 1
        color = index[(left ^ moved) | (moved << dimension)]
        yield (color if step >= change else -color,)

    offset = color_count
    for start in starts:
        # Directed ordinary edges increase the distance from start by one.
        # An allowed path uses such edges and exactly one switch out of its
        # starting row. Thus it is a geodesic between complementary sets.
        ordinary_edges = []
        for mask in ordinary:
            for removed in bits(mask & start):
                for inserted in bits(ground ^ (mask | start)):
                    target = mask ^ removed ^ inserted
                    if target in index:
                        ordinary_edges.append((index[mask], index[target]))

        for start_row in ROWS:
            source = start_row * width + index[start]
            yield (offset + source,)
            for row in ROWS:
                row_offset = row * width
                for first, last in ordinary_edges:
                    yield from extend(source, row_offset + first, row_offset + last, offset)
                if row == start_row:
                    continue
                for site in range(1, width + 1):
                    yield from extend(source, start_row * width + site, row_offset + site, offset)
                goal = row_offset + index[ground ^ start]
                # An at-most-one-change cross path cannot have opposite ends.
                yield (-offset - goal, -source, goal)
                yield (-offset - goal, source, -goal)
            offset += color_count


def replay(directory, checker, dimension, change):
    tag = f"d{dimension}-change{change}"
    cnf = directory / f"{tag}.cnf"
    proof_path = directory / f"{tag}.rup"
    with cnf.open("w+", encoding="ascii") as formula, Solver(name="glucose4", with_proof=True) as sat:
        header = "p cnf {:10d} {:10d}\n"
        formula.write(header.format(0, 0))
        for count, clause in enumerate(clauses(dimension, change), start=1):
            formula.write(" ".join(map(str, clause)) + " 0\n")
            sat.add_clause(clause)
        variables = sat.nof_vars()
        formula.seek(0)
        formula.write(header.format(variables, count))
        if sat.solve():
            raise RuntimeError(f"{tag} was satisfiable")
        proof_path.write_text("".join(line + "\n" for line in sat.get_proof()), encoding="ascii")

    with proof_path.open("rb") as proof:
        result = subprocess.run([checker, cnf], stdin=proof, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f"{tag} standalone RUP check failed\n{result.stderr}")
    checked_vars, checked_clauses, additions, deletions, markers, goals, input_up = map(int, result.stdout.split())
    if (checked_vars, checked_clauses, markers, goals) != (variables, count, 0, 0):
        raise RuntimeError(f"{tag} unexpected checker counts: {result.stdout.strip()}")
    print(f"{tag} variables={variables} clauses={count} RUP={additions} deletions={deletions} input-UP={input_up}",
          flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions for the coverage checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, help="retain CNFs and proofs in this directory")
    args = parser.parse_args()

    # Relabel the points along the given ordinary path. Reversing the path
    # and interchanging 0 and 1 changes position p to d+1-p.
    covered = {(d, p) for d, p in CASES} | {(d, d + 1 - p) for d, p in CASES}
    assert len(CASES) == len(set(CASES)) == 9
    assert covered == {(d, p) for d in range(1, 6) for p in range(1, d + 1)}
    with TemporaryDirectory(prefix="three-row-replay-") as temporary:
        directory = args.output_dir if args.output_dir is not None else Path(temporary)
        directory.mkdir(parents=True, exist_ok=True)
        checker = Path(temporary) / "rup-check"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        CHECKER_SOURCE, "-o", checker], check=True)
        for dimension, change in CASES:
            replay(directory, checker, dimension, change)
    print(f"Checked {len(CASES)} representatives covering all {len(covered)} switch positions.", flush=True)


if __name__ == "__main__":
    main()
