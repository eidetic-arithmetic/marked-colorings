#!/usr/bin/env python3
"""Generate fresh Glucose proofs and replay them in the standalone C++ checker."""

import argparse
from collections import Counter
from hashlib import file_digest, sha256
from importlib import import_module, metadata, util
from itertools import chain, count
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import NamedTuple
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))


def source(name):
    if "-" not in name:
        return import_module(name)
    spec = util.spec_from_file_location(name, HERE.parent / (name + ".py"))
    module = util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def dimacs_row(clause):
    return "".join(f"{literal} " for literal in clause) + "0\n"


class ClauseFile:
    """Collect the original clauses, then fill in the fixed-width CNF header."""

    def __init__(self, bootstrap_with=()):
        self.file = tempfile.NamedTemporaryFile(mode="w", encoding="ascii")
        self.variables = self.clauses = 0
        self.write_header()
        for clause in bootstrap_with:
            self.add_clause(clause)

    def write_header(self):
        self.file.seek(0)
        self.file.write(f"p cnf {self.variables:12d} {self.clauses:12d}\n")
        self.file.flush()

    def add_clause(self, clause):
        self.variables = max(self.variables, max(map(abs, clause), default=0))
        self.clauses += 1
        self.file.write(dimacs_row(clause))

    def delete(self):
        self.file.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.delete()


class Counts(NamedTuple):
    variables: int
    clauses: int
    additions: int
    deletions: int
    activation_markers: int
    activation_tests: int
    input_up: int


class Audit:
    def __init__(self, checker, solver, fingerprints=False):
        self.checker = checker
        self.solver = solver
        self.fingerprints = fingerprints
        self.totals = Counter()

    def proof(self, label, cnf, lines, assumptions=None):
        cnf.write_header()
        command = [self.checker, cnf.file.name]
        data = ("\n".join(lines) + "\n").encode("ascii")
        with tempfile.NamedTemporaryFile(mode="w", encoding="ascii") as goals:
            if assumptions is not None:
                goals.writelines(map(dimacs_row, assumptions))
                goals.flush()
                command.append(goals.name)
            result = subprocess.run(command, input=data, capture_output=True)
            digests = []
            if self.fingerprints:
                with open(cnf.file.name, "rb") as formula, open(goals.name, "rb") as tests:
                    digests = [file_digest(formula, "sha256").hexdigest(),
                               sha256(data).hexdigest(),
                               file_digest(tests, "sha256").hexdigest() if assumptions else "-"]
        if result.returncode:
            raise ValueError(f"{label}: {result.stderr.decode('utf8', errors='replace').strip()}")
        counts = Counts(*map(int, result.stdout.split()))
        if (counts.clauses != cnf.clauses or counts.variables != cnf.variables or
                counts.activation_tests != len(assumptions or [])):
            raise ValueError((label, "checker count mismatch", counts))
        self.totals.update(counts._asdict())
        self.totals.update(["instances"])
        print(label, *counts, *digests, sep="\t", flush=True)
        return counts

    def solve(self, label, clauses):
        with ClauseFile() as cnf, self.solver(name="glucose4", with_proof=True) as solver:
            for clause in clauses:
                cnf.add_clause(clause)
                solver.add_clause(clause)
            if solver.solve():
                raise ValueError((label, "satisfying assignment"))
            return self.proof(label, cnf, solver.get_proof())


def lift(audit):
    module = source("Five-Lift")
    cases = [(3, False), (4, False), (4, True)]
    for z, constant in cases:
        audit.solve(f"Five-Lift/{z}/{constant}", module.clauses(z, constant))
    for z, constant in cases:
        audit.solve(f"Five-Lift/upper/{z}/{constant}/double", module.clauses(
            z, constant, double_column=True, projection=False))
    audit.solve("Five-Lift/upper/4/False/triple", module.clauses(
        4, False, triple_entry=True, projection=False))


def witness(audit):
    module = source("Five-Lift-Witness")
    for center_v in (False, True):
        audit.solve(f"Five-Lift-Witness/{'v' if center_v else 'Q'}", module.clauses(center_v))


def split(audit):
    module = source("lower16_split")
    rows = list(module.representatives())
    assert len(rows) == 83
    for code in rows:
        audit.solve(f"lower16_split/{code}", module.clauses(code))
    audit.solve("lower16_path", source("lower16_path").clauses(tuple(1 << i for i in range(8))))


def negative(audit):
    module = source("lower16_negative")

    def solver(name, **kwargs):
        # Keep the original enumeration, model search, and activation construction.
        if name == "m22":
            return ClauseFile(**kwargs)
        return audit.solver(name=name, **kwargs)

    totals = Counter()
    for code in module.representatives():
        ordinal = count()

        def proof(solver, cnf, assumptions):
            if assumptions == [[]]:
                label = f"lower16_negative/{code}/labels"
                assumptions = None
            else:
                label = f"lower16_negative/{code}/weighted/{next(ordinal)}"
            return audit.proof(label, cnf, solver.get_proof(), assumptions).additions

        with patch.object(module, "Solver", solver), patch.object(module, "check_proof", proof):
            totals.update(module.classify(code))
    assert tuple(totals[key] for key in ("cube", "walk", "weighted_cnfs", "weighted_tests")) == (
        10, 111595, 148, 3279)


def rainbow(audit):
    joint25 = source("rainbow_joint25")
    common = ((0, 8), (1, 8), (2, 8))
    rows = list(joint25.cases(2)) + [row for row in joint25.cover() if row != common]
    assert len(rows) == 47
    selected = set(rows)
    assert all(options & selected or options == {common} for options in joint25.options())
    for row in rows:
        audit.solve(f"rainbow_joint25/{row}", joint25.clauses(row))
    joint24 = source("rainbow_joint24")
    for variant, rows, generator, size in (
            ("triple", list(joint24.triples()), joint25.clauses, 123),
            ("four", list(joint24.fours()), joint24.clauses, 7)):
        assert len(rows) == size
        for row in rows:
            audit.solve(f"rainbow_joint24/{variant}/{row}", generator(row))
    double = source("rainbow_double26")
    rows = list(double.doublecases())
    assert len(rows) == 36
    for row in rows:
        audit.solve(f"rainbow_double26/{row}", double.clauses(row))


def damage(audit):
    rainbow = source("rainbow_damage")
    upper = source("upper_damage")
    for generator, expected in ((rainbow, 26), (upper, 180)):
        rows = list(generator.patterns())
        assert len(rows) == expected
        for row in rows:
            audit.solve(f"{generator.__name__}/{row}", rainbow.clauses(row))
    for k in range(1, 4):
        audit.solve(f"upper_damage/mixed/{k}", upper.mixed_clauses(k))


def columns(audit):
    for name, cases in (("upper25_two_columns", ("vertex", "edge", "small")),
                        ("upper25_three_columns", ("small", "4+3", "4+2", "edge"))):
        module = source(name)
        for case in cases:
            audit.solve(f"{name}/{case}", module.clauses(case))


def stable(audit):
    module = source("upper25_stable_budget")

    def independence(clauses, _label):
        return audit.solve("upper25_stable_budget/independence-at-twelve", clauses)

    with patch.object(module, "rup", independence):
        module.independence_twelve()
    for order, units, names, expected in ((13, 2, 5, 7), (14, 2, 6, 8),
                                          (13, 3, 6, 20), (15, 3, 7, 26)):
        rows = list(module.configurations(order, units))
        assert len(rows) == expected
        for positions in rows:
            audit.solve(f"upper25_stable_budget/{order}/{positions}",
                        module.clauses(order, names, positions))


def square(audit):
    module = source("upper25_square")
    for small, units in module.starts():
        audit.solve(f"upper25_square/{small}/{tuple(units)}",
                    chain(module.clauses(small), ([literal] for literal in units)))


def palettes(audit):
    for name, variants, check in (("upper25_palette_thirteen", 3, "verify_degrees"),
                                   ("upper25_palette_singleton", 2, "verify_counts")):
        module = source(name)
        getattr(module, check)()
        for extra in range(variants):
            skipped = 0
            for index, profile in enumerate(module.profiles()):
                clauses = module.formula(profile, extra, extra == 0)
                label = f"{name}/{extra}/{index}"
                if clauses is None:
                    skipped += 1
                    print(f"{label}\tcoincident one-site supports", flush=True)
                    continue
                audit.solve(label, clauses)
            assert skipped == 2


def main():
    groups = {fn.__name__: fn for fn in
              (lift, witness, split, negative, rainbow, damage, columns, stable, square, palettes)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="*", metavar="GROUP",
                        help="choose from " + ", ".join(groups) + " (default all)")
    parser.add_argument("--checker", type=Path, help="path to an already compiled checker")
    parser.add_argument("--fingerprints", action="store_true",
                        help="include SHA-256 of each emitted CNF, proof and activation file")
    args = parser.parse_args()
    for name in args.groups:
        if name not in groups:
            parser.error(f"unknown group {name!r}")

    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    installed = metadata.version("python-sat")
    if installed != "1.9.dev27":
        raise SystemExit(f"Install python-sat==1.9.dev27 (found {installed}).")
    from pysat.solvers import Solver

    with tempfile.TemporaryDirectory() as scratch:
        checker = args.checker
        if checker is None:
            checker = Path(scratch) / "rup-check"
            subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3", "-Wall", "-Wextra",
                            str(HERE / "rup-check.cpp"), "-o", str(checker)], check=True)
        extra = ["cnf_sha256", "proof_sha256", "activations_sha256"] if args.fingerprints else []
        print("case", *Counts._fields, *extra, sep="\t", flush=True)
        for name in dict.fromkeys(args.groups or groups):
            audit = Audit(checker.resolve(), Solver, args.fingerprints)
            groups[name](audit)
            expected = {"lift": 7, "witness": 2, "split": 84, "negative": 221,
                        "rainbow": 213, "damage": 209, "columns": 7, "stable": 62,
                        "square": 11, "palettes": 225}
            assert audit.totals["instances"] == expected[name]
            assert audit.totals["activation_tests"] == (3279 if name == "negative" else 0)
            print("total", name, *(f"{key}={value}" for key, value in audit.totals.items()),
                  sep="\t", flush=True)


if __name__ == "__main__":
    main()
