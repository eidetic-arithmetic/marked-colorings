#!/usr/bin/env python3
"""Exercise the standalone checker, including malformed and corrupted proofs."""

from pathlib import Path
import random
import subprocess
import sys
import tempfile


def rows(clauses):
    return "".join(" ".join(map(str, [*row, 0])) + "\n" for row in clauses)


def cnf(variables, clauses):
    return f"p cnf {variables} {len(clauses)}\n" + rows(clauses)


def naive_conflict(formula, assumptions):
    """Reference propagation by repeated full scans, without watches or a trail."""
    assigned = set(assumptions)
    if any(-literal in assigned for literal in assigned):
        return True
    while True:
        before = len(assigned)
        for row in formula:
            if assigned.intersection(row):
                continue
            remaining = {literal for literal in row if -literal not in assigned}
            if not remaining:
                return True
            if len(remaining) == 1:
                assigned.update(remaining)
        if len(assigned) == before:
            return False


def main(checker):
    with tempfile.TemporaryDirectory() as root:
        input_file, activation_file = (Path(root) / name for name in ("input", "activations"))

        def run(formula, proof, activations=None):
            input_file.write_text(formula, encoding="ascii")
            command = [checker, str(input_file)]
            if activations is not None:
                activation_file.write_text(rows(activations), encoding="ascii")
                command.append(str(activation_file))
            return subprocess.run(command, input=proof, text=True, capture_output=True)

        def expect(formula, proof, activations=None, error=None):
            result = run(formula, proof, activations)
            if error is None:
                assert result.returncode == 0, result.stderr
            else:
                assert result.returncode == 1 and error in result.stderr, result

        up = cnf(4, [[1], [-1, 2, 2], [-2, 3, 4], [-3], [-4], [2, -2]])
        expect(up, "")
        expect("p cnf 0 1\n0\n", "")
        contradiction = [[1, 2], [1, -2], [-1, 2], [-1, -2]]
        example = cnf(2, contradiction)
        expect(example, "d 1 2 0\n2 0\n0\n")
        expect(example, "2 0\n", error="missing checked empty clause")
        expect(example, "0\n", error="addition fails RUP")
        expect(cnf(2, contradiction[:-1]), "2 0\n0\n", error="addition fails RUP")
        for bad, error in (("2\n", "missing clause terminator"), ("3 0\n", "invalid literal"),
                           ("2 0 0\n", "extra tokens after zero"), ("d1 0\n", "expected space")):
            expect(example, bad, error=error)
        expect("p cnf 2 2\n1 2 0\n", "0\n", error="count differs from header")
        conditional = cnf(2, [[1, 2], [-1, -2]])
        expect(conditional, "0\n1 2 0\n0\n", [[1, 2], [-1, -2]])
        expect(conditional, "0\n1 2 0\n0\n", [[1, 2], [1, -2]],
               error="activation assumptions fail unit propagation")
        expect(conditional, "0\n", [], error="no activation tests given")

        randomizer = random.Random(63757)
        literals = list(range(-7, 0)) + list(range(1, 8))
        rejects = 0
        for _ in range(250):
            original = [randomizer.choices(literals, k=randomizer.randint(1, 6))
                        for _ in range(randomizer.randint(5, 20))]
            formula = original.copy()
            proof = []
            invalid = None
            for _ in range(40):
                clause = randomizer.choices(literals, k=randomizer.randint(1, 5))
                if naive_conflict(formula, [-literal for literal in clause]):
                    formula.append(clause)
                    proof.append(clause)
                else:
                    invalid = clause
            # Use an explicit contradictory activation to check the additions alone.
            expect(cnf(7, original), rows(proof), [[1, -1]])
            if invalid is not None and not naive_conflict(formula, [-x for x in invalid]):
                expect(cnf(7, original), rows([*proof, invalid]), [[1, -1]],
                       error="addition fails RUP")
                rejects += 1
        assert rejects >= 100, rejects
    print(f"Checker fixtures passed and 250 random traces agreed with full-scan propagation. "
          f"Rejected {rejects} appended invalid additions.")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Usage: python3 -B test-rup.py PATH-TO-CHECKER (assertions enabled)")
    main(Path(sys.argv[1]).resolve())
