"""Check every stored local-certificate by its own rules and again without hints."""

import gzip
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ARCHIVE = ROOT / "local-certificates"
SCRIPTS = ("chain_eleven", "square_cube", "mixed_two", "local_thirteen",
           "three_thirteen", "paired_thirteen", "one_fourteen", "two_fourteen",
           "three_fourteen", "seven_fourteen", "rainbow_slots")


def licensed():
    """Each original entry point proves legality of all its input clauses."""
    counts = {}
    for name in SCRIPTS:
        lines = subprocess.check_output([sys.executable, "-B", ROOT / (name + ".py")],
                                        cwd=ROOT, text=True)
        for line in lines.splitlines():
            fields = line.split()
            assert fields[2::2] == ["inputs,", "additions,", "clause"] and fields[5] == "empty"
            key = fields[0]
            assert key not in counts
            counts[key] = int(fields[1]), int(fields[3])
            print("Licensed", line, flush=True)
    return counts


def header(variables, clauses):
    return f"p cnf {variables:12d} {clauses:12d}\n".encode("ascii")


def replay(checker, path, expected):
    """Discard all hints. Keep the legal premises and additions in separate files."""
    opener = {".gz": gzip.open, ".xz": lzma.open}[path.suffix]
    with opener(path, "rb") as raw, tempfile.NamedTemporaryFile() as cnf, \
            tempfile.TemporaryFile() as proof:
        cnf.write(header(0, 0))
        variables = inputs = additions = 0
        for number, line in enumerate(raw, 1):
            tokens = line.split()
            split = tokens.index(b"0")
            clause = tokens[:split]
            hints = tokens[split+1:]
            if clause:
                variables = max(variables, max(abs(int(x)) for x in clause))
            if hints:
                assert all(0 < int(j) < number for j in hints)
                target = proof
                additions += 1
            else:
                target = cnf
                inputs += 1
            target.write(b" ".join(clause + [b"0"]) + b"\n")
        assert (inputs, additions) == expected and not clause and hints
        cnf.seek(0)
        cnf.write(header(variables, inputs))
        cnf.flush()
        proof.seek(0)
        got = subprocess.check_output([checker, cnf.name], stdin=proof, text=True)
        n, m, k, deletions, markers, goals, root_up = map(int, got.split())
        assert (n, m, k) == (variables, inputs, additions)
        assert not (deletions or markers or goals)
        print("RUP", path.name, n, m, k, "root conflict", root_up, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    proofs = {p.name.split(".txt.")[0]: p for p in ARCHIVE.glob("*.txt.*")}
    counts = licensed()
    assert len(proofs) == len(list(ARCHIVE.glob("*.txt.*"))) == 27
    assert proofs.keys() == counts.keys()
    with tempfile.TemporaryDirectory() as work:
        checker = Path(work) / "check"
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-Wall", "-Wextra",
                        "-O3", HERE / "rup-check.cpp", "-o", checker], check=True)
        for key in sorted(proofs):
            replay(checker, proofs[key], counts[key])
    print("Total archived instances, inputs, additions", len(proofs),
          sum(x for x, y in counts.values()), sum(y for x, y in counts.values()))


if __name__ == "__main__":
    main()
