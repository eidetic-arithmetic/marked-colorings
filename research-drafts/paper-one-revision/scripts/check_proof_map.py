"""Check manuscript coverage, local imports, and optionally the kernel replay log.

This tests the integrity of the map. Comparing meanings requires reading the
theorem statements and the definitions they use.
"""

import argparse
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TICK = chr(96)


def exact(subject, expected, found):
    counts = Counter(found)
    extra = sorted(set(counts) - expected)
    missing = sorted(expected - set(counts))
    repeated = sorted(k for k, count in counts.items() if count > 1)
    if extra or missing or repeated:
        raise ValueError(f"{subject}: missing {missing}, extra {extra}, repeated {repeated}")


def check():
    files = {line.split("  ./", 1)[1] for line in (ROOT / "SHA256SUMS").read_text().splitlines()}

    def read(file):
        if file not in files:
            raise ValueError(f"missing from manifest: {file}")
        return (ROOT / file).read_text(encoding="utf-8")

    modules = set()

    def visit(module):
        if module in modules:
            return
        modules.add(module)
        body = read("formal/" + module.replace(".", "/") + ".lean")
        for sub in re.findall(r"^(?:public )?import (FracDenom(?:\.\w+)*)\b", body, re.M):
            visit(sub)

    visit("FracDenom")
    exact("local imports", modules, [f[len("formal/"):-5].replace("/", ".")
                                    for f in files if f.startswith("formal/FracDenom")
                                    and f.endswith(".lean")])
    targets = set(re.findall(r"^#print axioms (\S+)\s*$", read("formal/Audit.lean"), re.M))
    papers = sorted(f[:-len("paper.tex")] for f in files
                    if f.startswith("papers/") and f.endswith("/paper.tex"))
    if not papers:
        raise ValueError("no manuscripts in the manifest")
    sections, links, claims = [], set(), 0
    for paper in papers:
        inputs, entries, count = check_paper(paper, read, targets)
        sections.extend(inputs)
        links.update(entries)
        claims += count
    exact("TeX inputs", {f for f in files if f.endswith(".tex")}, sections)
    exact("proof maps", {p + "PROOF-AUDIT.md" for p in papers},
          [f for f in files if f.startswith("papers/") and f.endswith("/PROOF-AUDIT.md")])
    for file in sorted(files):
        if file.endswith(".md"):
            for target in re.findall(r"\]\(([^)]+)\)", read(file)):
                if target.startswith(("https://", "http://", "#")):
                    continue
                path = ((ROOT / file).parent / target.split("#")[0]).resolve()
                name = path.relative_to(ROOT).as_posix()
                if name not in files and name != "SHA256SUMS" and not any(
                        f.startswith(name + "/") for f in files):
                    raise ValueError(f"{file}: invalid local link {target}")
    print(f"Matched {claims} statements to {len(links)} audited entries, "
          f"{len(sections)} TeX files, and {len(modules)} library modules.")
    return modules


def check_paper(paper, read, targets):
    """Check a manuscript against its own inputs and proof map."""
    sections = []

    def expand(name):
        file = paper + name + ".tex"
        if file in sections:
            raise ValueError(f"repeated TeX input: {file}")
        sections.append(file)
        body = re.sub(r"(?<!\\)%.*", "", read(file))
        return re.sub(r"\\input\{([^}]+)\}", lambda m: expand(m[1]), body)

    manuscript = expand("paper")
    envs = set(re.findall(r"\\newtheorem\{(\w+)\}", manuscript))
    envs.discard("innercustomthm")
    envs.update(["mainthm", "customthm", "thm", "lem", "cor", "prop", "dfn"])
    labels = []
    for match in re.finditer(r"\\begin\{(" + "|".join(sorted(envs))
                             + r")\}(.*?)\\end\{\1\}", manuscript, re.S):
        label = re.search(r"\\label\{([^}]+)\}", match[2])
        if label is None:
            raise ValueError(f"missing label in {match[0][:80]}")
        labels.append(label[1])
    if not labels:
        raise ValueError("empty manuscript")
    exact("manuscript labels", set(labels), labels)
    proof_map = read(paper + "PROOF-AUDIT.md")
    mapped = []
    links = set()
    for line in proof_map.splitlines():
        if not line.startswith("| " + TICK):
            continue
        _, label, scope, statement, names, _ = line.split("|")
        label = label.strip().strip(TICK)
        mapped.append(label)
        spot = re.search(r"\]\(([^)#]+\.tex)#L(\d+)\)", statement)
        if not spot or r"\label{" + label + "}" not in read(
                paper + spot[1]).splitlines()[int(spot[2]) - 1]:
            raise ValueError(f"{label}: wrong manuscript line")
        declarations = re.findall(TICK + "([^" + TICK + "]+)" + TICK, names)
        if "[L]" not in scope or not declarations:
            raise ValueError(f"{label}: missing proof entry")
        for name in declarations:
            full = "FracDenom." + name
            if full not in targets:
                raise ValueError(f"{label}: unaudited entry {full}")
            address = re.search(re.escape(TICK + name + TICK) +
                                r"\]\(\.\./\.\./(formal/[^)#]+\.lean)#L(\d+)\)", names)
            if not address or name.rsplit(".", 1)[-1] not in read(
                    address[1]).splitlines()[int(address[2]) - 1]:
                raise ValueError(f"{label}: wrong Lean line for {name}")
            links.add(full)
    exact("proof map", set(labels), mapped)
    print(f"{paper}  {len(labels)} statements, {len(links)} proof entries")
    return sections, links, len(labels)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    modules = check()
    if args.replay:
        actual = re.findall(r"^Replayed (\S+) \(\d+ declarations\)$",
                            args.replay.read_text(encoding="utf-8"), re.M)
        exact("replay coverage", modules, actual)
        print(f"All {len(modules)} library modules replayed.")


if __name__ == "__main__":
    main()
