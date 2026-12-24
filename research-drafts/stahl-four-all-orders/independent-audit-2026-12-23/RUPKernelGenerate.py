#!/usr/bin/env python3
"""Generate Lean proof terms from DIMACS and explicit LRUP.
The input and every referenced clause, pivot and contradiction are made
concrete. No native proof acceptance or certificate axiom is emitted."""
import argparse
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("cnf", type=Path)
p.add_argument("lrup", type=Path)
p.add_argument("out", type=Path)
p.add_argument("--steps", type=int, default=1)
p.add_argument("--batch-size", type=int, default=0)
p.add_argument("--separate", action="store_true")
p.add_argument("--hint-limit", type=int, default=None)
p.add_argument("--sparse", action="store_true")
p.add_argument("--block", type=int, default=128)
a = p.parse_args()
assert a.batch_size>=0
if a.batch_size:
    assert a.separate and a.hint_limit is None
    a.out.mkdir(parents=True, exist_ok=True)
raw = a.cnf.read_text().splitlines()
head = next(s for s in raw if s.startswith("p "))
_, _, nv, nc = head.split()
nv, nc = int(nv), int(nc)
cnf = [list(map(int,s.split())) for s in raw if s and s[0] not in "cp"]
assert all(c[-1] == 0 for c in cnf)
cnf = [c[:-1] for c in cnf]
assert len(cnf)==nc
def lit(l):
    assert 0 < abs(l) <= nv
    return f"({abs(l)}, {'true' if l>0 else 'false'})"
def clause(c):
    return "["+", ".join(map(lit,c))+"]"
def array(f):
    return "#["+",\n".join(map(clause,f))+"]"
def known(facts, known_names):
    res = "knownNil v"
    for l in reversed(facts):
        res = f"knownCons v {lit(l)} _ {known_names[l]} ({res})"
    return res
if a.sparse:
    used=set()
    for i,line in enumerate(a.lrup.open()):
        if i==a.steps: break
        xs=list(map(int,line.split())); n=xs[0]; hs=xs[n+2:]
        used.update(j for j in (hs[::2] if a.hint_limit is None else hs[::2][:a.hint_limit]) if j < nc)
    ordered=sorted(used)
    mapping={j:i for i,j in enumerate(ordered)}
    cnf_blocks=[cnf[j] for j in ordered]
else:
    mapping={j:j for j in range(nc)}
    cnf_blocks=cnf
blocks = [cnf_blocks[i:i+a.block] for i in range(0,len(cnf_blocks),a.block)]
with (a.out / "RUPKernelInput.lean" if a.batch_size else a.out).open("w") as initial:
    o=initial
    print("import RUPKernelLocal\nnamespace StahlRUP.Archive\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000",file=o)
    for i,b in enumerate(blocks):
        print(f"def b{i} : Formula := {array(b)}",file=o)
    print("def bs : Array Formula := #["+", ".join(f"b{i}" for i in range(len(blocks)))+"]",file=o)
    print("def f : Formula := blocked bs",file=o)
    if a.sparse:
        print("-- Input index map (zero-based); explicit local subset only:",file=o)
        print("-- "+",".join(str(i) for i in ordered),file=o)
    if a.batch_size:
        print("end StahlRUP.Archive",file=o)
        o.close()
    allclauses = cnf.copy()
    count = 0
    for i,line in enumerate(a.lrup.open()):
        if i == a.steps: break
        if a.batch_size and i%a.batch_size==0:
            b=i//a.batch_size
            module=f"RUPKernelBatch{b:05d}"
            if b:
                print("end StahlRUP.Archive",file=o)
                o.close()
            previous=f"RUPKernelBatch{b-1:05d}" if b else "RUPKernelInput"
            o=(a.out/f"{module}.lean").open("w")
            print(f"import {previous}\nnamespace StahlRUP.Archive\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option linter.unusedVariables false",file=o)
        xs=list(map(int,line.split())); n=xs[0]
        target=xs[1:1+n]; k=xs[1+n]; hint=xs[2+n:]
        assert len(hint)==2*k+1
        hints=list(zip(hint[0:-1:2],hint[1:-1:2]))
        last=hint[-1]
        if a.hint_limit is not None:
            assert i==0 and 0<a.hint_limit<=len(hints)
            hints=hints[:a.hint_limit]
            last=hints[-1][0]
        assert all(0 <= j < len(allclauses) for j,_ in hints) and 0 <= last < len(allclauses)
        if a.separate:
            assert a.hint_limit is None
            T=clause(target)
            args=f"(v : Valuation) (hm : Model v f) (ht : ¬ Satisfies v {T})"
            def printl(x): print(x,file=o)
            used=set(j for j,_ in hints)|{last}
            for b in sorted({mapping[j]//a.block for j in used if j<nc}):
                printl(f"theorem block_{i}_{b} (v : Valuation) (hm : Model v f) : Model v b{b} := model_block v bs b{b} {b} (by rfl) hm")
            for j in sorted(used):
                c=clause(allclauses[j])
                if j<nc:
                    b,k=divmod(mapping[j],a.block)
                    rhs=f"model_index v b{b} {k} {c} (by rfl) (block_{i}_{b} v hm)"
                else:
                    rhs=f"step{j-nc} v hm"
                printl(f"theorem src_{i}_{j} (v : Valuation) (hm : Model v f) : Satisfies v {c} := {rhs}")
            names={}
            for t,l in enumerate(target):
                name=f"neg_{i}_{t}"
                printl(f"theorem {name} (v : Valuation) (ht : ¬ Satisfies v {T}) : Holds v {lit(-l)} := assumeNeg v {T} {lit(l)} ht (by decide)")
                names[-l]=f"({name} v ht)"
            for t,(j,l) in enumerate(hints):
                c=allclauses[j]; assert l in c
                facts=[-x for x in c if x!=l]
                assert all(x in names for x in facts)
                name=f"u_{i}_{t}"
                printl(f"theorem {name} {args} : Holds v {lit(l)} := unitLocal_sound v {clause(c)} {clause(facts)} {lit(l)} (src_{i}_{j} v hm) ({known(facts,names)}) (by rfl)")
                names[l]=f"({name} v hm ht)"
            c=allclauses[last]; facts=[-x for x in c]
            assert all(x in names for x in facts)
            printl(f"theorem step{i} (v : Valuation) (hm : Model v f) : Satisfies v {T} := by\n  by_cases ht : Satisfies v {T}\n  · exact ht\n  · exfalso\n    exact conflictLocal_sound v {clause(c)} {clause(facts)} (src_{i}_{last} v hm) ({known(facts,names)}) (by rfl)")
            allclauses.append(target); count+=1
            if not target:
                printl(f"theorem archive_unsat : ¬ ∃ v, Model v f := by\n  intro ⟨v, hm⟩\n  have h := step{i} v hm\n  simp [Satisfies] at h\n#print axioms archive_unsat")
                break
            continue
        if a.hint_limit is None:
            print(f"theorem step{i} (v : Valuation) (hm : Model v f) : Satisfies v {clause(target)} := by",file=o)
            print("  by_cases ht : Satisfies v "+clause(target)+"\n  · exact ht\n  · exfalso",file=o)
        else:
            print(f"theorem step{i} (v : Valuation) (hm : Model v f) (ht : ¬ Satisfies v {clause(target)}) : Holds v {lit(hints[-1][1])} := by",file=o)
        def ln(s): print(("    " if a.hint_limit is None else "  ")+s,file=o)
        blocks_used = sorted({mapping[j]//a.block for j in [k for k,_ in hints]+[last] if j<nc})
        for b in blocks_used: ln(f"have m{b} : Model v b{b} := model_block v bs b{b} {b} (by rfl) hm")
        needed = sorted(set([j for j,_ in hints]+[last]))
        for j in needed:
            c=clause(allclauses[j])
            if j<nc:
                b,k=divmod(mapping[j],a.block)
                ln(f"have c{j} : Satisfies v {c} := model_index v b{b} {k} {c} (by rfl) m{b}")
            else:
                ln(f"have c{j} : Satisfies v {c} := step{j-nc} v hm")
        names={}
        for t,l in enumerate(target):
            name=f"neg{t}"
            ln(f"have {name} : Holds v {lit(-l)} := assumeNeg v {clause(target)} {lit(l)} ht (by decide)")
            names[-l]=name
        for t,(j,l) in enumerate(hints):
            c=allclauses[j]
            assert l in c
            facts=[-x for x in c if x!=l]
            assert all(x in names for x in facts), (i,j,l,facts)
            name=f"u{t}"
            ln(f"have {name} : Holds v {lit(l)} := unitLocal_sound v {clause(c)} {clause(facts)} {lit(l)} c{j} ({known(facts,names)}) (by rfl)")
            names[l]=name
        if a.hint_limit is not None:
            ln(f"exact u{len(hints)-1}")
            count += 1
            break
        c=allclauses[last]; facts=[-x for x in c]
        assert all(x in names for x in facts)
        ln(f"exact conflictLocal_sound v {clause(c)} {clause(facts)} c{last} ({known(facts,names)}) (by rfl)")
        allclauses.append(target);count+=1
        if not target:
            print(f"theorem archive_unsat : ¬ ∃ v, Model v f := by\n  intro ⟨v, hm⟩\n  have h := step{i} v hm\n  simp [Satisfies] at h\n#print axioms archive_unsat",file=o)
            break
    for i in range(count):print(f"#print axioms step{i}",file=o)
    print("end StahlRUP.Archive",file=o)
    if a.batch_size: o.close()
print(f"Generated {len(cnf_blocks)}-clause formula ({nc} archived input clauses total) and {count} actual RUP steps.")
