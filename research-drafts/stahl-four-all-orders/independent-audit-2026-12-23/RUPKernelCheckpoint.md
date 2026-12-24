# Direct kernel RUP proof checkpoint

Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).

Unlike native acceptance of all 26 original traces, this checkpoint directly checks ordinary Lean theorem terms. `RUPKernel.lean` proves prefix composition and unsatisfiability from a final empty addition; `RUPKernelLocal.lean` proves small-fact unit and conflict soundness, the exact semantics of a blocked CNF, and literal-negation assumptions. `RUPKernelGenerate.py` converts the exact earlier explicit hints to proof terms. The generator is untrusted; every source clause lookup, unit, and conflict is checked by Lean. In separate mode the hints are separate theorem declarations, avoiding an enormous accumulated local context; a clause proved at an earlier step can be cited by its theorem. An empty clause would produce a closed unsatisfiability theorem.

## Concrete verified checkpoint

Archive: `n11-e1-pair-hole-inside-10` (8,146 RUP additions, 32,840 input clauses, 1,650 variables).
SHA256 of uncompressed formula and DRUP and converter output:

    396d09f2c4971cdc9cae93e91768a728088b9116652beb383808639c7ff11fe8  formula.cnf
    bd31d182f5208a45bdc43288aa0e0ae5e3352c7fd929f102fac07a3ba32a6b85  proof.drup
    8581d3e95ab74159206bfe675df24090b56571b4811816e805c14b7e4a738ba0  proof.lrup

Regenerated LRUP: 38,978,030 bytes, exactly 8,146 lines. Original converter confirmed UNSAT and 10,856 ignored deletions. The first addition has 487 unit hints and a final conflict. We checked the first sixteen actual hints in 1.4 seconds against their exact 16 source clauses, and then the **entire first addition** in 22.0 seconds as a universally quantified theorem over its 488 exact source clauses. The generated input retains an explicit source-index map in sparse mode. The sparse result does not itself establish the kernel subset relation. We then **compiled the nonsparse full 32,840-clause input plus the complete first addition** in 3m13s, establishing the exact global-formula implication directly. Its formula data is generated literally, preserving every clause and its index; the mapping from archived file bytes to generated literals is deterministic and SHA-identified, not a separately kernel-proved parser-equality theorem. We additionally compiled the first five complete additions on their 1,365 referenced input-clause subset in 1m39s, and two independently compiled linked single-step modules in 54s. All audited `step0`–`step4` proofs have the same three standard axioms. The entire 8,146-addition refutation has not yet been checked.

The checked conclusion:

    'StahlRUP.Archive.step0' depends on axioms: [propext, Classical.choice, Quot.sound]

No custom axiom, `sorryAx`, `native_decide`, or evaluator acceptance is used in these theorem terms. The generated subsets and full input/proof terms are deliberately not committed as giant data files.

## Reproduction

Run from a temporary directory containing the five source files `RUP.lean`, `RUPKernel.lean`, `RUPKernelLocal.lean`, `RUPKernelGenerate.py`, and `convert_drup.cpp`. Set `archive` to the absolute certificate directory, and `LEAN_BIN` to official Lean 4.36's bin directory.

```sh
set -e
export LEAN_PATH="$PWD"
"$LEAN_BIN/lean" -o RUP.olean RUP.lean
"$LEAN_BIN/lean" -o RUPKernel.olean RUPKernel.lean
"$LEAN_BIN/lean" -o RUPKernelLocal.olean RUPKernelLocal.lean
gzip -dc "$archive/n11-e1-pair-hole-inside-10.cnf.gz" > formula.cnf
gzip -dc "$archive/n11-e1-pair-hole-inside-10.drup.gz" > proof.drup
g++ -O3 -std=c++17 convert_drup.cpp -o convert_drup
./convert_drup formula.cnf proof.drup > proof.lrup
sha256sum formula.cnf proof.drup proof.lrup
python3 RUPKernelGenerate.py formula.cnf proof.lrup RUPKernelHint16.lean --steps 1 --sparse --hint-limit 16
"$LEAN_BIN/lean" RUPKernelHint16.lean
python3 RUPKernelGenerate.py formula.cnf proof.lrup RUPKernelConcreteSeparateSmall.lean --steps 1 --sparse --separate
"$LEAN_BIN/lean" RUPKernelConcreteSeparateSmall.lean
# Exact global input; complete first addition.
python3 RUPKernelGenerate.py formula.cnf proof.lrup RUPKernelConcreteSeparate.lean --steps 1 --separate
"$LEAN_BIN/lean" RUPKernelConcreteSeparate.lean
# Five complete additions with exact union of original source clauses.
python3 RUPKernelGenerate.py formula.cnf proof.lrup RUPKernelFive.lean --steps 5 --separate --sparse
"$LEAN_BIN/lean" RUPKernelFive.lean
# Independently compiled linked modules, demonstrated for two additions.
python3 RUPKernelGenerate.py formula.cnf proof.lrup batches --steps 2 --sparse --separate --batch-size 1
(cd batches; export LEAN_PATH=..:$PWD; \
 "$LEAN_BIN/lean" -o RUPKernelInput.olean RUPKernelInput.lean; \
 "$LEAN_BIN/lean" -o RUPKernelBatch00000.olean RUPKernelBatch00000.lean; \
 "$LEAN_BIN/lean" -o RUPKernelBatch00001.olean RUPKernelBatch00001.lean)
```

For continuation, omit `--sparse` to represent the complete exact concrete DIMACS formula. Raise the step limit carefully and use `--batch-size` (with `--separate`) to emit a single shared input and deterministically numbered import-linked proof modules. Compile the input and all batches in sequence; a later step may cite the actual theorem from an earlier batch. Each module and each proof term requires genuine Lean checking. The complete 8,146-addition proof would likely need sustained compute and additional storage optimization. Full refutation is not claimed until the empty-clause theorem compiles and its axiom audit is clean.
