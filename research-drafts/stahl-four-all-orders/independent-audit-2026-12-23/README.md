# Independent verification — size-four Stahl research draft

**Substantial independent verification completed; full all-orders Lean theorem remains open.**

**Latest:** [Sixth combined formalization checkpoint](CONTINUATION.md), with actual Hilton–Milner structure/capacities, graph cloning and price charging, ten-point all-fold lower bound conditional on classical extremal theorems, and the first concrete kernel RUP step. The earlier 57 kernel-proved margins and all 26 exact graph/orbit bridges remain checked. The all-orders lower bound and complete strict kernel SAT proof remain open. The summary below describes the initial checkpoint.

- [Structural audit and verified scope](AUDIT.md)
- [Fresh complete original 15-component replay receipt](independent-replay-receipt.json)
- [Full native replay of all 26 explicit-hint traces, with SHA256s](native-replay-all.log)
- [Integrated Lean build and exact one-mark formula comparison](formal-bridge.log)
- [Detailed remaining proof obligations and handoff](OBLIGATIONS.md)

## Checked formal code

- [Marked covers, padding, equivalence and normalized residual](StahlFour.lean)
- [Star separation and smaller-fold deletion](StarSeparation.lean)
- [Kernel-proved LRUP checker](RUP.lean), [untrusted converter](convert_drup.cpp), [native replay script](replay_all.sh)
- [Actual graph-cover → exact-cardinality anchored CNF bridge](CNFBridge.lean) and the [concrete eleven-point one-mark encoding](OneMark.lean)
- [Independent integer pair-price arithmetic](PairPrices.lean)
- [Independent small-graph stress tests](check_structural_small.py)

Lean **4.36.0** (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) compiled the integrated package. The graph interface uses actual Boolean four-set membership masks, intersecting-family palettes, arbitrary marked demand, and complete-star classes. No audited theorem uses a nonstandard axiom or `sorryAx`; the full eight-margin theorem uses no axioms.

The fresh original verifier passed all 15 components. In addition, the kernel-proved sound indexed LRUP algorithm independently accepted all 26 original concrete proof traces, a total of 331,050 additions and 896,714 input clauses. The Lean-generated one-mark CNF exactly matches the archived 32,988-clause input; its theorem `no_one_mark_five_cover` takes the explicit concrete acceptance premise `checkProof cnf proof = true`. That premise was verified by native execution, not by kernel normalization of the entire 43 MB hint stream. The remaining concrete semantic instantiations, ground-size minimality lemma, general structural/core arguments and cited classical results still need theorem-level formalization. Neither the full all-orders theorem nor each concrete certificate has yet been proved as a closed kernel term.

## Reproduction

```sh
export LEAN_BIN=/path/to/lean-4.36.0/bin
bash verify_bridge.sh ../certificates
bash replay_all.sh ../certificates
python3 check_structural_small.py
```

The native checker regenerates the explicit hints from the archived DRUP proofs, verifies the original checksums, and rejects invalid proof steps. Generated binary and hint files are not part of this research draft.
