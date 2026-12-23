# Independent verification — size-four Stahl research draft

This is a separate ongoing mathematical and Lean verification, not a certificate of the all-orders theorem.

- [Structural audit and concrete execution scope](AUDIT.md)
- [Fresh complete original 15-component replay receipt](independent-replay-receipt.json)
- [Native Lean trace checkpoint](native-replay-checkpoint.log)
- [Marked covers, padding, equivalence and normalized residual](StahlFour.lean)
- [Kernel-proved LRUP checker](RUP.lean), [untrusted converter](convert_drup.cpp), [replay script](replay_all.sh)

Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) compiled both Lean files without sorries or nonstandard axioms. The graph interface uses Boolean membership masks on Fin n with exactly four true points, intersecting-family palettes, arbitrary marked demand, and complete-star classes. The formal statements prove the marked/uniform lower-bound equivalence with n≥8, and incidence and palette normalization for already separated full stars. The independent executable LRUP checker has a proved soundness theorem, and the concrete archived unmarked-vertex/one-mark refutation was accepted by that checker. The complete original 26 RUP certificates and all exact arithmetic checks were also independently rerun in their existing non-Lean verifier. The concrete results of the new Lean checker are native execution, not kernel checks of every giant trace as a proof term. The actual graph encoding, minimality argument and remaining all-orders structural proof still require formalization.

```sh
lean StahlFour.lean
lean RUP.lean
export LEAN_BIN=/path/to/lean-4.36.0/bin
bash replay_all.sh ../certificates
```
