# Ordinary ground n=10, unit demand

Lean 4.36.0 verifies `StahlFour.GroundTen.ground_ten_ordinary : UniformLower 10 1 4` against the actual `StahlFour.lean` vocabulary (blob `934161ed3255a742f71191efe1c86e1d639f3c66`). This excludes a cover of the four-subsets of a ten-point set by three intersecting families, at unit demand. It does not establish all q at n=10, or the full ordinary lower bound for all n.

The 25 listed masks have cardinality four, verified by kernel decision. Disjointness of the bitwise edge relation is also checked by finite kernel decision. A deterministic DSATUR search emits a tree whose every leaf exhibits a particular monochromatic disjoint pair. It normalizes adjacent masks 85 and 170 to colors zero and one, using a separately proved relabeling lemma. The exact certificate has 6,946 nodes including 4,631 rejected-choice leaves. The tree checks all three colors at every branch, and a structurally recursive proof establishes that a checked tree excludes any proper coloring agreeing with the current partial assignment. The tree is a data certificate generated in Python; Lean does not rely on the Python search being correct. The concrete tree is checked with kernel `decide`, not `native_decide`. The bridge uses the positive incidence at every selected vertex to choose an actual indexed family; disjoint vertices cannot choose the same intersecting family.

Replay (from this directory, with Lean 4.36.0):

```sh
lean -o StahlFour.olean StahlFour.lean
LEAN_PATH=. lean -o GroundTen.olean GroundTen.lean
```

The completed compilation reports exactly the three standard axioms `propext`, `Classical.choice`, and `Quot.sound` for `sound`, `certificate_accepted`, `noProper`, and `ground_ten_ordinary`. No custom axioms, no sorry, no native_decide.
