# All 57 size-four Stahl pair-price arithmetic margins: closed kernel certificate

## Scope

This extends the previous eight-row formal checkpoint in the existing
`PairPrices.lean`, which is unchanged (Git blob
`43e221de5ab851c8c0c18de88adb0dd197c8d8c5`). All 57 entries in its actual
`StahlPrices.rows` list now have checked Lean theorem terms, not merely
an evaluator report. The final three exact statements in `PriceKernel.lean` are:

```lean
theorem all_margins_kernel : rows.all verifies = true
theorem all_margins_exact (r : Row) (hr : r ∈ rows) :
    0 < r.margin ∧ (sides r).1 = (sides r).2 + r.margin
theorem all_margins_positive_gap (r : Row) (hr : r ∈ rows) :
    (sides r).2 < (sides r).1
```

The declaration-level audit of every row and these headline lemmas reports
only standard Lean axiom dependencies `propext`, `Classical.choice`, and
`Quot.sound` (some declarations have no axiom dependencies). There is no
`native_decide`, compiler-trust axiom, custom axiom, or sorry in this
certificate. Its computed equalities use ordinary kernel `decide`.

## Proof structure

- `PriceKernelBase.lean` proves a general fold/min splitting theorem that
  exactly rewrites the existing `floorPrice` into smaller independent
  partition branches, with the **same** original ceiling. No numeric
  assumption or alternative definition is inserted.
- `PriceKernelFloors01.lean`–`PriceKernelFloors08.lean` certify all 44 distinct
  (partition order, price) combinations in the 57-row table. For the largest
  order 30 there are 5,604 partitions, with at most 638 profiles per first-part
  branch. The eight compilation groups total 42,571 profile evaluations
  counting each distinct order-price pair once. The grouping limits
  elaboration/reduction size. Very small floors are checked directly;
  larger ones use the proved splitting theorem, checked branch values, and
  exact minimum arithmetic. None of these numbers is used as an assumption.
- `PriceKernelRowBase.lean` proves the symbolic equivalence from an exact
  certified floor to the unchanged original `verifies` predicate.
  `PriceKernel.lean` proves every actual row, identifies their conjunction
  with `rows.all verifies`, and extracts the exact strict gap over Naturals.
- `PriceKernelPartitions.lean` gives the full soundness and completeness of
  the original recursive enumeration for positive nonincreasing parts,
  including the automatic fuel and cap bounds.
- `PriceKernelMinimum.lean` characterizes the original finite minimum,
  including the original seed, and proves the lower bound for every ordinary
  nonincreasing positive integer partition.
- `PriceKernelPairBalance.lean` proves the affine two-part price identity,
  merge and balance inequalities by the sign of the coefficient, invariance
  of the accumulated profile under permutations, and the unit-balancing step.
- `PriceKernelUnsorted.lean` uses verified sorting/permutation to show the
  floor bound holds for every positive integer partition in any order.

## Reproduction and limitations

The exact file `PairPrices.lean` and all 15 added Lean source modules were
compiled independently using Lean **4.36.0**, release commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The recorded numeric batch run
completed with exit zero. The general-module axiom output was replayed
separately. Their actual compiler output is in `PriceKernelAudit.log`.

Run `sh PriceKernelReplay.sh` from this directory with the pinned Lean
toolchain, or pass `LEAN=/absolute/path/to/lean sh PriceKernelReplay.sh`.
The script compiles in a separate temporary directory to avoid relying on
old .olean files and uses a serial group order. The recorded run needed only
Std; no Mathlib installation is required.

These lemmas finish the 57 concrete pair-price numerical margins and
partition-enumeration completeness. The two-part affine identity and
merge/balance prove the numerical part of partition symmetrization; they do
not prove graph-level cloning from arbitrary pair graphs to partition
profiles, nor the structural hypotheses connecting the price table to all
genuine marked Kneser covers. The full Stahl combinatorial theorem, all
remaining graph-to-CNF semantic instances and concrete trace kernel terms
are separate obligations, not certified by these arithmetic lemmas alone.
