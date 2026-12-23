# Marked losses and higher uniformity — research draft

Public research-draft snapshot of the continuation of Jason Gray's marked-coloring program, 23 December 2026. The source notes and computations are preserved exactly from the pinned research revision. This is an additional draft, not a replacement of the earlier [all-orders size-four manuscript](../stahl-four-all-orders/README.md) or its [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).

[Original continuation guide](stahl-next/README.md) · [Four-subset theorem](stahl-next/four.md) · [Five-subset theorem and frontier](stahl-next/five.md) · [Distance to a cheaper cover](stahl-next/robustness.md) · [Local palette theorem](stahl-next/neighborhoods.md) · [Verification](VERIFICATION.md) · [Source and checksum manifest](SOURCE-BLOBS.tsv)

## 1. Every four-subset fold with arbitrary marked losses

The earlier full affine size-four price is strengthened. For $n\ge8$, $q\ge1$, $0\le r<4$ and arbitrary nonnegative integer point marks $e_i$, write $E=\sum_i e_i$, $b=qn+E-7$, $h(b)=\max(3,12-b)$. Start with demand $4q-r+e(S)$ on four-sets and remove any multiset of at most $h(b)$ incidences, clipping at zero. The minimum palette remains

$$qn-2r+E.$$

Thus the cover survives **three arbitrary incidence losses at every order and fold**, and more at small palette sizes. The new combinatorial reduction and exact integer enumeration do not need the earlier SAT refutations. The [source proof](stahl-next/four.md) gives the cycle and matching reductions, variable tolerance, capacity estimates, dual prices and two-view restoration count. The source includes its exact Python checker and original output.

## 2. Partial size-five progress, not a proof at every order

The [five-subset continuation](stahl-next/five.md) proves, for $10\le n\le19$ and every positive integer $q$,

$$\chi_{5q-3}(KG(n,5))=qn-6.$$

It also obtains the exact affine price with arbitrary nonnegative point marks in this range. This leaves **ten sufficient tests** for the full size-five residue-three statement: orders 20–29, at the folds shown in the original table. The other residue ($r=4$) has its possible first failure narrowed to orders 12–42. The exact arithmetic checker verifies 713 positive price margins. Neither reduction proves the two remaining residues in full.

[Local palettes](stahl-next/neighborhoods.md) in particular prove the base-one affine price on twelve points, $4+\sum_i e_i$, for arbitrary integral point weights supported on at most two points. This eliminates those support patterns even with unbounded marks, but not all marked demands at that order.

## 3. A general distance-to-saving theorem

The [finite-template theorem](stahl-next/robustness.md) describes the minimum arbitrary incidence losses required to save one name at fixed set size $k$ and residue $r$, uniformly over unbounded nonnegative point marks. It reduces the large-order problem to finitely many integer-valued polynomials with bounded weight tests and also gives finite recognition of prescribed loss patterns up to its stated polynomial budget. For residue one it supplies an eventual exact formula; for residue two it proves the sharp leading coefficient $9$ in front of $\binom n{k-3}$. The rank-four residual distance remains open (the draft supplies bounds, not the exact value).

## Verification and status

All four continuation scripts were freshly replayed using the exact source and input data. Both the four-subset and five-subset output logs match the archived outputs byte for byte; all local palette and radius construction checks passed. The four-subset proof and the finite parts of the five-subset proof are computer-assisted. The general written arguments depend on their stated combinatorial lemmas and references, including earlier Stahl/Schrijver, Erdős–Ko–Rado, Hilton–Milner, and the Frankl–Wang, Han–Kohayakawa and Frankl cross-intersection results. The independent audit of the earlier all-orders manuscript does not verify this newer continuation. No new full Lean formalization or independent expert referee assessment is asserted.

All dependency source copies are the same Git blobs as the public all-orders edition; they are included at the original relative paths to make the continuation runnable. See [the dependency guide](stahl-four/README.md) for the full prior package and proof-status boundary.
