# Counting comparison: arithmetic input to Stahl-Four

This note supplies the earlier counting reduction cited in the paper's bibliography. It summarizes the relevant mathematical argument and links exact supporting files; it is not a priority claim or a proof of the remaining tests.

For $KG(n,s)$, write $t=qs-r>0$, $0\le r<s$. The known upper bound is (qn-2r); when $n=2s$ the graph is a matching. Ordinary Kneser chromatic numbers and descent handle $q=1$; the Erdős–Ko–Rado bound handles $r=0$. Let $A=\binom{n-1}{s-1}$ and $D=\binom{n-s-1}{s-1}-1>0$ for $n>2s$, $s\ge3$.

For fixed (s,r) and shortfall $\ell\ge1$, take the least $n$ admitting a coloring with at most $qn-2r-\ell$ symbols at some $q$, then the least such $q$, and pad the palette to that size. Assign centers to star colors, and let $b$ be the number of nonstar classes. The two star-deletion reductions give:

- No element centers $q$ star colors: deleting that point and those colors would give a smaller ground size.
- Consequently the residual nonstar classes cover every $s$-set at least (s-r) times, and $b\ge n-2r$ from the ordinary theorem and descent.
- Some element centers no star color, since deleting one centered color per element would give the same failure at (q-1). Thus $q\le b-n+2r+\ell+1$.

Count incidences and apply Hilton–Milner to every nonstar class:

$$
(qs-r)\binom ns\le(qn-2r-\ell)A-bD,\qquad
b\le U=\left\lfloor\frac{(rn-(2r+\ell)s)A}{sD}\right\rfloor.
$$

The necessary first-failure condition is therefore
$$
P(n)=s(n-2r)D-(rn-(2r+\ell)s)A\le0.
$$

For a surviving $n$, it suffices to test the fold (Qs-r) with $Q=U-n+2r+\ell+1$: add natural colorings to extend any failure at lower $q$. This logical step concerns a simultaneous collection of first-failure tests, not an isolated assertion at a larger $n$.

The integer checker evaluates $P$ on a finite range and uses its Newton expansion at $a$, $P(a+j)=\sum_{i=0}^{s}\binom ji\Delta^iP(a)$, to exclude entire positive infinite tails. For $s=4,r=3,\ell=1,a=33$, the forward differences are (1540,3852,832,88,4), all positive. The old table gives 23 candidate ground sizes 10–32, with 10 already excluded by the theorem of Kincses, Makay, Maróti, Osztényi and Zádori. Thus the original sufficient collection has 22 remaining tests, which the new manuscript reduces to 19. The older comparison gives $Q=4$ at $n=11$, where the test is fold 13 and the expected price 38.

The global remainder-one range through $s=11$ and remainder-two range through $s=6$ already occur in *Some Multiple Chromatic Numbers of Kneser Graphs*, JCMCC 64 (2008), 23–32 ([article](https://combinatorialpress.com/jcmcc-articles/volume-064/some-multiple-chromatic-numbers-of-kneser-graphs/)). Other starting results: [Stahl's upper bound](https://doi.org/10.1016/0095-8956(76)90010-1), [Lovász's theorem](https://doi.org/10.1016/0097-3165(78)90022-5), [Hilton–Milner](https://doi.org/10.1093/qmath/18.1.369), [van den Heuvel and Xu](https://arxiv.org/abs/2407.05730v2), and [the ten-point theorem](https://doi.org/10.1016/j.ejc.2012.10.003).

## Archived exact arithmetic support

```sh
cd counting
python3 stahl_counts.py
```

See [integer output](counting/evidence/stahl-differences.txt), [original sufficient-test list](counting/evidence/stahl-tests.tsv), [Lean lemmas](counting/StahlBounds.lean), and [recorded axiom report](counting/evidence/stahl-bounds.txt). The Lean file imports Mathlib; use Mathlib v4.36.0 and Lean 4.36.0. It checks arithmetic implications from the stated incidence inequality and lower bound on $b$, not those graph-theoretic inputs or the later certificate-based all-fold theorem.
