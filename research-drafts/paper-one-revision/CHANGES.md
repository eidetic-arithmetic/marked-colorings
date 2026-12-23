# Changes in this edition of Paper I

This edition extends *Superexponential denominators of fractional chromatic numbers*. Every theorem of the previous edition, A through T, keeps its statement and its number, and so does every numbered lemma, proposition, and corollary. The paper grows from 117 to 191 numbered statements.

## What moved

- Subsection 1.18, the guide to the proofs, is now 1.30.
- Figures 1–9 are now Figures 2–10. The new Figure 1 illustrates Corollary 1.1.
- Section 25, formal verification and questions, is now Section 41. New Sections 25–40 come before it.

## New results

Twenty-two new lettered theorems, each stated in the introduction and proved in Sections 25–40.

**Treewidth three.**

- **U.** For every $t\ge1$ and $N\ge20t+14$, adding one edge to a 2-connected planar graph of treewidth exactly three and maximum degree at most nine can raise the fractional chromatic number from $8/3$ to $P/Q$ with $Q=18\cdot2^t-14$. The minimum palette sizes are $\lceil 8k/3\rceil$ and $\lceil Pk/Q\rceil$ at every fold $k$. At treewidth two the denominator is at most $(N-1)/2$, so treewidth three is exactly where exponential denominators begin.

**Width three at price 8/3.** All of these hold on 2-connected planar graphs of treewidth exactly three.

- **V.** Prescribes the price in $[8/3,\,355/133]$ together with the overlap of two marked vertices.
- **W.** Realizes any rational interval of optimal overlaps and every named extension at every scale, with any further list of independent tests.
- **W′.** Classifies the possible sets of tight folds: exactly $3S$ for a nonzero additive submonoid $S$ of $\mathbb N$, compatible with the interval, at logarithmic cost.
- **X.** The minimum order for realizing a rational interval is $\Theta_w(1+\log d)$ at fixed width $w\ge3$, and any graph's interval converts to width three in $O(N\log(N+1))$ vertices, which is sharp.
- **Y.** Classifies the pairs of first tight fold and least eventual shift that go with a given interval.
- **Z.** Bounds how long the price sequence can take to become periodic at bounded width, and shows that the delay can be exponential at width three.
- **W″ and Corollary 1.1.** Classifies the whole table of overlap counts on two marks: exactly the nonzero finitely generated additive submonoids of $\{(m,z):0\le z\le3m\}$.
- **AA, AB, AC.** Sharp worst-case costs $\Theta_w(r(1+\log(M/r)))$ for $r$ tight-fold generators of size at most $M$, and $\Theta_w(r(1+\log(M^2/r)))$ for $r$ pairs. A rectangle of $3L^2$ independent yes-or-no answers costs $\Theta(L^2)$ vertices.

**Logarithmic girth and bounded degree.**

- **AD.** Replaces a specified set of vertices so as to raise the girth, while keeping every spanning subgraph's colorings, prices, and joint laws.
- **AE.** At base three, bounded degree, and girth $\ge\lfloor\log_{90898^4}N\rfloor$, one edge gives $\log q\ge N\log N/24{,}000{,}000$ for the denominator, with maximum degree at most $90{,}899$, for every $N\ge(12{,}000{,}000)^2$. This answers the question in the previous edition about bounded degree and girth tending to infinity.
- **AF.** The same with degree at most $90{,}901$ and $240{,}000{,}000\log q\ge N\log N$ for $N\ge(120{,}000{,}000)^2$, where in addition the minimum palette sizes of the two graphs agree at every fold below $q$ and first differ at $q$.
- **AG.** Two disjoint edges that preserve every minimum price separately, while together they change the price at a single fold $q$ only, with $\log q\ge N\log N/120{,}000{,}000$.
- **AH.** Prescribes the scale and the exceptional fold, at the optimal order.
- **AI, AJ.** Many marked pairs at once, and every diagram of count monoids, at logarithmic girth.
- **AK, AL.** Which tight folds a matching of edges can remove. One fold $q$ can be isolated on a matching of any size at sharp cost $\Theta(j+D(q))$, with a common first tight fold $d$ exactly when $0<d<q$ and $d\nmid q$.

**Every denominator at bounded width.**

- **AM.** For every $q\ge1$, a 2-connected planar graph of treewidth three and maximum degree five on $4+14\lfloor\log_2q\rfloor$ vertices, or of treewidth four and degree four on $4+21\lfloor\log_2 q\rfloor$, where one edge raises the fractional chromatic number from $3$ to $3+1/q$, with an exact test for every pair of named lists.
- **AN.** One plane graph on $9+56h$ vertices whose matching of $10h+1$ optional edges selects every $q$ from $1$ to $21\cdot2^h-19$.

## New in the introduction

- **Table 1** lists, for each construction, the base, the graph class, the maximum degree, the girth, and the resulting lower bound for the denominator, with the explicit constants of A, AE, and AF. The text after it separates AE, AF, and AG, which keep the same degree and girth but answer different questions.
- The paragraph before Theorem U gives the width-two formula $\chi_k=2k+\lceil k/r\rceil$ beside the two width-three formulas.

## Corrections and credit

- **Bonamy, Hylasová, Kaiser, and Sereni** are now credited with $\limsup_N \mathrm{sd}(N)^{1/N}\ge\sqrt2$, which is what their paper proves. The previous edition attributed the stronger bound $\mathrm{sd}(N)\ge2^{N/2}$ to them. No proof in the paper used that sentence.
- **Theorem 16.1** on whole palettes now notes that it can also be derived from the Erdős–Ko–Rado theorem, the bound of Hilton and Milner, and two papers of Zhang. The paper still gives its own direct proof. Three references are added.
- The question on bounded degree and growing girth is removed, since Theorem AE answers it. Two new questions ask about the least degree in AE and AL and about bounded-width minima.

## Lean library

- The library grows from 630 to 1,981 modules, and the axiom receipt from about 2,600 to 8,288 declarations, still using only `propext`, `Classical.choice`, and `Quot.sound`. The proof map links all 191 numbered statements to 1,995 entries.
- The library also contains declarations that no statement of this paper uses.
- `Excess.extract` and `LPBasis.exists_denominator_prod` keep their names and statements. They are now derived from the more general `Excess.extract_by` and `LPBasis.optimal_denominator_prod`.
