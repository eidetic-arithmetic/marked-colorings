# Architecture of Walls, Campaign 02 — Stahl variance and folded-cube collisions

**Authors: Jason Gray and Nick Etz**  
*Mathematical investigation, formal derivations and Python checks assisted by Gemini Neon Lead and Flash research scouts, building on the December 2026 archive developed with Astra/OpenAI, Claude and Gemini.*

**Research draft, 27 December 2026 UTC.** Standalone editorial excerpt of mathematical Front A from the 27 December campaign report, source pin `b71a940e35119edcd0ad578a45dc7c83e4923d1b`; original campaign checkpoint `148d700d1567910ae909a82b4f6588a0c7903ba8`. The unrelated Front B is not included. The finite Δ₄ Parseval identity is the gauge-cancellation formula underlying the excerpt; its direct definition and covariance derivation appear in the calculation below.

**Scope and correction.** The spectral percentages refer to the tested examples, not a universal bound on all colorings. The 58,800 balanced six-hole sets are shown realizable as folded-cube matchings; the report gives examples attaining minimum price at caps three and nine, not realizability of every hole set at every cap. Neither the single-matching Walsh invariant nor the global triangle norm alone closes the targeted wall. The separate [later marked-deficit manuscript](../stahl-next/stahl-next/Thirteen-Deficits.md) now proves the unconditional 58 result with additional sign-realizability constraints. The [ordinary 82 bound](../stahl-next/stahl-next/Eighty-Two.md) remains the unrestricted one. The source script uses floating-point comparisons for its finite spectral examples and exact discrete enumeration for the balanced-hole test; those source-reported checks are not an independently replayed formal proof.

## Reproduce

Run `python3 -B stahl_delta4_attack.py` with NumPy available. The checker is a standalone copy with only the original internal contextual path comments/command removed; executable statements are unchanged. Exact hashes and the excerpt boundary are documented in [SOURCE-EXCERPT.tsv](SOURCE-EXCERPT.tsv). Mathematical prerequisite notation is in the existing [matching proof collection](../stahl-next/stahl-next/Simultaneous-Pairings.md), [matching counts](../stahl-next/stahl-next/Matching-52.md), and [thirteen deficit structure](../stahl-next/stahl-next/Thirteen-Structure.md).

## Front A: 12-Point Stahl & Marked Coloring Deficits (`stahl-next/`)

### A.1 Theorem A1 — Exact Global $\Delta_4$-Parseval & Johnson-Scheme Variance Theorem on $KG(12,5)$

**Setup (`Matching-52.md`, `Thirteen-Cover.md`).** Let $D : \binom{[12]}{5} \to \mathbb{R}$ be any (even signed) real-weighted multiset of 5-sets on $[12]$ of total weight $L = \sum_S D(S)$, point degrees $d_i = \sum_{S \ni i} D(S)$ ($\sum_i d_i = 5L$), pair-inclusion matrix $C = (c_{ij}) \in \mathrm{Sym}_0(\mathbb{R}^{12})$, first-edge conditional matrix
$$T_{ij} := L + 2(d_i + d_j) - 5 c_{ij} \in \mathrm{Sym}_0(\mathbb{R}^{12}),$$
second-edge conditional count $B_{e,f} = T_e + T_f + D_{e \cup f}$ for disjoint edges $e, f$, and matching retention count $R(M) = \sum_{S \text{ retains } M} D(S)$ over the $11!! = 10{,}395$ perfect matchings $M \in \mathcal{M}_{12}$ of $K_{12}$. Let $\Delta_4 : \mathrm{Sym}_0(\mathbb{R}^{12}) \to \mathbb{R}^{3\binom{12}{4}}$ be the four-charge operator of Bridge Theorem B ($n = 12 \implies c_{12} = 11 \cdot 10 = 110$, $\dim G_{12} = 12$, $\dim G_{12}^\perp = \dim V_{(10,2)} = 54$).

**Theorem A1.** *For every $D \in \mathbb{R}^{\binom{[12]}{5}}$:*
1. *(Exact Gauge Cancellation of $T$ and $B$).* The additive shift $T + 5C = \bigl(L + 2(d_i + d_j)\bigr)_{i \neq j}$ lies identically in $G_{12} = \ker(\Delta_4)$. Consequently,
   $$\Delta_4 T = -5\,\Delta_4 C, \qquad T_\perp = -5\,C_\perp,$$
   and on every 4-set $U = \{a,b,c,d\} \in \binom{[12]}{4}$ and every pair of complementary matchings $(ab,cd), (ac,bd)$ of $U$, the 4-set term $D_U$ cancels identically:
   $$B_{ab,cd} - B_{ac,bd} = (T_{ab} + T_{cd}) - (T_{ac} + T_{bd}) = (\Delta_4 T)_{U,\,(ab,cd \mid ac,bd)} = -5\,(\Delta_4 C)_{U,\,(ab,cd \mid ac,bd)}.$$
2. *(Exact $S_{12}$-Orthogonal Decomposition of $R(M)$).* Under the uniform measure on $\mathcal{M}_{12}$,
   $$R(M) = \frac{8}{33} L + R_{(10,2)}(M) + R_{(8,4)}(M), \qquad R_{(10,2)}(M) := \frac{4}{35}\sum_{e \in M} (T_\perp)_e = -\frac{4}{7}\sum_{e \in M} (C_\perp)_e,$$
   where the three summands are pairwise orthogonal in $L^2(\mathcal{M}_{12})$ (lying in the $S_{12}$-irreducibles $V_{(12)}$, $V_{(10,2)}$, and $V_{(8,4)}$ respectively; $V_{(11,1)}, V_{(9,3)}, V_{(7,5)} \subseteq \ker R$).
3. *(Exact $\Delta_4$-Parseval Variance Law).*
   $$\operatorname{Var}_M\bigl(R(M)\bigr) = \frac{16}{53361}\|\Delta_4 C\|_2^2 + \operatorname{Var}_M\bigl(R_{(8,4)}\bigr) = \frac{16}{1334025}\|\Delta_4 T\|_2^2 + \operatorname{Var}_M\bigl(R_{(8,4)}\bigr),$$
   where $53361 = 9 \cdot 49 \cdot 121$ and $1334025 = 25 \cdot 53361$. For any single 5-set $S$, $\|C(\{S\})_\perp\|_{\mathrm{edge}}^2 = \frac{42}{11}$ and $\|\Delta_4 C(\{S\})\|_2^2 = 420$ uniformly.

**Proof.**
**(1)** Setting $\phi_i := 2d_i + L/2$ gives $(T + 5C)_{ij} = \phi_i + \phi_j \in G_{12} = \ker(\Delta_4)$ by Bridge Theorem B(1). Since $B_{e,f} = T_e + T_f + D_{e\cup f}$ (`Matching-52.md` eq. (2)) with $D_U$ depending only on the unordered 4-set $U = e \cup f$, subtracting two splittings cancels $D_U$ identically.

**(2) & (3)** The Johnson scheme decomposes as $\mathbb{R}^{\binom{[12]}{5}} \cong \bigoplus_{k=0}^5 V_{(12-k, k)}$, while the Gelfand pair $(S_{12}, B_6)$ decomposes $\mathbb{R}^{\mathcal{M}_{12}}$ exclusively into even partitions $\bigoplus_{\lambda \vdash 12\text{ even}} V_\lambda$. Their common irreducibles are precisely $V_{(12)}, V_{(10,2)}, V_{(8,4)}$. On $V_{(10,2)} = G_{12}^\perp$, any $X \in G_{12}^\perp$ has zero row sums ($\sum_{j \neq i} X_{ij} = 0$) and zero total sum, so for fixed $e = \{i,j\}$,
$$\sum_{f \cap e = \varnothing} X_f = \sum_f X_f - \sum_{k \neq i} X_{ik} - \sum_{k \neq j} X_{jk} + X_{ij} = X_e.$$
Since $\mathbb{P}(e \in M) = \frac{1}{11}$ and $\mathbb{P}(e, f \in M) = \frac{1}{99}$ for disjoint $e, f$,
$$\mathbb{E}_M\Bigl[\Bigl(\sum_{e \in M} X_e\Bigr)^2\Bigr] = \frac{1}{11}\|X\|_{\mathrm{edge}}^2 + \frac{1}{99}\sum_e X_e^2 = \frac{10}{99}\|X\|_{\mathrm{edge}}^2.$$
By `Matching-52.md`, $\mathbb{E}_M[R(M) \mid e \in M] = \frac{8}{63} T_e$. Writing $R_{(10,2)}(M) = \mu \sum_{e \in M} (T_\perp)_e$ and taking the $L^2(\mathcal{M}_{12})$ inner product with $\sum_{e \in M} X_e$ ($X \in G_{12}^\perp$) gives
$$\mu \cdot \frac{10}{99}\langle X, T_\perp\rangle_{\mathrm{edge}} = \sum_e X_e \cdot \frac{1}{11}\cdot \frac{8}{63} T_e = \frac{8}{693}\langle X, T_\perp\rangle_{\mathrm{edge}} \implies \mu = \frac{8 \cdot 99}{10 \cdot 693} = \frac{4}{35}.$$
Substituting $T_\perp = -5 C_\perp$ yields $R_{(10,2)}(M) = -\frac{4}{7}\sum_{e \in M}(C_\perp)_e$, and Bridge Theorem B(2) ($\|\Delta_4 C\|_2^2 = 110\|C_\perp\|_{\mathrm{edge}}^2$) gives
$$\operatorname{Var}_M\bigl(R_{(10,2)}\bigr) = \frac{16}{49}\cdot \frac{10}{99}\|C_\perp\|_{\mathrm{edge}}^2 = \frac{160}{4851}\cdot\frac{1}{110}\|\Delta_4 C\|_2^2 = \frac{16}{53361}\|\Delta_4 C\|_2^2.$$
For a single 5-set $S$, $\Phi^T \Phi = 10 I_{12} + J_{12}$ has inverse $\frac{1}{10}(I_{12} - \frac{1}{22}J_{12})$, and $(\Phi^T C)_i = 4\cdot \mathbf{1}_{i \in S}$, so $\|\Pi_{G_{12}} C\|_{\mathrm{edge}}^2 = \frac{68}{11}$, hence $\|C_\perp\|_{\mathrm{edge}}^2 = 10 - \frac{68}{11} = \frac{42}{11}$ and $\|\Delta_4 C\|_2^2 = 110 \cdot \frac{42}{11} = 420$. $\square$

#### Machine-Verified Spectral Table across Extremal 12-Point Families (`stahl_delta4_attack.py` Part 1)

| Family (12-point 5-sets) | $L$ | $[\min R, \max R]$ | $\|\Delta_4 C\|_2^2$ | $\operatorname{Var}(R)$ | $\operatorname{Var}_{10,2}(R)$ | $\operatorname{Var}_{8,4}(R)$ | $\% V_{(10,2)}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Witt-66` (16-cover, `Witt-Period.md`) | 66 | $[16, 16]$ | $0.0$ | $0.0000$ | $0.0000$ | $0.0000$ | $0.0\%$ |
| `Cycle-52` (sharp 12-cover, `Cycle-Cover.md`) | 52 | $[12, 16]$ | $1{,}140.0$ | $2.0569$ | $0.3418$ | $1.7151$ | $16.6\%$ |
| `OddSplit-90` (sharp 3-coloring, `Odd-Split.md`) | 90 | $[16, 40]$ | $73{,}620.0$ | $24.7462$ | $22.0745$ | $2.6716$ | $89.2\%$ |
| `421` shape 7 ($H=\{15,23\}, J=\{3\}$, forced core) | 64 | $[6, 36]$ | $70{,}584.0$ | $23.0376$ | $21.1642$ | $1.8734$ | $91.9\%$ |
| `421` shape 8 ($H=\{15\}, J=\{3,5\}$, forced core) | 54 | $[0, 23]$ | $57{,}664.0$ | $19.4552$ | $17.2902$ | $2.1650$ | $88.9\%$ |
| `421` shape 9 ($H=\{15\}, J=\{3,6,12\}$, forced core) | 63 | $[0, 25]$ | $64{,}016.0$ | $21.8041$ | $19.1948$ | $2.6093$ | $88.0\%$ |
| `331` shape 10 ($H=\{13,14\}, J=\{7\}$, forced core) | 68 | $[6, 32]$ | $63{,}192.0$ | $21.4861$ | $18.9478$ | $2.5384$ | $88.2\%$ |
| `511` isolated forced core | 26 | $[0, 13]$ | $44{,}120.0$ | $13.5590$ | $13.2291$ | $0.3298$ | $97.6\%$ |

**Structural Insight for `82 -> 90`:** Abstract matching covers hide their variance inside $V_{(8,4)}$ (`Cycle-52`: $83.4\%$ in $V_{(8,4)}$; `Witt-66`: identically zero), whereas the listed 3-coloring miss-set examples—including all four surviving nonsingleton cores of `Opposite-Swaps.md`—concentrate **$88\%$–$92\%$** of its retention variance inside the $\Delta_4$-visible channel $V_{(10,2)}$. Indeed, the 64 forced misses of `421` shape 7 already carry **$95.9\%$** of `OddSplit-90`'s entire $\Delta_4$ energy ($70{,}584$ vs $73{,}620$). However, by the single-site norm $\|C(\{S\})_\perp\|_{\mathrm{edge}} = \sqrt{42/11} \approx 1.954$, the $r_{\max} = 89 - L_{\text{forced}} \in [21, 35]$ remaining unforced misses have triangle-inequality budget $r_{\max}\sqrt{42/11} \in [41.03, 68.39] > \|C_{\text{forced},\perp}\|_{\mathrm{edge}} \in [22.90, 25.33]$; hence a pure global $\Delta_4$-norm triangle inequality cannot by itself push `82 -> >82` without incorporating the disjointness/coloring exclusions on the forced colored sites.

---

### A.2 Theorem A2 — Complete $\mathbb{F}_2^5$ Walsh Duality, Folded-Cube Collision Law, and Honest Kill-Test of Blueprint 9 (`57 -> 58`)

**Setup (`Simultaneous-Pairings.md`, `Twelve-At-57.md`).** Fix a tight matching $M = \{(2i, 2i+1)\}_{i=0}^5$ retaining a multiset $F$ of $m$ five-sets (at $L=57$, $m=13$, maximum omission $k = \max_i k_i \le 9$, and signed-price budget $P(F) + 6E \le 81$ where $P(F) = 3W(F) + S(F)$). Each retained site $(e, x)$ omits coordinate $e \in \{0,\dots,5\}$ and selects signs $x \in \mathbb{F}_2^6$ with bit $e$ cleared, corresponding to the edge $\{x, x \oplus 2^e\}$ of the 6-cube $Q_6$. Under antipodal folding $\mathbb{F}_2^5 \cong \mathbb{F}_2^6 / \{\mathbf{1}\}$ (32 vertices, 96 edges of the folded 6-cube $\square_6$), let $a(\bar y) := d_F(y) + d_F(\bar y) \in \mathbb{Z}_{\ge 0}$ be the folded vertex degree of $F$ ($\sum_{\bar y \in \mathbb{F}_2^5} a(\bar y) = 2m$), and define the **folded-cube collision excess**
$$\kappa(F) := \frac{1}{2}\sum_{\bar y \in \mathbb{F}_2^5} a(\bar y)\bigl(a(\bar y) - 1\bigr) \in \mathbb{Z}_{\ge 0}.$$

**Theorem A2 (Complete $\mathbb{F}_2^5$ Walsh Duality & Extremal Kernel at $m=13$, $P \le 81$).**
1. *(Exact Bridge Theorem B Link on the 15 Coordinate-Pair 4-Sets).* On the 15 four-sets $U_{ij} = \{2i, 2i+1, 2j, 2j+1\}$ ($0 \le i < j \le 5$), the 12-point operator $\Delta_4$ applied to the pair-inclusion matrix $C(F)$ extracts $w_{ij}$ identically:
   $$(\Delta_4 C(F))_{U_{ij}} = \left(w_{ij},\; \frac{m - k_i - k_j + w_{ij}}{2},\; \frac{m - k_i - k_j - w_{ij}}{2}\right),$$
   yielding $110\,\|C(F)_\perp\|_{\mathrm{edge}}^2 = \|\Delta_4 C(F)\|_2^2 \ge \sum_{0 \le i < j \le 5}\bigl(\frac{3}{2}w_{ij}^2 + \frac{1}{2}(m-k_i-k_j)^2\bigr)$.
2. *(Complete $\mathbb{F}_2^5$ Walsh Transform & Exact Parseval Collision Law).* The dual group of $\mathbb{F}_2^5 = \mathbb{F}_2^6/\{\mathbf{1}\}$ is the 32-element group of even-weight masks $\{S \subseteq [6] : |S| \text{ even}\}$. The complete Walsh transform of $a : \mathbb{F}_2^5 \to \mathbb{Z}_{\ge 0}$ is **identically**:
   $$\hat a(0) = 2m, \qquad \hat a(p) = 2w_p\ (|p|=2), \qquad \hat a(63 \oplus p) = 2q_p\ (|p|=2), \qquad \hat a(63) = 0.$$
   In particular, $(w, q)$ and $P(F) = 3W(F) + S(F)$ depend **only** on $a(\bar y)$ (invariant under all alternating-cycle re-matchings in $\square_6$), and satisfy the exact Parseval collision law:
   $$\|w\|_2^2 + \|q\|_2^2 \;=\; m(16 - m) + 16\,\kappa(F) \;\ge\; m(16 - m).$$
   Equality ($\kappa(F) = 0$) holds if and only if $F$ projects to an $m$-edge matching in $\square_6$ (leaving $32 - 2m$ uncovered vertices $U$, balanced with $16-m$ even and $16-m$ odd vertices).
3. *(Exact Exhaustive Classification of the $\kappa = 0$ Kernel at $m=13$ — Falsifying Blueprint 9's Local $P>81$ Prediction).* For $m=13$, every one of the $58{,}800$ balanced 6-hole sets $U \subset \mathbb{F}_2^5$ containing $0$ ($105$ even pairs $\times 560$ odd triples) has $\|w\|_2^2 + \|q\|_2^2 = 39$, is **realizable as a 13-edge matching in $\square_6$**, and satisfies:
   $$51 \;\le\; P(F) \;\le\; 81 \qquad \text{(100.0\% of all } 58{,}800 \text{ configurations satisfy } P \le 81\text{!)}.$$
   The global minimum $P = 51$ ($W=12, S=15$, attained 60 times, e.g. $U = \{0,2,3,4,5,7\}$) is realized explicitly with both omission profile $(9,1,1,0,2,0)$ ($k=9$) and balanced omission profile $(3,3,1,2,2,2)$ ($k=3$). The global maximum over $\kappa=0$ is **literally $P = 81$** ($W=18, S=27$, attained $10{,}080$ times).
4. *(Universal Linear Bound & Analytic Collision Cap).* For every $F$, $\sigma_G \ge \frac{1}{3}(|q_{e_1}|+|q_{e_2}|+|q_{e_3}|)$ on each of the 15 matchings $G$ of $K_6$, whence summing over $G$ (each edge appears in 3 matchings) gives
   $$S(F) \ge \|q\|_1, \qquad P(F) \ge 3\|w\|_1 + \|q\|_1.$$
   Combined with $W \ge 6$ (parity, $\ge 6$ odd entries), $|w_e|, |q_e| \le 13$, and $\sum |q_e| \le 65$, every $m=13$ multiset satisfying $P(F) \le 81$ obeys $\|w\|_2^2 + \|q\|_2^2 \le 803$ and therefore **folded-cube collision cap $\kappa(F) \le 47$**.

**Proof.**
**(1)** For $F$ retained by $M$, $c_{2i, 2i+1} = 0$ for all $i$. On $U_{ij} = \{2i, 2i+1, 2j, 2j+1\}$, the three pairing sums are $s_1 = 0$, $s_2 = c_{2i,2j} + c_{2i+1,2j+1}$, $s_3 = c_{2i,2j+1} + c_{2i+1,2j}$, with $s_2 - s_3 = w_{ij}$ and $s_2 + s_3 = m - k_i - k_j$. Summing $(s_2-s_3)^2 + s_2^2 + s_3^2 = \frac{3}{2}w_{ij}^2 + \frac{1}{2}(m-k_i-k_j)^2$ over the 15 pairs gives the lower bound on $\|\Delta_4 C(F)\|_2^2 = 110\|C(F)_\perp\|_{\mathrm{edge}}^2$.

**(2)** For a single site $(e, x)$ with folded endpoints $\bar y_1, \bar y_2 \in \mathbb{F}_2^5$ ($\bar y_2 = \bar y_1 \oplus 2^e$), an even-weight character $\chi_S$ satisfies $\chi_S(\bar y_1) + \chi_S(\bar y_2) = (1 + (-1)^{|S \cap \{e\}|})\chi_S(x)$, which equals $2\chi_S(x)$ if $e \notin S$ and $0$ if $e \in S$. Comparing with `Simultaneous-Pairings.md` (`mixed_lists.py` lines 13–17) yields $\hat a(p) = 2w_p$ ($|p|=2$), $\hat a(63 \oplus p) = 2q_p$ ($|p|=2$), and $\hat a(63) = 0$ (since $e \in [6]$ always). By Parseval on $\mathbb{F}_2^5$:
$$4m^2 + 4\|w\|_2^2 + 4\|q\|_2^2 = \sum_{S \text{ even}} \hat a(S)^2 = 32\sum_{\bar y \in \mathbb{F}_2^5} a(\bar y)^2 = 32\bigl(2m + 2\kappa(F)\bigr),$$
and dividing by $4$ gives $\|w\|_2^2 + \|q\|_2^2 = 16m - m^2 + 16\kappa(F)$.

**(3)** Verified exhaustively over all $58{,}800$ balanced 6-hole sets $U \ni 0$ in `stahl_delta4_attack.py` Part 2, with bipartite augmenting-path matching confirming $58{,}800 / 58{,}800$ realizable in $\square_6$. Notably, the 20 rigid mixed lists of `Fifty-Seven.md` ($m=12, P=60$) also satisfy $\kappa(F) = 0$ ($\|w\|_2^2+\|q\|_2^2 = 48$).

**(4)** For any $(a,b,d) \in \mathbb{R}^3$, choosing two signs to match $-\operatorname{sgn}$ and letting the third be their product gives $\sigma_G \ge |a|+|b|-|d|$, and averaging the 3 cyclic permutations gives $3\sigma_G \ge |a|+|b|+|d|$. Summing over the 15 matchings of $K_6$ yields $S \ge \|q\|_1$. Maximizing $\|w\|_2^2 + \|q\|_2^2$ under $3\|w\|_1 + \|q\|_1 \le 81$, $|w_e|,|q_e|\le 13$, $W \in \{6,8,\dots,22\}$ with $\ge 6$ odd entries yields maximum $803$ (at $W=6, \|q\|_1 \le 63$), forcing $\kappa(F) \le \lfloor(803-39)/16\rfloor = 47$. $\square$

**Honest Consequence for `57 -> 58`:** Because the entire $\kappa=0$ folded-cube matching stratum (all $58{,}800$ balanced 6-hole types realizable as matchings; examples attain minimum price at caps 3 and 9) satisfies $51 \le P(F) \le 81$, **no single-matching inequality on $(w, q)$ or $\Delta_4 C(F)$ alone can force $P > 81$**. Pushing `57 -> 58` must combine $(w, q)$ with either (a) the 6-cube odd-residual sign realizability constraint $C + j(H) \le 37$ of `Thirteen-Deficits.md` (which heavily restricts which $\kappa=0$ matchings can arise as coloring deficits), or (b) global multi-matching consistency across $\mathcal{M}_{12}$.

---
