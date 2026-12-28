# Crossing weights after omitting any one point

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Balanced graph alternative](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question) · [Single-step test](Weighted-Cuts.md#the-linear-alternative)

Write $n=2k+h$, $h\ge1$. Fix a cut on the band $k\le |A|\le n-k$ as in the [price test](Balanced-Row-Graphs.md#the-price-test). Write $\beta$ for the minimum mass of a balanced measure.

## Only one side of the cut is needed

Choose **any** point $x$ and put $M=N\setminus\{x\}$. Retain the original cut on subsets of $M$. Use a probability $\mu$ on low $D\subseteq M$ and nonnegative weights $w_{BC}$ on proper inclusions $B\subset C\subseteq M$ from low to high. Every set used is in the original band. Require
$$
\begin{aligned}
 \sum_{B,C:i\in C\setminus B} w_{BC}
             &=\sum_{D\ni i}\mu_D\qquad(i\in M),\\
 \sum_{B,C}w_{BC}\big(f(C)-f(B)\big)
             &\ge\sum_D\mu_D f(D)
                \qquad\text{for every increasing intersecting }f .
\end{aligned}                                                     \tag{1}
$$
Here $f$ runs over binary indicators on $2^M$, including zero. There is no complementary condition on $f$.

**Theorem.** With rational or real weights,
$$
       \rho:=\max\sum w_{BC}=\frac{1}{\beta-2}.                   \tag{2}
$$
For **any prescribed intersecting subfamily** $\mathcal I$ of low sets on $N$ one can forbid all $D\in\mathcal I$ without changing the optimum. For the star of a second point $y$, neither $D$ nor $C\setminus B$ then uses $y$. For the family of all low sets larger than $n/2$, one can thus require $|D|\le\lfloor n/2\rfloor$.

**Proof.** In a balanced row graph realizing the optimum take the maximum independent set $I$ of rows containing $x$, of size $a$. Let $J$ be the independent set of rows in $\mathcal I$. Match $J\setminus I$ into $I\setminus J$. A Hall deficiency would let one enlarge $I$ by replacing the neighbors of the deficient subset. Next match the rest of $I$ into its complement while keeping the vertices of $J\setminus I$ covered, allowing the matching edges to change. This is possible by augmenting paths, since $I$ can be matched into its complement by [strict expansion](Balanced-Row-Graphs.md#removing-all-inessential-edges).

Write a matched pair of disjoint labels as $N\setminus C,B$ with $x$ on the first side. Then $B\subsetneq C$ since complementary low labels are forbidden. The unmatched rows are $d=|V|-2a$ low sets $D$ on $M$, none in $\mathcal I$. Divide all multiplicities by $d$. Each point $i\in M$ occurs in $a$ rows. It occurs once per pair except on pairs with $i\in C\setminus B$, giving the first equation of (1).

For $f$ as in (1), take each $D$ or $B$ on which $f$ is one and each $N\setminus C$ with $f(C)=0$. These choices are intersecting. A disjointness across the two groups would put an accepted set inside a rejected $C$. Thus at most $a$ rows were chosen, proving (1).

Conversely clear rational denominators by $d$ and form these rows, joining disjoint labels. Set $a=d\sum w_{BC}$. Every point is in exactly $a$ rows. Every independent set is contained in a selection for some $f$ above. Take the upward closure on $M$ of its rows avoiding $x$. Those rows are intersecting, and none can be contained in a $C$ whose complement is selected. Thus (1) bounds the independence number by $a$, proving equality. The mass for this graph is $2+d/a$. Equations (1) are finite with rational data and $\sum w_{BC}\le\mathbb E_\mu |D|\le n-k$, so real weights give the same maximum. This proves (2).

## The exact allowance for groups

Summing the point equations gives
$$
   k-\rho=\min\left\{
     \sum_{BC} w_{BC}(|C\setminus B|-1)
                     -\sum_D\mu_D(|D|-k)\right\}.                \tag{3}
$$
Minimize over (1). At $r=k-1$ a value **strictly less than one** rules out every saving for this cut, including rational masses. This counts a cost of one for each extra point in a crossing group, offset by extra size at the unmatched rows.

For $h=2$ the low middle sets are intersecting, so require all $D$ to have size $k$. Every crossing moves one or two points. Thus (3) is precisely the **minimum mass on double crossings**. Single crossings suffice exactly at $\rho=k$. This recovers the [shadow test](Weighted-Cuts.md#a-shadow-test-on-two-extra-points) at the endpoint, while allowing any double mass below one. The statement with $D$ small and the statement avoiding $y$ each hold separately. The union of the two forbidden families need not be intersecting.

## Integral realization and all the slack

For the omitted point formulation of the [integer test](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question) seek unrestricted integers $u_i$ on $M$ and nonnegative integer multiplicities $z_f$. Put
$$
                 F(S)=u(S)-\sum_f z_f f(S)\qquad(S\subseteq M).
$$
The cut supports a saving at some fold in residue $r$ exactly when $F\le r$ on lows and $F\ge r+1$ on highs in the band on $M$.

Indeed restriction gives necessity. Conversely extend each $f$ by setting its reading on $T+x$ to $1-f(M\setminus T)$. Intersection on $M$ ensures monotonicity across the two sides, and the extension is self-dual. Set $u_x=\sum z_f+2r+1-u(M)$. Then the extended $F$ has complementary sum $2r+1$. Adding point stars together with the corresponding point weights makes them positive and then equal, preserving all values of $F$.

For any solution, rational or integral, and any feasible $(\mu,w)$ the exact identity is
$$
\begin{aligned}
 r-\sum w_{BC}
  ={}&\sum_D\mu_D(r-F(D))
        +\sum_{BC}w_{BC}\big(F(C)-F(B)-1\big)\\
     &+\sum_f z_f\left(\sum_{BC}w_{BC}(f(C)-f(B))-\sum_D\mu_D f(D)\right).
\end{aligned}                                                      \tag{4}
$$
Expand and cancel the point weights by (1). All terms are nonnegative. When $\rho=r$, only indicators tight for **every** optimal choice of $(\mu,w)$ can occur. All supported unmatched rows and both ends of all supported crossings must be tight as well. This permits changing the forbidden subfamily and the omitted point in separate tests of the same names.
