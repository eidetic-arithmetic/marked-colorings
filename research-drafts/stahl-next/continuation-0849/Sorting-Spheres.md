# How many sites must an almost optimal Kneser coloring miss?

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Luna traced the hemisphere argument and related work. Sol developed the use of missing sites to charge repeated occurrences of the same name.

## A logarithmic gain in all fixed widths

Let $k\ge1$, $h\ge1$, $n=2k+h$. Color any part of the $k$-sets of an $n$-set with $h+1$ colors, differently on disjoint sets. Call the uncolored sets holes and let $p$ denote their density among all $k$-sets. Put
$$
        R=2\binom{n-1}{h-1},\qquad
        L=18432\, n/k,\qquad d=\left\lfloor\frac{\log n}{8\log L}\right\rfloor.
$$

**Theorem.** Always
$$
             p\ \ge\ \frac{d+1}{40nR}
              =\frac{d+1}{80h\binom nh}.                         \tag{1}
$$
Thus $p=\Omega_h(k^{-h}\log k)$ for every fixed $h$. The same bound applies to the complement of the union of any $h+1$ intersecting $k$-uniform families. At each covered site choose one covering family.

For comparison, [Schrijver's theorem](https://ir.cwi.nl/pub/9898/9898D.pdf) gives a hole among the $n\binom{k+h-1}h/k$ stable sets of each cyclic order. Random relabeling gives $\Omega_h(k^{-h})$ by that argument. The constants in (1) favor the elementary test at small ranks. The gain in (1) is asymptotic. We make no claim of sharpness.

The extra factor comes from **varying the whole test while remembering its degree**. The maps use just $n-1$ positions. One spare position lets us move each list by one exchange while preserving the degree whenever the necessary sites are colored. A global inequality for permutations prevents the degree from changing on a very thin collection of relabelings throughout the sorting procedure.

## Paired lists on a sphere

Suppose a triangulation of $S^{h-1}$ carries a pair $(A_v,B_v)$ of $k$-sets of positions at every vertex $v$. Require
$$
       A_v\cap B_w=\varnothing\quad
       \text{whenever $v,w$ belong to a common simplex},            \tag{2}
$$
including $v=w$. Reserve position $n$ outside all lists. The starting triangulation and labels can be chosen with the following properties.

* The antipodal map is simplicial and exchanges the two lists.
* Across the whole sphere there are at most $R$ distinct ordered pairs of lists.

Indeed use the coefficient sphere of real polynomials $q$ of degree at most $h-1$, with signs of $(-1)^j q(j)$ at $1\le j\le n-1$. This is the alternating moment curve construction, as in the [generalized Gale lemma](https://arxiv.org/pdf/1607.08780) and the [two-dimensional instance](Singleton-Rectangles.md#a-small-sphere-of-middle-sets). Any $h$ evaluations are independent. At a vertex of the arrangement exactly $h-1$ positions vanish. The remaining $2k$ signs alternate after those positions are deleted, by factoring the polynomial at its $h-1$ roots. There are $R$ such vertices, including both orientations. Each has a positive and a negative $k$-set, exchanged at the opposite vertex.

Use the barycentric subdivision of the arrangement. For every nonempty face choose an arrangement vertex of its closure and give the face the two lists at that vertex. Make opposite choices at opposite faces. Each face is a spherical polytope, as the normals span and its closure contains no opposite pair. In a chain of faces, all assigned positive signs agree with signs in the largest open face, and likewise for negative signs. This proves (2). When $h=1$ use the two points of $S^0$ directly.

For a permutation $\pi$ from positions to ground points, suppose every $\pi A_v,\pi B_v$ is colored, with coloring $c$. Map $v$ to
$$
                    e_{c(\pi A_v)}-e_{c(\pi B_v)}
            \ \in\ \{x\in\mathbb R^{h+1}:\textstyle\sum x_i=0\}
$$
using coordinate unit vectors. Extend linearly on each simplex and radially project to the unit sphere in this hyperplane. By (2), within a simplex the positive and negative coordinates used are disjoint, so the projection is defined. Record the degree modulo two, using reduced homology for $S^0$. For the initial labels this bit is one by the [odd degree theorem for antipodal self-maps](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GeometricTopology/InvarianceOfDomain/AntipodalMaps.lean#L40-L82). The punctured-space version there applies by radial retraction. For all labels **record zero by convention whenever any required site is uncolored**.

## Sorting and the spare position

Apply the same comparator to every list, moving a sole occupied position of a specified adjacent pair to the left on the $A$ side and to the right on the $B$ side. This preserves (2). Within the compared pair, two disjoint lists have at most two occupied positions in total, and the two lists pack toward opposite ends. Repeat a fixed sorting network, for example repeated sweeps from left to right. The eventual $A$ lists are all the first $k$ positions and the $B$ lists the last $k$ of the first $n-1$. Thus the final map when defined is constant. At every time there are at most $R$ lists **on each side**, since equal inputs to the same sequence of comparators give equal outputs.

**One move.** Write $A,B$ and $A',B'$ for the lists before and after a comparator. For each vertex put
$$
 A_*=\begin{cases}
      A,& A=A',\\
      (A\cap A')\cup\{n\},& A\ne A'.
     \end{cases}
$$
All are $k$-sets. Use the stages
$$
             (A,B),\quad (A_*,B),\quad (A_*,B'),\quad (A',B').
$$
On each simplex the $A_*$ lists avoid every old and every new $B$ list, by (2) before and after the move. Between consecutive stages the combined lists therefore still have disjoint positive and negative colors whenever all the indicated sites are colored. The straight-line homotopy before radial projection avoids zero. The two recorded bits agree in this case. At most $5R$ distinct site tests suffice, since every stage is determined by the initial ordered pair at each vertex.

At any fixed time this same argument compares $\pi$ and $\pi\circ\tau$ for **any transposition** $\tau$ of positions. When the spare stays fixed, take $A'=\tau A$, $B'=\tau B$. If the spare moves, use a direct homotopy, since exchanging a used position with the spare preserves cross-disjointness even between old and new lists. In both cases a change of the bit implies a hole in the image by $\pi$ of at least one of at most $5R$ predetermined $k$-sets. The tests can depend on the time and transposition but are independent of $\pi$.

## A cut of permutations

Write $F_t(\pi)$ for the bit after $t$ comparators. Put $b=5Rp$. Under a uniformly random $\pi$ the probability that consecutive bits differ is at most $b$. Initially the mean is at least $1-b$ and finally zero. If $b<1/4$, take a time with mean in $[1/4,3/4]$, by crossing $1/2$, and fix $F=F_t$. Thus
$$
         \operatorname{Var}(F)\ge 3/16,\qquad
         g_\tau(\pi)=F(\pi)-F(\pi\circ\tau),\qquad
         \|g_\tau\|_2^2\le b.                                      \tag{3}
$$
The critical property is the estimate under **every** restriction fixing $s$ values of the permutation,
$$
             \|g_\tau\mid\text{restriction}\|_2^2
                          \ \le\ (en/k)^s b,                       \tag{4}
$$
where $e$ is Euler's number. Indeed take any one of the at most $5R$ test sets. If it contains $a$ of the fixed positions, its image is a uniform $k$-set conditional on containing $a$ given points and avoiding the other $s-a$. Before conditioning the event has probability
$$
         \frac{(k)_a(n-k)_{s-a}}{(n)_s}\ \ge\ (k/(en))^s,
$$
with falling factorials. Use $(m)_j\ge(m/e)^j$ from the geometric mean of the largest $j$ factors of $m!$. Apply the union bound after conditioning. This proves (4), including restrictions specifying both positions of $\tau$.

## Low degrees and high degrees

We spell out the analytic argument to give the logarithm in (1). It uses the following inputs.

* [Keevash and Lifshitz, *Sharp hypercontractivity for symmetric groups and its applications*, Definition 1.6 and Theorem 1.10](https://arxiv.org/pdf/2307.15030v1#page=6). Under uniform measure, an $(r,\gamma)$-global function has restricted $L^2$ norm at most $r^s\gamma$ after fixing any $s$ positions. Their operator $T_\rho$ satisfies $\|T_\rho g\|_4^4\le\gamma^2\|g\|_2^2$ for such a function and $\rho\le(\log 4)/(64r)$. On permutation matrix polynomials of degree at most $d\le10^{-5}n$, its quadratic form is at least $(\rho/72)^d$ times squared norm. It preserves this space by commutation with translations, since any operator commuting with left translations is a linear combination of right translations. The operator is positive semidefinite on the whole space by [its construction in §3.2](https://arxiv.org/pdf/2307.15030v1#page=14), averaging conjugates of a compression of the positive product noise operator.
* [Filmus, Kindler, Lifshitz and Minzer, *Hypercontractivity on the symmetric group*, Lemma 7.10](https://arxiv.org/pdf/2009.05503v2#page=36). The average $M$ of right translations by transpositions preserves each level of permutation matrix polynomials, and $I-M$ on level $j\ge1$ is bounded below by $j/(n-1)$. Here level $j$ is the orthogonal difference between degrees at most $j$ and at most $j-1$.

Write $P_{\le d}$ for the orthogonal projection onto polynomials of degree at most $d$. By (4) use $r=\sqrt{en/k}$, $\gamma=\sqrt b$ and $\rho=k/(256n)$, so $72/\rho=L$. For $g=g_\tau$, Hölder's inequality and $g\in\{-1,0,1\}$ give
$$
  L^{-d}\|P_{\le d}g\|_2^2\le \langle T_\rho g,g\rangle
        \le\|T_\rho g\|_4\|g\|_{4/3}\le b^{1/2}b^{3/4}=b^{5/4}.       \tag{5}
$$
The chosen $d$ is admissible. If $d\ge1$ then $n\ge L^8\ge36864^8$, and $\log n/(8\log L)\le10^{-5}n$.

For any function $f$, the mean over $\tau$ of $\|f-f\circ\tau\|_2^2$ is $2\langle(I-M)f,f\rangle$, where $f\circ\tau$ denotes right translation. The projection commutes with each translation. Apply the second input to $P_{\le d}F$ using (5), then to $F-P_{\le d}F$ using (3). This gives
$$
   \operatorname{Var}(F)\le\frac{n-1}{2}
        \left(\mathbf 1_{d\ge1}L^d b^{5/4}+\frac{b}{d+1}\right).    \tag{6}
$$
If $b<(d+1)/(8n)$ then $b<1/4$, and the second term contributes less than $1/16$. For $d\ge1$, the first contributes at most
$$
              \frac{1}{2n^{1/8}}\left(\frac{d+1}{8}\right)^{5/4}
              \ <\ \frac1{16},
$$
since $n^{1/8}\ge L^d$ and $d+1\le2^d$. This contradicts (3), proving $5Rp=b\ge(d+1)/(8n)$ as claimed.
