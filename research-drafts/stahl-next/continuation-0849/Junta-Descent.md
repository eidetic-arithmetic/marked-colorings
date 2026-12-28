# Rank descent by simultaneous exchanges of local colors

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Sol developed the reduction for bounded marks, the treatment of unbalanced predicates and the two exceptional names argument. The proof here uses a complementary pair of slopes and simultaneous exchanges. It allows arbitrary marks and a growing number of exceptional names.

## The exterior consists of exact stars

Use the [last-residue normalization](Stahl-After-Five.md#the-unrestricted-problem-in-one-normalization). Put $n=2k+h$, $h\ge1$. The demand at each $k$-set $S$ is $1+e(S)$ with arbitrary nonnegative integer marks. The palette has $e(N)+h+1$ names. Each name occurs on an intersecting family of sites. No trimming or maximality is required.

Call a name local of order $D$ if membership in it depends on at most $D$ given ground points. The determining points can differ between names. In other words the indicator is a Boolean junta on the slice. Count empty names and full stars as local. Let $q$ be the number of remaining names, which are unrestricted. Take $D\ge1$ and write $a=h+q+1$.

**Theorem.** Suppose the demand is met and $2^{32D}a\le n$. There exists a set $J$ with
$$
 |J|\le\min\{50D\,16^D\sqrt{na},\ 400D^2\,80^D a^2\}                \tag{1}
$$
such that

* each point $i$ outside $J$ has exactly $e_i$ full stars,
* **all other local names are determined by $J$**.

Both statements refer to the original names. Removing those full stars removes exactly the exterior marks. The constants in the size hypothesis are chosen for simplicity.

In particular the conclusion gives $|J|=o(n)$ at fixed $D$ if $h+q=o(n)$, and even at $D\le c\log n$ if $h+q\le n^{1-\epsilon}$ and $c>0$ is sufficiently small in terms of $\epsilon$. At fixed $D,h,q$ the core size is bounded independently of every mark and the rank.

If $q=0$, [one may contract **any** even number of points outside the core](#contracting-actual-names) down to rank $\max(2,\lceil(|J|-h)/2\rceil)$, keeping every remaining name. For $q\le2$, a preliminary reassignment of just those exceptional names suffices with at most two additional core points. In particular at the least failing rank over all markings in a given width, if there is one, **at least three names** must each require more than $D$ determining points whenever $2^{32D}(h+3)\le n$.

## Counting names after canceling the full stars

Write $B=4^D$. Frequencies here are under the uniform $k$-slice. The total Erdős–Ko–Rado deficit from frequency $k/n$ over all names is at most
$$
                  (h+1)k/n-1\le h/2.                              \tag{2}
$$
Consider a local predicate $g$ on a determining set of $d\le D$ points. Every trace is possible. Two disjoint accepted traces cannot cover at least $d-h$ of these points. Indeed they could be padded disjointly outside the determining set to size $k$. In particular $g$ accepts at most half its cube.

If it accepts less than half, call it unbalanced. Its frequency deficit is at least $2^{-D-1}$. Indeed the projection of the slice onto $d$ coordinates is within total variation
$$
               \frac{d(d-1)}{2n}+\frac{dh}{2n}
$$
of fair bits, by comparing sampling without replacement to independent draws, then changing their bias. This error plus $h/(2n)$ is at most $2^{-D-1}$ under the size hypothesis. There are at most $2^D h$ such names.

Otherwise $g$ is self-dual on its cube and increasing. If $A$ were accepted and $A+i$ rejected, then $A$ and the complement of $A+i$ would contradict the preceding padding test. Thus $g$ is intersecting on the whole cube. If it accepts any singleton it is the corresponding full star.

For a balanced nonstar $d\ge3$. On the level of $r\le d/2$ points its accepted fraction is at most $r/d$ by Erdős–Ko–Rado (zero for the empty trace), and is zero for $r=1$. On the opposite level the discrepancy from a star is reversed by self-duality. The probability $p_r$ of level $r$ is at least $p_{d-r}$ for $r\le d/2$ by the hypergeometric formula. The frequency deficit is therefore at least
$$
 \frac{p_1-p_{d-1}}d
  = \frac{k(n-k)_{d-1}}{(n)_d}
       \left(1-\frac{(k-1)_{d-2}}{(n-k-1)_{d-2}}\right)
                 \ \ge\ \frac{h}{Bn}.                            \tag{3}
$$
Here $(x)_t$ is a falling factorial. Each of the $d$ specified bits has conditional probability at least $1/4$ and the parenthesis is at least $h/(n-k-1)$. In particular, including the unbalanced names, there are at most $Bn$ local names other than full stars.

Let $s_i$ count the full stars at $i$, and put $w_i=e_i-s_i$, possibly signed. The sum of the $w_i$ is at most $Bn+q\le2Bn$. For **every** $h$-set $H$ we have
$$
                         w(H)\ge 1-h.                             \tag{4}
$$
In fact two disjoint sites covering the complement of $H$ must pay all their residual demands using at most $w(N)+h+1$ names, after removing all full stars.

In increasing order the $h$-th $w_i$ is nonnegative by integrality and (4), and at most $3B$ by the total and (4). The absolute sum of the negative entries is at most $4Bh$ by (4) on the first $h$ points. Thus the positive sum is at most $3Bn$. In the complement of any site choose the $h$ smallest entries. Their sum is at most $6Bh$ by averaging. Use the complementary disjoint site omitting just those entries. The two surpluses over demand sum to at most $h-1+6Bh$.

## The integer polynomial

Using the specified local predicates on **all** subsets, put
$$
 f(S)=\#\{\text{local names active on }S\}-1-e(S)
     =\sum_{\text{local nonstar }c}g_c(S)-1-w(S).
$$
In this sum “nonstar” excludes only full stars. This is a multilinear polynomial of degree at most $D$, integer-valued on the cube. On the $k$-slice
$$
                    -q\le f\le7Bh,\qquad
                    \operatorname{range}(f)\le R=8Ba.             \tag{5}
$$
Only the names omitted from this polynomial can require the negative part.

We first give the proof with the square-root bound in (1). Make a graph on the points, joining any two in one determining set of a local nonstar. Set $\Lambda=\sqrt{n/a}$. Put into $J$ all points of unbalanced predicates, and all points incident to more than $\Lambda$ local nonstar predicates. This costs at most
$$
                        D2^D h+DBn/\Lambda
$$
points. The remaining points have graph degree at most $D\Lambda$.

Call a transposition on the remaining points bad when it changes $f$ **somewhere on the whole cube**. For each bad transposition $\pi$,
$$
                  \Pr_{|S|=k}[f(S)\ne f(\pi S)]\ \ge\ 1/B .        \tag{6}
$$
Indeed the difference is a nonzero polynomial of degree at most $D$ on an index set $I$ of at most $2D\Lambda+2\le n/10$ variables. Choose one top monomial with index set $A\subseteq I$. Condition **only** on the coordinates in $I\setminus A$, leaving all $n-|I|$ unused points unexposed. The coefficient on $A$ is still nonzero. Thus some pattern on $A$ gives a nonzero value. At every stage of sequential exposure of that pattern we have revealed at most $n/10$ coordinates in total. At least $k-n/10\ge n/4$ ones and $n-k-n/10\ge n/4$ zeros remain in the urn. Consequently that pattern has conditional probability at least $4^{-D}$. This is the step lifting a test on one slice to the entire cube.

Take any matching of bad pairs. Greedily keep at least a $1/(2D\Lambda+1)$ fraction of the pairs so no graph edge joins two different kept pairs. For any fixed site, apply an arbitrary subcollection of the kept transpositions. No predicate sees two of the transpositions. The value of $f$ is consequently an affine function of these independent choices. Its range on them equals the sum of the absolute single changes and is at most $R$. Every nonzero change costs at least one. Averaging and using (6), at most $BR$ pairs were kept. Thus every matching of bad pairs has size at most $(2D\Lambda+1)BR$.

Add to $J$ both ends of a maximal such matching. This proves the first size estimate in (1) and leaves $f$ invariant on the whole cube under permutations of the remaining points.

## A bounded core at fixed parameters

Here is the second estimate in (1). Use whichever of the two constructions gives the smaller bound, without taking their union.

A nonzero restriction to the $k$-slice of a polynomial of degree at most $D$ has support probability at least $5^{-D}$ under our size hypothesis. Indeed if the restriction is nonconstant, take a pair of points whose transposition changes it, and compare the two settings $10$ and $01$. Their difference has degree at most $D-1$ on the $(k-1)$-slice with these points removed. Where that difference is nonzero, at least one setting gives a nonzero original value. A specified setting with one point in the site has probability $k(n-k)/(n(n-1))$. Through at most $D$ steps these factors are all at least $1/5$. A nonzero constant ends the induction.

For the sum over unordered transpositions,
$$
        \sum_\pi\|f-f\circ\pi\|_2^2 \le 2Dn R^2                    \tag{7}
$$
on the slice. To see this, apply the operator $\sum_\pi(I-\pi)$ to the monomial $x_A$ for $|A|=j$. The result on the slice is
$$
       j(n-j+1)x_A-(k-j+1)\sum_{i\in A}x_{A-i}.
$$
It follows by self-adjointness that the degree-$j$ space orthogonal to lower degrees has eigenvalue $j(n-j+1)$. Subtract the mean and use (5).

Transpositions preserving the slice function give an equivalence relation on the points since $(ij)(jl)(ij)=(il)$. At most $2DnR^2 5^D$ pairs are inequivalent by (7), integrality and the support bound. If the largest class has size $t$, at least $n(n-t)/2$ pairs are inequivalent. Keep just this class, then remove from it the determining sets of all unbalanced names and all points incident to more than $n/(100D)$ local nonstar predicates. The complement $J$ of what remains has size at most
$$
                    4DR^2 5^D+D2^D h+100D^2B ,
$$
as required. Every transposition on the remaining points now preserves the **whole** cube polynomial. Its difference depends on at most $2n/100+2$ points, so any nonzero pattern could have been tested on the slice.

## The two complementary slopes

Use the smaller construction of $J$, and put $E=N\setminus J$. The size hypothesis and (1) give $|J|\le n/10$. There are at most $Bn\binom D2$ pairs of points sharing a determining set of a local nonstar. In particular some pair of exterior points shares none. The multilinear polynomial has no term involving both of those points. By permutation invariance it has no term involving any two exterior points. Therefore for **all** $X\subseteq J$ and $U\subseteq E$,
$$
                        f(X\cup U)=A_X+b_X|U|
                    \quad\text{with integral }b_X.                 \tag{8}
$$
Write $X'=J\setminus X$. The two slopes agree. Indeed every balanced predicate is self-dual, unbalanced predicates depend only on $J$, and the sum of the marks on complementary inputs is fixed. Thus $f(X\cup U)+f(X'\cup(E\setminus U))$ is independent of $U$.

On full complementary inputs every local predicate occurs at most once, so
$$
                     A_X+A_{X'}+b_X |E|\le h-1-q .
$$
On the other hand pad $X,X'$ disjointly to two actual sites of size $k$. This leaves exactly $h$ exterior points unused. Each omitted name can occur on at most one of these sites. Hence
$$
                     A_X+A_{X'}+b_X(|E|-h)\ge -q .
$$
In particular $h b_X\le h-1$, so $b_X\le0$. The contribution of the unrestricted names cancels **at the two different tests**. Using their separate lower bounds at the two sites would lose this conclusion.

At the empty core trace, $A_\varnothing\le2^D h-1$, since only unbalanced predicates can accept the empty set. Thus $A_\varnothing+k b_\varnothing\ge-q$ implies $b_\varnothing=0$. Evaluate (8) at a singleton exterior point $i$ and at the empty set. No unbalanced predicate changes, and no balanced nonstar accepts a singleton. This gives $w_i=0$ for every $i\in E$.

Every remaining predicate depending on exterior points is increasing. With $w_i=0$ we get $b_X\ge0$, so every slope vanishes. Each individual change in a balanced nonstar upon adding $i$ is nonnegative and their sum is zero. **Every such name is independent of the exterior**, proving the theorem.

## Contracting actual names

Remove the full stars on the exterior along with their marks. If $q=0$, all remaining names depend just on their core traces. Delete any $2l$ exterior points for which $k-l\ge2$, keeping width $h$ and the remaining marking. Use the same trace lists. Every smaller site can be padded by $l$ of the deleted points, and any two disjoint smaller sites can be padded disjointly by partitioning the deleted points in half. This proves both requirements on the smaller ground. The surviving names are unchanged. Equivalently, starting with the original marking, on removing two exterior points delete only their stars and keep the other full stars.

If $q=1$ or $2$, first arrange $|E|$ even by moving at most one exterior point into the core after canceling the exterior stars. Write $M=|E|$, and $|J|=2s+h$, allowing a signed integer $s$. A trace $X\subseteq J$ has extensions with exterior size
$$
                      r_X=k-|X|=M/2+s-|X|.
$$
Use all local names available at that trace and let $d_X$ be the remaining positive demand, or zero if none. We have $d_X\le q$. On the positive-deficit traces join $X,Y$ if $X\cap Y=\varnothing$ and $r_X+r_Y\le M$, allowing loops. Such an edge is precisely a pair admitting disjoint extensions. For $q=1$ the graph has no edges. For $q=2$ a deficit-two vertex is isolated.

For $q=2$ call the slack of an edge $M-r_X-r_Y$. A nonbipartite component can have **only zero-slack edges**. Otherwise take an odd closed walk going through a positive-slack edge, using a trip out and back if necessary. Repeat it an odd number of times until its total slack is at least $M$. Put the exterior points on a circle. At each visit to $X$ use an interval of length $r_X$ as the exterior part of the extension. To move to $Y$, advance the start by any integer in $[r_X,M-r_Y]$. This ensures disjointness. The possible total advances comprise every integer in an interval of length at least $M$, so one can return to the original start. This lifts to an odd closed walk of disjoint sites needing a choice from the same two names, which is impossible.

In such a nonbipartite component all $r_X=M/2$ by alternating the lengths along walks and using an odd cycle. Choose one fixed exterior point. Use one exceptional name for sites there containing this point, the other for sites omitting it. Disjoint exterior halves make opposite choices. For a bipartite component use its bipartition, and at isolated traces use as many names as required. These rules also cover the one-name case by using just that name at the isolated positive deficits.

Thus at most two additional determining points were needed, counting the parity adjustment. The same contraction now applies. The reassignment keeps the identities of all local names throughout. For three or more unrestricted names an odd closed walk is no longer a contradiction. The exterior theorem still removes the exterior marks, but it gives no such reassignment in general.

## Consequences and limits

* In a fixed width, if $q\le2$ and the size hypothesis holds, at least one pair can be contracted. Thus a least failing rank in that width cannot have such a palette.
* If there are no full star classes and a positive fraction of the points are marked, then at any fixed $D$ in fixed width a positive fraction of $n$ names must escape order $D$. Indeed all marked points belong to $J$, so the square-root bound forces $q=\Omega(n)$, or the size hypothesis already fails. This uses **no upper bound on the marks**.
* With $q=0$ and $D\le h$ the conclusions are impossible. Take a site completely outside $J$. A local nonstar cannot accept the empty trace on its determining set, since two such traces could be padded disjointly. For a predicate independent of $E$, its value on this site is its value at the empty set. Only the prescribed full stars remain and these fall short by one.
* For general $q$ the two tests in (8) still apply even if the $q$ exceptional names are specified by arbitrary lists that change at every site. They need disjointness and the actual common palette. The lower bound fails if the two sites may independently use the same exceptional name.

## Robustness when the total coverage has low degree

Here the degree hypothesis applies only to the **sum** on the slice. In the same normalization suppose all names are proper but there may be deficient sites. Suppose coverage minus demand is represented on the slice by a real polynomial $F$ of degree at most $D\ge1$. In particular this holds for a palette of local names with $q=0$. Define
$$
      L=55296,\qquad t=4D5^D h^2 L^{4D}.
$$
If there is **any** deficient site, the proportion $\eta$ of deficient sites is at least $4^{-4t}$. The bound is uniform in the marks. Thus approximating the coverage of a saving by proper bounded-order local predicates with vanishing error in fixed width would already give exact savings admitting the preceding descent.

It suffices to consider $n\ge8t$, since otherwise one site suffices for the bound. Assume $\eta<4^{-4t}$. Under the uniform slice measure
$$
     \|F\|_2 \le L^{2D}\|F\|_1 .                                   \tag{9}
$$
For detail, pull back to a permutation by taking the image of its first $k$ positions. This has permutation degree at most $D$ by expressing each site coordinate as a sum of permutation matrix entries. Fixing $l$ values of the permutation increases the expectation of $|F|^2$ by at most $(en/k)^l$, by the conditioning estimate in [the sorting argument](Sorting-Spheres.md#a-cut-of-permutations). The [Keevash–Lifshitz bounds used there](Sorting-Spheres.md#low-degrees-and-high-degrees) with $D\le10^{-5}n$, $n/k\le3$ and $\rho=k/(256n)$ yield
$$
       L^{-D}\|F\|_2^2
        \le\langle T_\rho F,F\rangle
        \le \|F\|_2 \|F\|_{4/3}
        \le \|F\|_2^{3/2}\|F\|_1^{1/2}.
$$
This proves (9). Erdős–Ko–Rado gives $\mathbb EF\le h/2$ even in the presence of deficits. Hence
$$
       \|F\|_1=\mathbb EF+2\mathbb EF_-
                 \le h/2+2\sqrt\eta\,\|F\|_2 .
$$
It follows that $\|F\|_2\le hL^{2D}$. Use (7) with this norm bound in place of $R$. Integrality of $F$ on the slice and the support argument there show that its largest class of interchangeable points omits at most $t$ points. So $F$ is determined on the slice by those at most $t$ points. Any prescribed pattern on them has probability at least $4^{-t}$ by sequential exposure. Thus there are no deficient sites.

An exact trimming always has zero excess polynomial. Using only low degree of total coverage gives no conclusion about the degree of the individual names. Their separate dependence enters in (6), the sparse pair count before (8), and the last step from a zero derivative sum to a zero derivative in every name.
