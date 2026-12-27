# Almost every cubic part works for every choice of lower terms

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Two uniform results

On the ordinary $m$-cube color the vertices with two colors
in $\mathbb F_2$, oppositely at antipodes. Write $d=m-1$.
The antipodal cubics are exactly
$$
         h(x,t)=f(x+t\mathbf1)+t,\qquad
         x\in\mathbb F_2^d,\quad t\in\mathbb F_2,
$$
with $f$ of degree at most three. Indeed $f$ is the restriction
to $t=0$. Choose the $\binom d3$ cubic coefficients of $f$
by independent fair bits. Equivalently, choose the cubic part
of $h$ uniformly subject to antipodality.

**Cube theorem.** Except on a fraction at most
$$
             2^{-(1/4-o(1))(\log_2 m)^2},                      \tag{1}
$$
**every** choice of the quadratic, linear and constant
coefficients of $f$ gives a one-change geodesic from some
vertex to its complement. In fact the number of such paths
in a specified family is
$$
                        (1+o(1))m2^{m-2}
$$
uniformly over those choices. The paths use only ordinary
single-bit flips, so on a matching cube the colors outside
that cube may be arbitrary.

**Layer theorem.** Choose a uniform binary antipodal coloring
of the $m$-sets of $2m$ points among the functions of degree
at most three in the point indicators. Except on a fraction
at most
$$
                 2^{-(1-o(1))(\log_2 m)^2},                   \tag{2}
$$
one of **four fixed matchings** works simultaneously for
every change to the coloring by a quadratic preserving
antipodality. Each of the modified colorings has a one-change
geodesic on that matching.

The proof gives a deterministic obstruction to failure, in
terms of ranks computed solely from the cubic part. It
applies separately to every ordering of every matching.

## The rank obstruction

Use start $(p,0)$ and append the last direction $t$ as the
final flip. Build the order on the other $d$ directions by
successively inserting $i=1,\ldots,d$ at the front or back
of the current list. The bit $s_i=1$ means front insertion.
Take $p,s$ independent and uniform. Each of the $2^{2d-1}$
paths specified this way has the same probability, since
only the first insertion has no effect. Count a path with
its start and order specified.

Index the change indicators by their directions, writing $c$
for those on the first $d$ directions. The last flip is
determined in change parity by antipodality. Thus exactly
one flip changes color if and only if $c$ belongs to
$$
                       \{0,e_1,\ldots,e_d\}.
$$

Put $q_i=p_i+s_i$ and denote the cubic coefficients of $f$
by $T_{ijk}$ for $i<j<k$. For a vector $\nu\in\mathbb F_2^d$,
let $H_\nu$ be the alternating matrix of the following
quadratic in the $2d$ independent bits $p,q$.
$$
\begin{aligned}
 \sum_{i<j<k} T_{ijk}\big(&
       (\nu_i+\nu_j)q_jq_k
      +(\nu_j+\nu_k)(p_i+p_j)q_k\\
      &+\nu_k((p_i+p_j)p_k+p_ip_j)\big).                      \tag{3}
\end{aligned}
$$
This is the polar matrix of $\nu^\top c$. Indeed just before
flipping $i$ a later index $j$ has value $q_j$, while an
earlier index $j$ has value $p_j+1+s_i$. Taking first
differences of a cubic term gives the three quadratic parts
$$
              q_jq_k,\qquad
              (p_i+p_j+q_j)q_k,\qquad
              p_i p_j+(p_i+p_j)(p_k+q_k)
$$
for its three respective directions, since the square of
a bit only contributes a linear term. This is the same
insertion family as in the
[exterior product test](Cubic-Paths.md#an-exterior-product-that-forces-one-change).

Define
$$
        B(T)=\sum_{\nu\ne0}
          \frac{|m-2\operatorname{wt}(\nu)|}{m}\,2^{-\operatorname{rank}H_\nu/2},
                                                                  \tag{4}
$$
where $\operatorname{wt}(\nu)$ is the number of ones. If $N$ is the number
of one-change paths in our family, then
$$
                      \left|\frac{N}{m2^{d-1}}-1\right|\le B(T).
                                                                  \tag{5}
$$
In particular failure on the cube requires $B(T)\ge1$.

To prove (5), for any binary quadratic $g$ with polar
matrix $H$, its sign average has magnitude at most
$2^{-\operatorname{rank}H/2}$. Squaring the average gives
the average sign of $g(x)+g(x+y)$ over independent $x,y$.
For fixed $y$ the average over $x$ vanishes unless $Hy=0$,
giving the bound. Fourier inversion for the indicator of
the $m$ good values of $c$ now gives
$$
      \Pr(c\text{ good})=2^{-d}\sum_\nu
                  (m-2\operatorname{wt}(\nu))\,\mathbb E(-1)^{\nu^\top c}.
$$
The zero frequency contributes $m2^{-d}$. Bounding the
others and multiplying by the family size proves (5).
No lower coefficient enters the bound.

## Two random alternating matrices

Fix any $\nu\ne0$. Write $a$ for the length of the initial
run of identical bits in $\nu$, and $b$ for the number of
terminal zeros. Put $r=d-b$, so $\nu_r=1$. The two runs
do not overlap, since an initial run of zeros ends before
the last one, and an initial run of ones ends before the
terminal zeros if there are any.

Take the principal submatrix of (3) on
$$
           p_i\ (i<r),\qquad q_j\ (j>a,\ j\ne r).
$$
At most $a+b+2$ coordinates were deleted. Two features
of this submatrix are decisive.

1. Its $q,q$ block is uniform alternating. For each retained
   pair $j<k$ its coefficient is
   $\sum_{i<j}(\nu_i+\nu_j)T_{ijk}$. Some $i<j$ has a
   different bit because $j>a$. The sets of random bits
   used by different pairs are disjoint.
2. Its $p,p$ block is uniform alternating even **conditional
   on both the $q,q$ and cross blocks**. Indeed the
   independent variables $T_{ijr}$, $i<j<r$, contribute
   precisely the individual terms $p_i p_j$ in the retained
   submatrix. Every other term they could affect contains
   $p_r$ or $q_r$.

Write $K_1$ for the nullity of the first block. Use a
nonsingular principal submatrix of that block of size
equal to its rank. Such a submatrix is obtained by pivoting
on nonzero off-diagonal pairs and taking Schur complements.
Keep just these $q$ coordinates and all retained $p$.
Eliminating the chosen $q$ block adds a fixed alternating
matrix to the $p,p$ block, conditional on the first block
and the cross entries. Thus the remaining block is still
uniform alternating. Its nullity $K_2$ is independent of
$K_1$, since its size $r-1$ is fixed. This proves
$$
       2d-\operatorname{rank}H_\nu\le a+b+2+K_1+K_2.         \tag{6}
$$

## Moments and the exceptional fraction

For the nullity $K$ of a uniform alternating matrix of any
size $l$ one has
$$
                  \Pr(K\ge k)\le 4\,2^{-k(k-1)/2}.             \tag{7}
$$
In fact a given $k$-dimensional subspace is in the kernel
with probability $2^{-kl+k(k+1)/2}$, by a basis change
and counting entries. There are at most $4\,2^{k(l-k)}$
such subspaces by counting ordered bases. The factor four
uses $\prod_{i\ge1}(1-2^{-i})>1/4$, which follows by
multiplying the first two factors and bounding the
remaining product below by $1-\sum_{i\ge3}2^{-i}$.

Consequently, for real $p\ge1$,
$$
              \mathbb E\,2^{pK/2}\le C\,2^{(p+1)^2/8}
$$
for an absolute constant $C$, by summing (7) and completing
the square. Use $\|\cdot\|_p$ for the $L^p$ norm over the
choice of $T$. By (6) and independence,
$$
      \left\|2^{-\operatorname{rank}H_\nu/2}\right\|_p
          \le C' 2^{-d}2^{(a+b)/2}2^{p/4}                    \tag{8}
$$
with another absolute constant.

The frequency weights supply a further factor $m^{-1/2}$.
In detail, average over uniform $\nu$ of length $d$.
With the two run lengths $a,b$ specified, the word has
one of at most two prescribed prefixes of length $a$
and a prescribed suffix of length $b$. Bound its contribution
by dropping all further restrictions. Within each such
prefix and suffix the remaining $d-a-b$ signs are independent
uniform, whose sum has expected absolute value at most
$\sqrt d$. Thus
$$
\begin{aligned}
 2^{-d}\sum_{\nu\ne0}\frac{|m-2\operatorname{wt}(\nu)|}{m}2^{(a+b)/2}
   &\le \sum_{a\ge1,b\ge0}
           2^{1-(a+b)/2}\frac{a+b+1+\sqrt d}{m}\\
   &\le C''m^{-1/2}.
\end{aligned}
$$
Here the extra one accounts for $m=d+1$. The triangle
inequality in (4) and (8) now yields
$$
                       \|B(T)\|_p\le C'''m^{-1/2}2^{p/4}.
$$
Take $p=\log_2 m$ and apply Markov's inequality at threshold
$1/\log_2 m$. The probability of exceeding that threshold
is at most
$$
               2^{-(\log_2 m)^2/4+O(\log m\log\log m)}.
$$
This and (5) prove the cube theorem, including uniformity
of the path count.

## Four independent restrictions from a single point cubic

Use four perfect matchings such that any two have connected
union. In the binary point space modulo the all-ones vector,
let $U_i$ be the span of the pair indicators of matching
$i$. Each has dimension $m-1$, with any one pair omitted
giving a basis. Also $U_i\cap U_j=0$ for distinct matchings,
since a common vector is constant on every pair of both
matchings and hence on the connected union.

In the affine space of antipodal point-cubic functions on
the layer, taking the four cubic coefficient arrays on the
corresponding faces $t=0$ gives a surjective affine map
onto four independent arrays. Here is the surjectivity
argument. Start with one point indicator, an antipodal
coloring. To vary a specified cubic coefficient on $U_i$,
take the three corresponding dual basis forms on $U_i$.
Assign each to a different one of the three other spaces
$U_j$. Extend each form to the ambient quotient so that
it vanishes on its assigned space, possible by the trivial
intersection. Add the product of the three forms evaluated
on the point indicator vector. It is complement invariant.
On the face for $i$ its cubic part is exactly the prescribed
basis monomial. On each other face one factor is constant,
so the product has degree at most two there. This realizes
independent adjustments on all four faces.

A uniform choice of the original coloring therefore gives
four independent uniform arrays. For all four to fail the
rank test the probabilities multiply. Applying the bound proved for (1) gives
(2), since changing a quadratic on the points leaves the
four tests unchanged.

## The four matchings

For completeness they exist for all $m\ge3$. Put
$N=2m-1$ and use $\mathbb Z_N\cup\{\infty\}$. Let $R_t$
match $\infty$ to $t$ and each other $x$ to $2t-x$.
If $t-s$ is a unit modulo $N$, then $R_t\cup R_s$ is
a single cycle. After translation to $R_0,R_{-h}$ it is
traced by
$$
            \infty,0,-2h,2h,-4h,4h,\ldots,-(N-1)h,(N-1)h,
            \infty .
$$
Take $R_0,R_{-1},R_{-2},R_{-3}$ if $3$ does not divide $N$.

If $3$ divides $N$, change just $R_0$, replacing
$\{\infty,0\},\{-4,4\}$ by
$\{\infty,-4\},\{0,4\}$. For $h=1,2$ the two removed
edges occur in the displayed cycle with orientations
$\infty\to0$ and $-4\to4$. Joining the two tails and the
two heads restores a single cycle. For $h=3$ the original
union consists of two cycles. The multiples of three with
$\infty$ form one, by dividing by three. On the remaining
two residue classes successive reflections translate by
six, visiting all of one class and alternating with the
other. The removed edges lie in different cycles, so the
replacement joins them. All other pairwise unions remain
connected.
