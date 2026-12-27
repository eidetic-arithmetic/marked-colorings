# A linear order bound for bounded weight on four points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Fix $\epsilon>0$. For all sufficiently large $k$, give four
designated points arbitrary nonnegative integer weights of total
$W$, zero weights elsewhere. For
$$
                    n\ge k\left(\frac{W+19}{2}
                                     +\epsilon(W+1)\right)     \tag{1}
$$
the minimum number of names for demand $1+e(S)$ on the $k$-sets
is $n-2k+2+W$. As usual $e(S)$ is the total weight in $S$ and
disjoint sets require disjoint palettes.

In fact let $B\ge0$ and assume (1) with $B$ in place of $W$.
Even for unrestricted $W$, in any saving to $n-2k+1+W$ names
**every** choice of one ordinary name per ordinary site uses
more than $n-2k+1+B$ distinct names. Ordinary sites are the
$k$-sets avoiding all four marks. Thus the ordinary excess
required for a saving grows at least linearly in $n/k$.

We use [the equal-list obstruction](Four-Columns-Anchors.md#the-result).
When applying it, the number of points still needed to complete
an anchor and the number to delete on the opposite side have
a **bounded sum**. This lets us use an average loss estimate
in place of finding points avoiding all but a chosen fraction
of the exceptional witnesses.

## Dense names on shorter blocks

Fix a small $\eta>0$, and let $h=\lceil(1+\eta)k\rceil$.
The [random deletion estimate](Three-Columns-Density.md#a-random-deletion-estimate)
holds on blocks of $h$ points in place of $3k$, with constants
depending on $\eta$. Namely, if a family has density at least
$1/r$ among the $k$-sets on a block and $L=\log(2er)$,
independent deletions at rate $q$ on any subset kill the family
with probability $O_\eta(qL)$ when $qL=o(1)$. There is a fixed
set $D$ of $O_\eta(L)$ points such that the probability of
killing the family while missing $D$ is $O_\eta(q^2L^2)$.

Here are the adjustments to that proof. Use a product measure
on the deletion set $T$ of bias $u=\eta/(2+2\eta)$.
The probability of at least $k$ survivors is at least one half
for large $k$. Consequently the normalized survival indicator
$g$ still has mean one and maximum at most $2r$. Expand with
orthonormal coordinate characters
$$
       \xi_i=(u-\mathbf1_{i\in T})/\sqrt{u(1-u)} .
$$
With $M=\max |\xi_i|$ and $j=\lceil L\rceil$, the coefficients
$a_S$ satisfy
$$
          \sum_S [M^2(2j-1)]^{-|S|}a_S^2\le e .
$$
Indeed for a convex function a mean-zero variable in $[-M,M]$
has expectation under that function at most the average of
the two endpoint values. Apply this to the one-coordinate
even power estimate in the linked proof, then use the same
tensorization and duality.

Generate the actual random deletions $Y$ first and complete
them to $T$ using conditional rate $(u-q)/(1-q)$ on the
remaining eligible points, rate $u$ on all other points.
On the eligible points the conditional character means are
$$
        \mathbb E[\xi_i\mid Y]
           = \sqrt{(1-u)/u}\,(q-Y_i)/(1-q).
$$
They are centered with second moments $O_\eta(q)$, so the
terms of degree at least two in $\mathbb E[g\mid Y]$ have
total squared norm $O_\eta(q^2L^2)$. The linear coefficients
in front of $(q-Y_i)/(1-q)$ are
$1-\mathbb E[g\mid i\in T]\in[0,1]$, with sum of squares
$O_\eta(L)$. Thus the same variance bound and exponential
moment argument with threshold $1/8$ prove the assertions.

## Charging both kinds of losses together

Suppose the stronger conclusion fails. We can assume
$n< k+1000k^2/\log k$ by the
[four-weight theorem](Four-Columns-Anchors.md#application-at-logarithmically-smaller-orders),
so $B=o(k)$ uniformly. Write $m=n-4$, $p=m-2k+2=n-2k-2$.
By [the obstruction](Four-Columns-Anchors.md#the-result) take
disjoint ordinary sides $A,F$ with deficits
$a=k-1-|A|\ge b=k-1-|F|\ge4$ and equal anchored lists of
size at least $p+a+b-4$. Put
$$
       R=a+1,\qquad t=b-3,\qquad
       R\ge t+4,\qquad R+t\le B+5 .                            \tag{2}
$$
The last inequality uses the total of at most $p+3+B$ names.
Fix exactly $l=p+a+b-4=n-2k+R+t-4$ names in the common
list. On the $N=n-k+t$ ordinary points off $F$, each has
a witness containing $A$ and just $R$ further points.

After any deletion of $t$ points from this ground at most
$n-2k$ ordinary names survive by the complementary site
containing all four marks. Consequently at least
$$
                          R+t-4                                 \tag{3}
$$
of the selected names must be lost from the coloring, counting
survival by any witness on this ground.

Use the dense-name matching from
[simultaneous protection](Three-Columns-Density.md#simultaneously-protecting-names-on-anchored-sites)
with block size $h$ as above, taking $r$ to be the number of
ordinary names on the $N$ points. For each selected name $c$
let $I_c$ be the intersection of the $h$-sets where its density
is at least $1/r$, taking the whole ground if none. Greedily
reserve distinct selected names by taking disjoint pairs in
their $I_c$ outside $A$ until no more are possible. If $s$
names are reserved, then
$$
      s\le r-(N-2h+2)\le (1+3\eta)k                           \tag{4}
$$
for large $k$. Indeed put the pairs consecutively on a cycle
and color each stable $h$-set by a dense name. The coloring is
proper and omits the reserved names, so Schrijver's theorem
applies. For the second bound use $r\le n-2k+1+B$.

Delete uniformly $t$ points from the $M_0=N-|A|-2s$ points
outside $A$ and the pairs. By (1) with $B$ in place of $W$,
this pool has size comparable with $n$ for small $\eta$.
For the reserved names the expected loss is at most
$tsR/M_0$, by one anchored witness each.

Every other selected name has at most one point of $I_c$ in
the pool, called its center if present. Losing one of these
names without deleting its center has probability
$O_\eta((t\log n/M_0)^2)$. Indeed the dense-block estimate
on one block leaves only $O_\eta(\log n)$ exceptional points.
For each such point in the pool other than the center use
another dense block missing it. For independent sampling the
loss on that block is independent of deleting that point,
giving the stated bound by summation. More precisely apply
this estimate to the deletion with $I_c$ excluded. The event
that this latter deletion kills the name is increasing in
the original sample. It thus has the same order of probability
for the uniform $t$-set by comparison with independent sampling
at rate $2t/M_0$, which has probability at least $1/6$ of
size at least $t$ by the second moment bound.

Summed over the names this error is
$O_\eta(t^2\log^2 n/n)=o(t)$, since $t=O(n/k)$ and
$n=O(k^2)$. Charging at most one center for each unreserved
name, the total expected loss is at most
$$
   \frac{t}{M_0}(l-s+sR)+o(t)
       \le t+\frac{t(R+1)s}{M_0}+o(t),                         \tag{5}
$$
where $l=M_0+2s-4$. This estimate retains the cost of the
removed pairs as well as the reserved witnesses.

Now $M_0\ge n-(4+6\eta)k$ by (4), and
$$
      \frac{t(R+1)}{R-4}
         = t+\frac{5t}{R-4}
         \le t+5\le\frac{B+11}{2}
$$
by (2). For $\eta>0$ sufficiently small in terms of
$\epsilon$, (1) with $B$ in place of $W$ gives
$$
  \frac{t(R+1)s}{(R-4)M_0}
     \le \frac{(1+3\eta)(B+11)/2}
               {(B+11)/2+\epsilon(B+1)-6\eta}
     \le 1-c_\epsilon
$$
for a positive constant independent of $B$. Since
$t\le R-4$, (5) is strictly less than (3). This proves
the stronger conclusion. Taking $B=W$ rules out a saving,
and ordinary Kneser coloring with one star per weight unit
gives the claimed upper bound.
