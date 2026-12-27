# A binomial law for deviations from alternation

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Sharp alternating count](Tree-Path-Counts.md#the-sharp-bound) ·
[The tight-path reduction](Two-Spare-Paths.md#a-tight-path-version)

## The law

Take any antipodal signing $h$ on the $m$-sets of $n=2m$ points
with $m\ge2$, and put $l=n-1$. Use ordered Johnson paths
$P=(X_0,\ldots,X_l)$ to a complement whose exchanges form a
spanning tree. Read just the first $l$ vertices and let $d(P)$
be the smaller number of errors against the two alternating
words. Thus $0\le d(P)\le m-1$. Normalize the signs
$\sigma(P)$ of the [tree weights](Tree-Path-Counts.md#the-signed-weight-of-a-tree)
by one common factor $\pm1$ so that the sum for the all-changing
paths is positive. The factor is independent of $h$ by the
[winding identity](Exchange-Forests.md#a-winding-identity).

**For every $d$ the exact signed count is**
$$
          \sum_{P:\,d(P)=d}\sigma(P)w(T_P)
                  =2(n-1)!!(n-2)!\binom ld.                      \tag{1}
$$
In particular the ordinary count is at least $2l!\binom ld$.
If there is no one-change geodesic, the ordinary count is at least
$$
                      2(n-3)l!\binom ld
                       \qquad(d=0,1,2,\ d\le m-1).                \tag{2}
$$

For (1), independently on each complementary pair of sets,
reverse both signs with probability $p$. The first $l$ vertices
of any one of our paths use distinct complementary pairs.
Indeed a repeat would give a nonempty subforest of all even
degrees. A segment with complementary ends would leave an
all-even subforest on the remaining steps, so the segment must
be the entire path.

The signed sum for alternation is the same constant
$2(n-1)!!(n-2)!$ for every outcome. In expectation the factor
for a given path with $d$ errors is
$$
               p^d(1-p)^{l-d}+p^{l-d}(1-p)^d .
$$
Compare coefficients after dividing by $(1-p)^l$ and using
$p/(1-p)$ as variable. This gives (1). The count without signs
uses $w(T)\le(n-3)!!$.

## What the stars count

Consider a star with center $a$. After the $l$ steps append the
complemented path, giving a cycle of length $2l$. At every
other vertex $a$ is present. The resulting $l$ vertices, with
$a$ removed, are exactly all the consecutive windows of size
$k=m-1$ in a cyclic order of the $l=2k+1$ leaves. Indeed at each
two-step interval from one such vertex to the next, one leaf
arrives and one departs. The leaf arriving in a given interval
departs $k$ intervals later, since successive occurrences of
its edge are $l$ steps apart. Use the cyclic order of arrivals.

In this cyclic word of $l$ colors the minority size is $d(P)$.
Exactly one of each pair of opposite sites of the doubled cycle
has $a$ present. Both the given signs and the alternating reference
word reverse between opposite sites, and the reference is constant
where $a$ is present.

If $d(P)\le2$, the majority occupies at least $k$ consecutive
sites. For two exceptions, the two gaps have total length $2k-1$.
Thus the original signing has a monochromatic geodesic of length
$k-1=m-2$, enough for a [one-change path](Cut-Paths.md#relation-to-instability-in-consensus).
At a failure, only nonstars can therefore occur in these three
counts. The [nonstar weight bound](Tree-Path-Counts.md#the-two-largest-possible-weights)
gives (2).

More generally put $r_d=\binom ld$ and $N_d=\#\{P:d(P)=d\}$.
For all $m\ge3$ the two weight bounds give
$$
          N_d\ge 2l!\Big(r_d+(n-4)\max(0,r_d-n)\Big).
$$
Indeed there are only $2nl!$ ordered paths on stars, since
each ordered star has exactly two possible initial sets.
