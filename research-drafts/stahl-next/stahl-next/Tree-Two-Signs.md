# The two-sign polynomial and a transfer from stars

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Disjoint assignments](Tree-Pfaffians.md#the-allocation-theorem) ·
[Point signs and tree signs](Tree-Point-Forms.md#agreement-of-the-two-signs)

## The polynomial on one path

Put $n=2m\ge4$, $k=m-1$ and $l=2k+1$. Take any two antipodal
signs $f,h$ on the middle sets. On each tree path classify
the steps as
$$
  A=\{\text{only }f\text{ changes}\},\qquad
  B=\{\text{only }h\text{ changes}\},\qquad
  D=\{\text{both change}\},
$$
or as changing neither. If some step changes neither, the
two-sign Pfaffian vanishes identically. Otherwise $|A|=2s$,
$|B|=2r$ and $|D|=2t+1$ with $s+r+t=k$, since each sign
changes an odd number of times. Set
$$
              \delta(P)=(-1)^{\#\{(b,a)\in B\times A:b<a\}}.
$$
This sign is invariant under cyclic shifts, since $|A|,|B|$
are both even.

Use the notation of the
[point forms](Tree-Point-Forms.md#a-positive-distribution-on-the-actual-paths).
Then on a path changing at least one sign at every step,
$$
           \mathcal P(xQ(f)+yQ(h))=4^k\delta(P)x^s y^r(x+y)^t .   \tag{1}
$$
In particular every monomial from $x^s y^{r+t}$ to
$x^{s+t}y^r$ has a nonzero coefficient of the same sign.

To prove this, in the case of an unchanged step take the
principal Pfaffian leaving that step in the matrix. Its row
vanishes. Otherwise rotate so that index zero, omitted in
the Pfaffian, lies in $D$. The rotation leaves the normalized
Pfaffian unchanged by the zero row sums and the even sign of
a cyclic shift of $l$ indices. In the expansion choose an
even subset of the remaining $D$ to join $B$ in the part for
$h$, and put the rest with $A$ for $f$.

Each such term has absolute numerical factor $4^k$ by the
[scalar calculation](Tree-Pfaffians.md#extracting-simultaneous-assignments).
If $h$ receives only $B$, the product of changes of $f$ has
sign $(-1)^{s+t}$. The product of changes of $h$ has sign
$(-1)^{r+\#\{(d,b):d\in D\setminus\{0\},\,b\in B,\,d<b\}}$
since its changes alternate. The extra exponent cancels the
inversions between $B$ and $D\setminus\{0\}$ in the shuffle,
and the normalization cancels $(-1)^k$, leaving $\delta(P)$.

For a chosen even subset $J$ of the remaining double changes,
moving those indices to the part for $h$ multiplies the sign
of the products of changes by
$$
              (-1)^{\sum_{i\in J}\#\{j<i:j\in A\cup B\}}.
$$
Indeed the ratio of the two changes at $i$ has this individual
sign up to one common factor, which drops out for even $|J|$.
This cancels exactly the change of shuffle sign due to moving
past single changes. What remains is the shuffle sign between
$J$ and the other double changes. Pair the $2t$ double changes
consecutively in their order. If any pair is split by $J$,
switch the first such pair to cancel opposite signs. Taking
either both or neither from each pair gives $(x+y)^t$, proving
(1).

## Two branches at a second point

Fix a point $p$ and let $f$ be its membership sign.
Write $\nu_p$ for the ordinary uniform law on ordered star
paths centered at $p$. Assume $k\ge2$. For each $q\ne p$
write $\nu_{pq}$ for the ordinary uniform law on paths with
point degrees $2k-1$ at $p$, three at $q$, and one elsewhere.
These trees have a central edge $pq$ and exactly two steps
missing $p$, both incident to $q$.

Take the cyclic interval between the two steps missing $p$
that does not contain $pq$, using the complemented continuation
of the sets past the end. Define $L(P)=0$ unless both of the
steps missing $p$ change $h$. If both change it, put $L(P)=+1$
when the color immediately after the first agrees with that
immediately before the second, and $L(P)=-1$ otherwise.

The exact transfer is
$$
     \sum_{q\ne p}\mathbb E_{\nu_{pq}}L
           =\frac{1}{2k}\mathbb E_{\nu_p}
                        \#\{\text{steps preserving }h\}.          \tag{2}
$$

Indeed average (1) with $x=1-y$ in the
[signed law](Tree-Retractions.md#a-uniform-projection-to-geodesics).
The answer is one for all $y$ by the
[Pfaffian identity](Tree-Pfaffians.md#extracting-simultaneous-assignments).
Only paths with $r=0,1$ can enter the derivative at zero.
The $r=0$ contribution is $-\mathbb E_{\nu_p}s$, since
$4^k\mu$ on the stars at $p$ equals $\nu_p$.
At $r=1$ the trees have the prescribed two high degrees.
Within each such class $4^k|\mu|$ equals $k\nu_{pq}$ by
the [point coefficient count](Tree-Point-Forms.md#agreement-of-the-two-signs).

For these trees the sign of $\mu$ equals the sign $\delta$
for the two membership signs of $p,q$, by comparing (1)
with the point calculation. This membership sign $\delta$
counts, modulo two, the $p$-only steps between the two steps
missing $p$ on the chosen interval. In the sign $\delta$
for $f,h$, one counts instead just those intervening steps
preserving $h$. Multiplying gives $L$ when both outer steps
change $h$. If either does not, the Pfaffian vanishes. This
proves (2).

## A quantitative consequence at failure

If there is no one-change geodesic, every star has at least
four steps preserving $h$. Indeed take the cyclic sequence
$g_i=f(X_i)h(X_i)$ on that star. The number of its changes is
the number of steps preserving $h$. If this is zero or two,
reading $g$ in steps of two gives a cyclic sequence having at
most four changes. Each change in the old sequence can appear
in just two comparisons in the new one.

In a cyclic binary sequence of length $2k+1$ with at most four
changes there are $k+1$ successive entries with at most one
change. This is immediate for a constant sequence, and otherwise
some adjacent two runs have total length at least $k+1$ by
averaging. But the sequence read in steps of two is, up to
overall sign, the coloring on the
[windows in the order of the leaves](Tree-Errors.md#what-the-stars-count).
This gives the required path by the
[tight-path equivalence](Two-Spare-Paths.md#a-tight-path-version).

It follows from (2) that for **every** $p$ the excess of
positive over negative outcomes in the experiment choosing
$q$ uniformly and then using $\nu_{pq}$ is at least
$$
                           \frac{2}{k(2k+1)} .
$$
