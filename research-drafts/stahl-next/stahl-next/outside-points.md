# When can a small marked palette be extended?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Finite order and the leading coefficient

In the [rank-independent optimization](radius-core.md#proof-and-finite-bounds),
let $k=s=r+1$. At a fixed order with marks the constrained minimum
$L_*$ always gives an upper bound on the true distance $R(n,e)$.
For a reverse bound, an arbitrary palette on the input already
has the right number of classes, but a smaller trace $T$ need not
have the required $|T|+e(T)-r$ colors accepting all its extensions.
For example an empty palette of families has no such acceptances at
a triple containing a unit mark in rank four. Optimality of a palette
would need to be used to deduce the constraints this way.

There is a simple exact variant for every finite order at $k=s$.
Use the same choices of $m,f$ and the same $b$ families. Omit the
lower constraints and minimize
$$
 \sum_{|T|\le s}
 (|T|+f(T)-r-c(T))_+\binom{n-m}{s-|T|}.
$$
Here $c(T)$ counts families containing every $s$-extension of $T$
on the chosen ground. The lifting construction realizes each value.
Conversely take $m=n$ with the given palette. Every smaller-trace
term then vanishes. In the constrained version that last step needs
a separate argument.

## Completing traces with the mark units

**Lemma.** Let $U$ have $m\ge2s$ points carrying integer marks $f$
of total mass $W$, and let $Y$ be a disjoint set of $y\ge W$ points.
Use $m-2s+1+W$ intersecting families of $s$-sets on $U\cup Y$.
The demand at $S$ is
$$
 \big(1+f(S\cap U)-|S\cap Y|\big)_+.
$$
Let $D_a$ be the total deficit on sets with $a$ outside points.
There are families on $U$ with the same number of colors and no
increase in $D_0$ whose total shortfall in smaller-trace acceptances
is at most
$$
 \left\lfloor\sum_{a=1}^{\min(y,s-1)}
     \frac{D_a}{\binom ya}\right\rfloor.
$$
In particular, when this bound is zero the constrained minimum on
the retained marks is at most $D_0$.

**Proof.** Give each mark unit a distinct outside point by a uniformly
random injection. Every smaller trace $T$ with positive acceptance
requirement has at least $a=s-|T|$ units on it. Complete it with the
images of a fixed choice of $a$ of those units. Keep every color at
the completed set and give it all $s$-extensions of $T$ on $U$.
Retain all original memberships inside $U$. Disjoint traces have
disjoint completions, so each enlarged color is intersecting. The
demand at the sampled set equals the acceptance requirement, and
each possible completion has probability $1/\binom ya$. Sum over
traces and use integrality. No independence between traces is needed.

## An explicit bound at rank four

**Theorem.** With arbitrary marks at rank four and base one,
$R(n,e)=L_*$ for $n\ge39$. In particular the true distance is then
unchanged under extending the weight vector by zeros. For unmarked
inputs equality holds at every order and stabilization holds by 17.

The [27-loss construction](triangle-radius.md) satisfies the smaller
constraints with no marks, so only $R(n,e)\le26$ requires proof.
Fill every star-contained class to a full star. At point $i$ there
can be at most $1+e_i$ stars, by [deleting a point and two extra
colors](two-savings.md#what-this-gives-for-a-single-saving).
Remove all stars. Put in $Y$ the points with $1+e_i$ stars, and
on the remaining ground $U$ put $f_i=e_i$ minus the number of
removed stars there. This is exactly the lemma's palette and demand.

If $m\le8$, put back enough points from $Y$ with one star apiece to
reach eight points, giving them mark zero. Restriction gives a
one-name saving with at most 26 losses there, contrary to the 35
complementary pairs. At orders nine through eleven use the
[exact marked lower bounds](two-eleven.md#theorem). Hence $m\ge12$.
Each surviving class on $U$ is a restriction of a nonstar and can
be completed to a nonstar by the [restriction lemma](nonstar-ten.md#restriction-while-preserving-diversity).
The [preliminary size and graph bounds](radius-core.md#residue-three)
therefore give $m\le19$, $W\le5$ and $m\le18$ if $W>0$.
Only these preliminary bounds are needed. The later first-failure
arguments would require extra minimality.

When $W=0$ there are no smaller constraints. Otherwise $y\ge21$.
The [five-loss theorem](four.md#theorem) gives $D_0\ge6$.
Thus $D_1+D_2+D_3\le20$ and each denominator in the lemma is at
least 21. This proves $L_*\le D_0\le R(n,e)$. In the unmarked
case one can always take $m=n$ directly. The [order reduction](three-loss.md#theorem)
for the constrained problem shows that $L_*$ is constant under zero
extension from 17 onward. This gives the asserted stabilization.

For smaller marked inputs there are two separate valid bounds.
Minimizing on all smaller orders and admissible marks **without**
the trace conditions gives a lower bound on $R(n,e)$, since the
original palette is one choice. The constrained minimum gives an
upper bound. Both optimizations reduce to at most 17 points, at
most two mark units, and at most one unit at 17, for any value
below 27. The [unrestricted theorem](distance.md#consequences-in-higher-ranks) now evaluates both
optimizations for every input by using zero retained marks.
