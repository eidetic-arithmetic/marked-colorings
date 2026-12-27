# A pair of deletions on five-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Seven units

Let $k\ge4$ and $n\ge2k$. On any three designated points put
nonnegative integer weights of total $W\le7$, and zero elsewhere.
The exact number of names for demand $1+e(S)$ on each $k$-set,
with disjoint palettes on disjoint sets, is
$$
                            n-2k+2+W.
$$
Here $e(S)$ is the sum of the weights in $S$. We use the
[criterion with varying ranks](Three-Columns-Anchors.md#a-criterion-with-varying-ranks).
The new ingredient is an obstruction on just one of the two lists.

## Pair deletion lemma

Let $d\ge9$. Partition all five-subsets of a $d$-set into $d+1$
nonempty classes. If every class has a transversal of size at most
five, some pair of points misses a member of each of at least $d-6$
classes. This does not require classes to be intersecting.

Suppose to the contrary that every pair kills at least eight classes,
where killing means meeting every member. Call the intersection
of a class its core. Let $h_x$ count cores containing $x$. On
deleting $x$ we retain $d+1-h_x$ classes, each with a member
avoiding $x$ and therefore surviving at least $d-6$ choices for
the second deletion. Thus
$$
 (d+1-h_x)(d-6)\le(d-1)(d-7),\qquad h_x\ge 3+5/(d-6)>3.
$$
Write $j=5-|\text{core}|$ for the deficit of a class and $D$ for
the sum of deficits. Then
$$
               b=\sum_x(h_x-4)=d+5-D\ge0.
$$

### A bound on the ground set

Call a point low if $h_x=4$. For a pair of low points the
number of cores containing both is at most the number of classes
killed by the pair without meeting their core. Indeed the two
points have only eight core incidences between them.

Let $M$ count all such kills outside the core, now over all pairs.
For each core containing $z$ low points use $\binom z2\ge4z-10$.
There are at least $d-b$ low points, each on four cores, so
$$
                    M\ge16(d-b)-10(d+1).
$$
A class of deficit $j$ contributes at most $j^2$. Fix one member
and remove its core. A killing pair outside the core contains
one of the $j$ remaining points $x$. Fix a member avoiding $x$.
The other point must be one of its $j$ noncore points.

Hit each nonsingleton class as follows. For $1\le j\le4$ take
one core point. For $j=5$ take a killing pair if one exists and
otherwise allow five points. Denote these allowances by $t$, put
$t=0$ for singletons, and set
$$
          u=d-\sum t,\qquad Q=\sum(j-t)=u-b+5\ge0.
$$
At least $u$ points remain, and all their five-sets are singleton
classes. Use $\binom u5=0$ for $u<5$. Thus $\binom u5\le d+1$.

The contribution to $M$ is at most $j+(25/3)(j-t)$ per class,
by the $j^2$ bound for $1\le j\le4$ and for $j=5,t=2$, and zero
when $j=5,t=5$. Consequently
$$
   6d-16b-10\le M\le d+5+(25/3)Q,\qquad
   5d\le16b+15+(25/3)Q\le16u+95.
$$
At $u=8$ already $\binom u5>(16u+95)/5+1$ and the gap
increases thereafter. Hence $u\le7$ and $d\le41$.

### Recompute the cores after deletion

If $h_x=4$, the classes surviving deletion of $x$ number $d-3$.
Every remaining point belongs to at least four of their **new**
cores since deleting it leaves at most $d-7$ classes. Their
deficit sum is at most $5(d-3)-4(d-1)=d-11$. Each still has a
transversal of size at most five, since $x$ can be discarded from
any old transversal. Hit all nonsingletons at cost at most the new
deficit, using one point for a nonempty core and at most five
otherwise. This leaves at least ten points whose $\binom{10}5$
five-sets must all be singleton classes, impossible for $d\le41$.

Thus $h_x\ge5$ everywhere and $D=5(d+1)-\sum_x h_x\le5$.
If every core is nonempty, each class of deficit $j$ has at
most $\binom{d-5+j}j$ members. This is convex in $j$ by Pascal's rule.
The chord from $0$ to $4$ gives
$$
       \binom d5\le d+1+\tfrac54\big(\binom{d-1}4-1\big),
$$
false for $d\ge9$ by $\binom d5=(d/5)\binom{d-1}4$.

An empty core therefore spends the whole deficit. There are $d$
singleton classes and every point is in exactly five of them.
The exceptional class has no killing pair, since $\binom{d-2}5>d$.
Thus every pair is in at most two singleton members, to kill at
least eight. Counting pairs gives $10d\le2\binom d2$, so $d\ge11$.
Off a five-point transversal of the exceptional class, all
five-sets of six remaining points are singletons. Any pair of
these points is in four such sets, a contradiction.

## Application to the anchors

The upper bound and the two smallest orders follow as in
[the three-unit argument](Three-Units-All-Ranks.md#theorem).
Rank four follows at arbitrary mass by the
[one-point count](Three-Columns-Anchors.md#a-criterion-with-varying-ranks).
Take $k\ge5$, $n\ge2k+2$ and $p=n-2k-1\ge1$. Suppose a saving
uses at most $p+2+W\le p+9$ names. For $k\ge6$ apply the criterion
with $h=5$. At $k=5$ the [preceding local bound](Three-Columns-Anchors.md#theorem)
already forces at least $p+9$ ordinary names, so we just need
to exclude the critical equality at the empty pair $a=b=4$.

The case $\min(a,b)=3$ is excluded there. For $a+b>8$ the
critical common list of size $p+a+b+1$ would already exceed
the entire palette. This leaves $a=b=4$. On $d=p+8$ free
points the first side partitions all five-sets by the chosen
name at their union with its anchor. A witness for the same
name on the other side gives a five-point transversal, because
the anchors are disjoint and both witnesses use only free points
besides their anchors. Adjoin any two free points and the three
marks to the opposite anchor. This site costs $1+W$, leaving at
most $p+1=d-7$ names on the first side off the pair. The
[pair deletion lemma](#pair-deletion-lemma) excludes equality
of the lists at size $d+1$.

For $k\ge6$ the criterion now forces at least $p+11$ ordinary names in the
specified union. This contradicts the palette bound and proves
the theorem.
