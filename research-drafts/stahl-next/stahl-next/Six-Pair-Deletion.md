# Six-sets with small transversals after a pair of deletions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $d\ge10$. Label all six-sets on $d$ points with exactly
$d+1$ names. Assume each name has a transversal of size at most
five. If every pair deletion leaves at most $d-8$ names, then
**$d\le66$** and **every point belongs to at least five cores**,
where a core is the intersection of all sites of one name.
No properness is required.

In particular, for $k\ge4$, $n\ge2k+59$, the price
of $1+e(S)$ at total weight $W\le8$ on at most three points is
$n-2k+2+W$. For $k=4,5$ this follows at arbitrary weight
by [the one-point count](Three-Columns-Anchors.md#a-criterion-with-varying-ranks)
and [the rank-five theorem](three-marks.md#theorem), respectively.
For $k\ge6$ a saving at eight would give
[the two equal lists](Anchor-Covers.md#consequence-at-eight-units).
The six-set list satisfies these hypotheses on
$d=p+9=n-2k+8$ free points. Indeed a witness of the same name
on the other side gives the five-point transversal. The bound on
$d$ is a contradiction.

## Leave the classes with five-point cores

For a labeling of the six-sets on $v$ points with $m$ names
write $j=6-|\text{core}|$ and $D=\sum j$. Let $z$ count the
classes with $j=1$. Assume again that each class has a
transversal of size at most five.

Hit every class with $j\ge2$, using one core point when possible
and otherwise five points. Each hit costs at most $5j/6$.
Let $w$ be the actual number of remaining points. Hence
$$
             6w\ge6v-5(D-z).
$$
At least $(v-w)/5$ classes were selected. Each other class has
at most one site on the remaining points, except the $z$ classes
which each have at most $w-5$ if $w\ge6$. Thus
$$
       \binom w6\le m-(v-w)/5+(w-6)z \qquad(w\ge6).       \tag{1}
$$

Suppose $m\le v+1$ and $D\le v+6$. Then $v\le6w+30-5z$, and
(1) gives
$$
                 \binom w6\le5w+25+(w-10)z .
$$
This forces $w\le8$. Indeed $9,10$ fail directly. For
$w\ge11$, use $z\le v+1\le6w+31-5z$ to get $z\le w+5$.
At $w=11$ the binomial exceeds $5w+25+(w-10)(w+5)$ and the
gap increases thereafter by Pascal's rule.

## Two applications

Return to $v=d$, $m=d+1$, and write $h_x$ for the number of
cores at $x$. Counting second deletions on one witness per name
surviving the first deletion at $x$ gives
$$
            (d+1-h_x)(d-7)\le(d-1)(d-8),
            \qquad h_x\ge3+6/(d-7)>3.
$$
If $h_x=4$, delete $x$ and recompute the cores on $v=d-1$
points with $m=v-2$ names. Each remaining point then belongs
to at least five cores, since deleting it leaves at most $d-8$
names. The transversals restrict and $D\le6(v-2)-5v=v-12$.
The preceding argument gives $w\le8$, yet $6w\ge v+60$.
Thus every original $h_x\ge5$.

Write $b=\sum_x(h_x-5)\ge0$. Now apply the argument on the
original ground, using *minimum* transversals in the hits.
We have
$$
         D=d+6-b,\qquad w\le8,\qquad d\le6w+30-5(z+b).
$$

Suppose $d\ge67$. This forces $w=7$ or $8$. At $w=8$,
$z+b\le2$. At least $28-3z\ge22$ six-sets on these points
must represent singleton classes. Their cores alone have
at least $132$ incidences against at most $40+b$.

At $w=7$, $z+b\le1$. With $z=0$ all seven six-sets are
singletons, with $42$ incidences against at most $36$.
So $z=1$, $b=0$ and $d=67$. All hit costs must be tight,
so every class hit has $j=6$ and minimum transversal size
five. All points have core degree five. On the seven points
at least five six-sets are singletons. Any pair is
in at least three of those singleton sets, since
each point is absent from at most one of them. This leaves
at most seven kills through cores, and the sole class with
$j=1$ can add at most one further kill. This contradicts
the required nine and proves the theorem.
