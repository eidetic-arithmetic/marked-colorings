# Paying for a colored site carrying several winding obstructions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Partially color the five-sets of twelve points with three colors,
different on disjoint sites. Suppose every six-set contains a
colored site, each active miss has a private four-face, and
**each inactive miss has at most five disjoint misses**.
Use the [closed-walk test](Unrestricted-Rows.md#a-test-on-labeled-pairs)
at the inactive misses.

**There are at least 90 misses if at most one inactive miss
fails the closed-walk test.** More generally this holds with
any number of failures if all their
[two-star configurations](Opposite-Stars.md#the-only-shape-at-the-threshold)
can use the same colored five-set $F$ as the set of leaves.
For a one-edge star, either endpoint may be chosen as center.

The argument admits $F$ into the graph together with the
inactive misses. This may destroy the simultaneous replacement
condition even at graph edges not touching $F$. We bound the
total cost of those lost replacements by counting from the
opposite endpoints.

## Adding the colored endpoint

Assume fewer than 90 misses. With no failures the
[closed-walk theorem](Unrestricted-Rows.md#a-test-on-labeled-pairs)
already applies. Otherwise adjoin the common $F$ to the family
of inactive misses to obtain $\mathcal F$ of size $m\le90$.

At a failing miss $C$, let $s,t$ be the centers and $X,Y$
the corresponding leaf sets with $X\cup Y=F$. Use the
[charges with a single exception](Opposite-Stars.md#one-colored-site-carries-the-obstruction)
so the charge at the labeled pair $st$ is one. At all other
inactive misses use the ordinary closed-walk construction.
At each blank pair the charge is still its triple bit with
**some** common labeled neighbor. Indeed at a failing miss a
blank $sx$ with $x\in X$ can use any $y\in Y$, since both
$sy,xy$ are labeled and neither is $st$. The case $ty$ is
symmetric.

The graph $R$ consists of the usual
[square edges](Cone-Squares.md#the-two-global-identities)
between inactive misses, and one extra edge from each failure
to $F$. We have $PRP^{\mathsf T}=0$ and odd interlacing in
every order. To check the extension of the square argument,
in its directed matrix $W$ put $W_{C,F}=1$ at failures and
put its row at $F$ equal to zero. The triple equation on each
inactive row holds including the new entry. The square fillings
at colored opposite sites are unchanged, so the extra bit
contributes only through this triple equation. At active misses
the private transitions are as before, and the exclusion of
edges with active endpoints uses only the indicated common
labeled neighbor at a blank pair. Thus the same obstruction
chain and boundary calculation give the two identities for
$W+W^{\mathsf T}$ on the enlarged family.

Delete stars with zero row in $RP^{\mathsf T}$ as in the
[exact multiplicity argument](Unrestricted-Rows.md#multiplicities-one-through-three),
keeping $\mathcal F$ fixed. The identities persist. Each site
other than $F$ now has degree at most five unless it was a
failure, when its degree is at most six.

## Local bounds without complete replacement

At a vertex $D$ let $G_D$ be its graph of unused pairs on
the seven exterior points, and set
$$
                 K_r=\{x\notin D:D-r+x\notin\mathcal F\}
                  \qquad(r\in D).
$$
These sets contain no triple inducing an odd number of edges of
$G_D$ by the matrix identity. Let $u_D$ count edges not covered
by the five sets, meaning contained in none of them.
With the notation of the
[multiplicity argument](Unrestricted-Rows.md#multiplicities-one-through-three)
put
$$
 L_D=\sum_T t(T)(2-t(T))+\sum_{r\in D} c_{G_D}(K_r),\qquad
 E_D=z(G_D)-311-\tfrac52 L_D ,
$$
where the first sum runs over exterior triples.
At an isolated vertex take $L_D=0$, $E_D=-311$.
The path count using the actual $K_r$ requires no covering
assumption. Thus $\sum_D L_D\le2N$ for $N$ the number of
ordered pairs in $\mathcal F$ meeting once. Winding and the
[Johnson spectrum](Cone-Spectrum.md#the-upper-bound-from-the-johnson-scheme)
give
$$
 41580\le311m+5N+\sum_D E_D
       \le361m+25m^2/24+\sum_D E_D .
$$
At $m\le90$ this requires $\sum_D E_D\ge652.5$.

Here are the needed local upper bounds, writing $d$ for the
degree in $R$.

* For $d\le5$, $E_D\le20u_D$. For $d=6$ and $u_D\le1$,
  $E_D\le4$.
* If $G_D$ is a star of $d\le5$ edges and $u_D=0$, then
  $E_D+20d\le59$.
* Regardless of $u_D$, the upper bounds for $d\le1,2,12$
  are respectively $-146,-36,105$.

The [exact check](one_defect.py) repeats the
[seven-point calculation](Unrestricted-Rows.md#local-calculation)
retaining each possible union after five steps, including
dominated ones, to find the worst cost at each uncovered count.
The resulting maxima of $6E_D$ in increasing order of $u_D$
starting at zero are
$$
 \begin{array}{c|rrrrrrr}
       d\le5 &0&87&240&303&360&588&\\
       d=6 &24&12&168&312&261&246&552 .
 \end{array}
$$
With no restriction on $u_D$ just use five times the cheapest
single-set cost. For stars with full coverage use the original
minimum with coverage. Run `python3 -B one_defect.py` here.

## Paying at the other end

Consider an uncovered edge counted at $D$, with opposite
endpoint $C$ and unused pair $ij$. For each $r\in D$ at least
one of $D-r+i,D-r+j$ is in $\mathcal F$. These five distinct
members and $D$ are all disjoint from $C$.
If $C\ne F$, then $C$ must be disjoint from $F$, since it
has at most five disjoint misses. Moreover the entire graph
of unused pairs at $C$ from **all** its disjoint partners
in $\mathcal F$ has exactly six edges, namely $ij$ and one
edge from each $r\in D$ to $i$ or $j$. Only $ij$ can see
every other edge unless the six edges form a star. In
particular the following properties hold.

* Every vertex $D$ disjoint from $F$ has $u_D\le1$. If a
  replacement fails at $D$ with opposite endpoint $C\ne F$,
  then $C,D$ would be disjoint five-sets within the seven
  points off $F$, impossible. The sole possible failure
  is at the edge to $F$.
* A vertex $C\ne F$ responsible at the opposite end for two
  or more lost replacements has all six partners in a star
  of unused pairs. In this case $C$ was not a closed-walk
  failure, whose original five partners form two stars with
  no common point. So $C$ is not adjacent in $R$ to $F$,
  $u_C=0$, and $G_C$ is itself a star with at most five edges.

Pay 20 for each uncovered edge at vertices meeting $F$ other
than $F$ itself. This covers their $E_D$ since all failures
are disjoint from $F$. Charge the payments to the opposite
vertices $C$, all disjoint from $F$. There are at most 21
such vertices. For a vertex charged at most once, its own
$E_C$ plus payments received is at most 20 if it receives
no payment or has $u_C=0$. In the remaining case it receives
one payment and has an edge to $F$ with a failed replacement.
The six-edge description at $C$ then includes the two
original stars and their center pair. Only the center pair
sees all other edges because both stars have leaves. Thus
the opposite edge failing at $D$ would require $D=F$, whose
losses are treated separately. This rules out the remaining
case. For a vertex charged at least twice its own $E_C$ plus
payments received is at most 59 by the star bound.

It remains to count the possible multiple charges. On the
seven-point complement $V$ of $F$ put
$$
             j_x=\#\{r\in F:F-r+x\text{ is a miss}\}.
$$
For each closed-walk failure $C=V\setminus\{s,t\}$ its two
nonempty stars force $1\le j_s,j_t\le4$ and $j_s+j_t=5$.
Indeed $F-r+s,F-r+t$ are both disjoint from $C$, exactly
one missed for each $r$. For a multiply
charged $C=V\setminus\{x,y\}$ the six partners form a single
star including $F$. Hence one of $j_x,j_y$ is five and the
other zero. All five disjoint misses are already accounted for.

Let $n$ count the points with $1\le j_x\le4$. We have $n\ge2$.
The degree at $F$ is at most $\lfloor n^2/4\rfloor$, since
each of its edges corresponds to a pair summing to five
between the two classes $\{1,2\}$ and $\{3,4\}$ of counts.
There are at most $\lfloor(7-n)^2/4\rfloor$ multiply charged
vertices. Thus
$$
        \sum_D E_D\le420+39\lfloor(7-n)^2/4\rfloor+E_F.
$$
For $n=2$ this is at most $420+234-146=508$. For $n=3$ it
is at most $420+156-36=540$. For $n\ge4$ it is at most
$420+78+105=603$. All contradict the required $652.5$,
proving the theorem.
