# Sharing one column across incident active rows

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## A saving at a common split

Use the [matching accounting](Singleton-Exteriors.md#matching-charges)
under the exterior condition, with at most 89 misses. Our estimates
for a family use only swaps that preserve the exterior classes.
Use the same-class erasures throughout and reverse at type $421$
for the two smaller classes as there. Extra cross erasures below
are only taken when the unique third point is paired to a true
preserving swap. In particular the estimates allow further
swaps outside the family when only same-class erasures are
used there. All charges over the allowance are in units of
$1/600$.

To check the erasure convention, consider two unmarked
active rows in the
[incomplete-row proof](Isolated-Exteriors.md#an-erasure-with-incomplete-rows).
If either has an unequal omission and exchanges in the
third class, this exchange is the required preserving swap.
Both disagreements therefore cancel. Otherwise both
disagreements vanish when the columns are colored. For a
blank column $B+j$ the endpoints of its blank pair at each
active row have equal missing colors. Hence the exchanged
point and $i$ have the same missing color at both rows,
since the exchanged points have the same opposite palette.
This is the endpoint check with the same actual or virtual
witnesses as in the cited proof.

Fix a matching. Let $D$ be a transversal, and consider a retained
active edge $C=D-i$ with $i$ paired to $j$ outside $D$.
For a direct omission $ij$ of different classes, a disagreement
at a third-class $q$ paired to $x\in C$ has colored columns
$$
                       D^c-q,\qquad D^c-j-q+i.
$$
This is the [two-by-two table](Active-Erasure.md#checking-the-tables)
with $B=D^c-j-q$. **The first column is independent of the
incident edge at $D$.** Thus any number of these disagreements
with the same $D,q$ cost at most one column mark in total.
The row marks are retained as usual, including on rows whose
disagreements use a shared column. Flag charges do not change.

In particular take a family of preserving swaps as in the
[product](Pair-Graph-322.md#the-component-and-its-two-lower-bounds).
At $C$ write $P_i$ for the classes, using decreasing size order.
For $p\in P_i$ put
$$
              d_p=|\{x\in C:C-x+p\text{ is in the family}\}|.
$$
At $D=C+p$ consider the omission of $p$ and $v\in P_j$,
$j\ne i$. In the family the edges at $D$ of this same
ordered pair of classes are the present edge and the edges
$D-x$ for which $x$ is among the $d_p$ points and paired
to a point of $P_j-v$. Indeed at $D-x$ the old $p$ is
replaced by $x$ in the class, with other classes preserved.
In the opposite direction every such incident edge gives
a swap. So if $N$ such other edges occur, charge $1/(1+N)$
to each of the $1+N$ edges for each common third-class
disagreement.

For every charged omission we specify which endpoint $D$
to use. The rule is the same on all the edges in its group.
A discount already available simultaneously to that whole
group can still be used before making the fractional charge.
Any additional coincidences across groups only reduce costs.
These observations apply to each matching separately, before
the usual conditional average over uniform bijections from
the five points of $C$ to the remaining exterior points.

## Two triples and a singleton

Consider a preserving product of type $331$ in which $P_2$
is fixed. Let $L$ be the number of singleton choices.
In the product the singleton moves in a block $U$ of size
$L$, with every possible singleton present. Write $b=L-1$.
For $n\ge2$ and $0\le d\le n$ put
$$
       h_n(d)=\frac1{\binom n2}
            \sum_{j=0}^2\frac{\binom dj\binom{n-d}{2-j}}{1+j}.
$$
This is the average share when the two other members of
the omitted class are paired among $n$ positions, $d$
of which give other incident edges.

**The excess at a member, averaged over its product, is
bounded as follows.** Average the entries on the right
over the members, using each member's own $d_p$.

| $L$ | Bound |
|---|---:|
| 1 | $6514-\sum_{p\in P_1}g_1(d_p)$ |
| 2 | $1978-\sum_{p\in P_1}g_2(d_p)$ |
| $\ge3$ | $-1766$ |

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $g_1(d)$ | 0 | 720 | 1380 | 1980 | 2520 | 3000 |
| $g_2(d)$ | 0 | 540 | 1040 | 1500 | 1920 | |

For an omission containing the singleton, use the endpoint
adding that singleton. For each of the other nine cross
omissions use the endpoint adding the point of $P_1$.
First use direct choices throughout. As in the
[true swap count](Active-Erasure.md#savings-on-a-component),
a disagreement at $q$ needs no mark when paired directly to
an $x$ with a preserving swap to $q$. Across a group above,
the existence of this swap is unchanged since it is in the
third class, by product independence. The same simultaneous
discount works for the singleton in the third class. In this
last case we also erase the row mark, since this is its only
disagreement.

For the six omissions containing the singleton the eighteen
possible disagreements now cost at most
$$
        18h_5(b)-\frac35 h_4(b)\sum_{p\in P_1}d_p               \tag{1}
$$
in the original units, for $b\le1$. Indeed a true swap to $p$
can occur for three choices of the omitted member of $P_2$,
and specifying that swap leaves four equally available
positions for the two other members. For the nine omissions
between the triples the charge is at most
$$
           3\sum_{p\in P_1}\left(h_5(d_p)-\frac b5 h_4(d_p)\right),   \tag{2}
$$
omitting the second term at $b=0$. There is also a saving
of $9b/5$ in erased row marks besides the six same-class
erasures.

At $b=1$ use also the
[extra reversal](Terminal-Accounting.md#a-reversal-using-the-true-singleton-swaps).
The row omits the singleton and a point of $P_1$, while
the other point of $U$ is paired to $P_2$. On the two
incident edges the triple classes of their omitted partners
are different. Thus both sharing groups in (1) have size
one on this event. The reversed edge loses no other discount
since its original disagreements are at $P_2$. The newly
covered disagreement on the other edge was paired to a point
of $U$, so had no true swap to $P_1$. Hence the further
saving of 216 still applies. This argument uses no condition
on inactive substitutions.

Adding (1) and (2), subtracting the erasures, multiplying by
600 and subtracting the allowance 6086 and the extra reversal
saving gives the two tables. For $b\ge2$ ignore true swaps
to $P_1$. Then (1) costs at most $18h_5(2)=18\cdot19/30$.
The nine omissions in (2) cost at most $9(1-b/5)$ and save
$9b/5$ in row erasures. Thus even at $b=2$ the total is at
most
$$
         600(18\cdot19/30+9-18\cdot2/5-6)-6086=-1766.
$$

## A four-class and a pair

Consider a preserving product of type $421$ with no singleton
swap. Only sharing at the endpoint adding a member of $P_2$
will be needed. The first class may vary freely.

**The excess is at most**
$$
                        2674-\sum_{p\in P_2}g(d_p)
$$
per member, averaged over the product, where

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $g(d)$ | 0 | 1800 | 3000 | 3900 | 4680 | 5400 |

To prove this, fix $p\in P_2$. Keep the first four plus
one savings of [the true swap count](Active-Erasure.md#savings-on-a-component)
for paired swaps to $p$. These give $600d_p$ over the
omissions involving the singleton, since they concern four
direct choices and one reversed choice.

For each of the four omissions of $p$ with a point of
$P_1$ there is one disagreement, at the singleton. If it
is paired to one of the $d_p$ positions, the reversed
incident edge already marks precisely the common column.
Otherwise divide the cost across the incident edges paired
into $P_1$. The $d=d_p$ positions receive a random $d$-set
of the remaining five points. Thus for one such omission
the average cost is at most
$$
           a_d=\frac1{\binom5d}
                   \sum_{j=0}^3
                    \frac{\binom3j\binom1{d-j}}{1+j}.
$$
The three available members of $P_1$ give sharers, the
other point of $P_2$ is neutral, and subsets containing the
singleton contribute zero. The table is
$g(d)=600d+2400(1-a_d)$.

In particular **if the pair factor has at least four members,
the charge is negative on average**. Regard the possible
exterior pairs as the edges of a connected graph on their
support, with $f$ edges and $n\le f+1$ vertices. At an edge
$uv$ the two counts are $\deg(v)-1$ and $\deg(u)-1$.
Thus the total discount over the factor is
$$
         \sum_v\deg(v)g(\deg(v)-1)
           \ \ge\ 3600\sum_v(\deg(v)-1)
           \ \ge\ 3600(f-1)>2674 f
$$
for $f\ge4$. With three edges only a path on four vertices
can have positive average excess, at most 274. With two
edges the bound is 874. All estimates leave the ordinary
inactive savings intact.
