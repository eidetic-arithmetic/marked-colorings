# A single opposite repetition does not suffice

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## At least two incidences

Consider the [remaining triple of aligned edges](Three-Partners.md#reduction-to-repetitions-of-a-single-color)
under six-set coverage, the two active hypotheses and at
most three inactive partners per inactive miss. Write
$$
           U=X\sqcup Y\sqcup K\sqcup\{j\},\qquad
           (|X|,|Y|,|K|)=(3,5,3).
$$
The miss $Y$ has the three inactive partners
$C_a=X\cup(K-a)$ for $a\in K$. Each pair $C_a,Y$ is
aligned with tips $j,a$ of colors $2,3$. Thus all of $X$
is good in $C_a$. Call $(a,y)$ a bad incidence if $y\in Y$
is bad for this pair.

**Below 90 misses there must be at least two bad incidences.**
The zero case is the [bound of 91](Triple-Witnesses.md#one-side-has-five-good-points).
Suppose there is just one, $(a_0,y_0)$, and fewer than 90
misses. We adapt the [two-layer matching](Triple-Witnesses.md#two-layers-matched-across-the-three-points).
The additional observation is that each failed test for a
pair of columns now costs a **distinct** miss.

## Counting the tests at the exchanged sites

Call columns in $Y-y_0$ ordinary. At an exchange cell $(x,y)$
use all the pairs $C_a,Y$ for which $y$ is good. There are
three choices at an ordinary column, two at $y_0$.
[Selection agrees](Twin-Witnesses.md#one-and-two-exchanges)
for these choices. Let $u,v$ count unselected cells in
ordinary columns and at $y_0$ respectively. Counting the
four bases and all fifteen cells gives at least
$$
                             19+3u+2v                          \tag{1}
$$
misses. Indeed each cell gives at least one, and at an
unselected cell the site from $Y$ and all those from the
participating $C_a$ are missed.

For $x\in X$, $p=\{y,w\}\subset Y$, $a\in K$ put
$$
                    W(x,p,a)=(Y\setminus p)+x+a .
$$
Use the same notation with $j$ in place of $a$.
Test a triple $(x,p,a)$ if both columns are good for $a$.
Thus twelve triples are untested, with $y_0\in p$ and
$a=a_0$. A test fails if $W(x,p,j),W(x,p,a)$ do not have
colors $2,3$ respectively.

As in the triple proof both cells $(x,y),(x,w)$ must be
unselected for a failure. Each column point is bad in
the exchanged set from $Y$ at the other cell, for that $a$.
There are at most two bad points in an aligned pair.
Consequently for fixed $x,a$ the failing column pairs have
maximum degree two and are supported on unselected cells
participating for that $a$. If $b$ tests fail in all and $d$
of these have $y_0\in p$, then
$$
                         b\le 3u+2v,\qquad d\le4v\le12.         \tag{2}
$$

In fact **every failure requires $W(x,p,a)$ missed**.
Choose the naming so that $y$ is ordinary. At the unselected
cell $(x,y)$ the site $F=Y-y+x$ has all three inactive
partners $E_a=C_a-x+y$ with the same tips $j,a$.
Each $E_a$ has just three good points because the other
two partners force two bad ones, repeating color 3.
The [different-color exclusion](Triple-Witnesses.md#when-the-second-side-has-a-different-repetition)
therefore requires the bad point $w$ of $F$ to repeat
color 3, since we are below 90. Its replacement by $a$ is
missed, as claimed. This supplies $b$ distinct misses
outside (1).

## Paying for the two omitted choices

Consider the same two layers of sites
$$
 \begin{aligned}
              L(x,p,a)&=(X-x)\cup p\cup\{a\},\\
              R(x,p,a)&=\{x\}\cup p\cup(K-a).
 \end{aligned}
$$
Each has 90 sites, separate from the earlier lists.
Every $L$ avoids color 2. Indeed take $z\in X-x$ and
an ordinary $t\in Y\setminus p$. The exchanged set from
$C_a$ at $(z,t)$ gives the disjoint witness
$\{x,t\}\cup(K-a)\cup\{j\}$ of color 2. This uses persistence
or the three ordinary good points on that side in the
unselected case.

Fix $x,p$. For each passing test $(x,p,c)$ the site
$W(x,p,c)$ of color 3 rules out this color at each $L(x,p,a)$
for $a\ne c$. If $h$ tests fail or are untested for $x,p$,
there are at most $\binom h2$ exceptions. When $y_0\notin p$,
this is at most the number $h$ of failures. When $y_0\in p$,
one test is untested and $\binom h2\le 3(h-1)/2$. Thus
at most $b+d/2$ sites $L$ lack a restriction to color 1.

For $R(x,p,a)$ either row $z\ne x$ with a passing test
$(z,p,a)$ restricts it to 1. If $h$ tests fail or are
untested at $p,a$ there are at most $\binom h2\le h$
exceptions, giving at most $b+12$ in all.

Match the layers using disjoint column pairs as before.
By (1) and (2), counting the distinct missed $W$ sites as
well, the total number of misses is at least
$$
       19+3u+2v+b+90-(b+d/2)-(b+12)
                 \ \ge\ 97-d/2\ \ge\ 91 .
$$
This proves the assertion.
