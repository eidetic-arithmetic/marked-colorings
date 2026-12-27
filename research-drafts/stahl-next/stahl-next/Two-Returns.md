# Two low comparisons force too many losses

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## At least 54 if a matching retains at most eleven

Let $D$ be a multiset of five-sets on twelve points. A perfect
matching retains occurrences containing no matched pair. Suppose
that whenever a matching retains at most eleven, its retained
list contains a **layer**. To make a layer, omit one pair, mark
one end of each remaining pair and take all ten transversals of
those five pairs choosing exactly two marked ends.

**If any matching retains at most eleven, then $|D|\ge54$.**
This applies to deficits of $W+3$ intersecting families for
arbitrary nonnegative integral weights of sum $W$ by the
[eleven-loss classification](Eleven-Deficits.md#the-bounds).
We strengthen the [successive comparisons](Layer-Return.md#using-the-change-twice)
by using two low comparisons simultaneously.

Suppose $|D|\le53$ and choose a minimum matching $M$ retaining
a layer $F$. Use the [labeling and three matchings](Matching-48.md#three-averages-around-a-layer)
$A,B,C$. Average each letter over permutations of the five
oriented pairs and exchanges of the spare ends. The orbit sizes
are $120,60,20$ respectively. Every distinct translate in a given
orbit has the same number of preimages. Write $m_X$ for the total
count retained by $X$. The counts from $F$ are $2,4,1$ respectively.

## A bonus at ten

Suppose $M$ retains just ten. A translate $X$ of $A$ or $B$
has $m_X\ge12$ by the [layer comparison](Layer-Return.md#the-change-of-reference).
For a translate $X$ of $C$, if $m_X\le11$ there is only one
possible layer. Indeed it can have no new member retained by
$M$, and may leave at most one retained member of $F$ uncovered.
Of the $6\cdot32$ choices, exactly one meets both conditions.
It contains the retained member of $F$ and nine sites outside
the cube of $M$ containing one full old pair, two marked ends
and no spare point. Call this last type $Z$. Thus for $z_X$ the
number of retained occurrences of type $Z$, in all cases
$$
                            m_X+2z_X/9\ge12.
$$
Average over the three letters with weights $40,35,30$, including
the bonus for $C$. After subtracting $F$, the requirement is
$$
                40\cdot10+35\cdot8+30\cdot11=1010.
$$
Each outside occurrence pays at most 23 including the bonus.
The [checker](two_returns.py) verifies this on all 600 outside
sites using the common denominator $9\cdot120$.
But $43\cdot23=989$.

## Testing one extra at eleven

Now the minimum is eleven. At $M$ we have $F$ and an extra $e$,
possibly a repeated member of $F$. Its orbit is specified by
$(a,z)$, the numbers of marked ends and spare points selected.
The checker verifies transitivity on each type. We eliminate
types in the order of the tables below, at **every** reference
matching and for every choice of its layer.

Let $H$ denote the known eleven occurrences. At a translate $X$
of $A$ or $B$, $m_X=11$ would require a layer $G$. Every member
of $G$ retained by $M$ must occur in $H$. Subtract these members
once each from the occurrences of $H$ retained by $X$. At most
one may remain. If one remains it is the extra at $X$, so in the
coordinates of $G$ it cannot have a type already eliminated.
When none remains impose no condition on the unknown extra.
Try all layers, using $m_X\ge12$ when none works and $m_X\ge11$
otherwise. For $C$ use just $m_X\ge11$ for now. Denote these
200 bounds by $b_X$.

### Certifying the bounds

Let $J$ consist of $H$ and any further forced occurrences outside
the cube of $M$. Write $r_X(J)$ for its count retained by $X$.
For nonnegative integer prices $p_X$, put
$$
 K=\max_{s\text{ outside }M}\sum_{X\text{ retaining }s}p_X,
 \qquad
 \Delta=\sum_X p_X\big(b_X-r_X(J)\big)-(53-|J|)K .
$$
All remaining occurrences are outside $M$. Thus $\Delta>0$
is impossible. The [price file](two_returns.txt) gives one
row per use, ordered within $A,B,C$ by lexicographically
sorting the matchings written as increasing lists of increasing
pairs. First take $J=H$.

| Extra type | $\Delta$ |
|---|---:|
| $(2,0)$ | 24,898 |
| $(2,1)$ | 49,980 |
| $(3,0)$ | 24,799 |
| $(1,1)$ | 29,071 |
| $(3,1)$ | 24,881 |

## Why two low translates must coexist

For each remaining type when reached, every translate of both
$A$ and $B$ has bound twelve. In particular $(0,1)$ is
eliminated before $(4,1)$. Under the original weights $6,3,2$,
the extra pays exactly five on average and each outside site
pays $12/5$. Therefore
$$
 6(12-2)+3(12-4)+2(\mathbb E m_C-1)
 \le 5+\tfrac{12}5(53-11).
$$
It follows that $\mathbb E m_C\le11.9$. At least two of the
twenty distinct translates have count eleven.

For each such translate $X$ try every layer $G_X$ compatible
with $H$ as above, this time without type exclusions. Record
$U_X$, the sites of $G_X$ outside the cube of $M$, and $d_X$,
the number left over from $H$ at $X$ after subtracting its
overlap with $G_X$. For distinct translates $X,Y$ we must have
$$
 d_X+r_X(U_Y\setminus U_X)\le1
$$
and the same inequality with roles exchanged. Indeed the
additional sites on the left are outside $M$ and do not
belong to $G_X$. For every pair passing both tests use the
price inequality with
$$
                       J=H+(U_X\cup U_Y).
$$
The union uses just one occurrence of each forced outside site,
including shared ones. Test one representative of each pair
of options under the group fixing $e$. This action preserves
$F$ and the three orbits of test matchings.

| Extra type | Options | Incompatible pair orbits | Priced pair orbits | Least $\Delta$ |
|---|---:|---:|---:|---:|
| $(0,1)$ | 28 | 7 | 15 | 22,336 |
| $(0,0)$ | 40 | 3 | 9 | 7,592 |
| $(5,0)$ | 40 | 3 | 9 | 7,592 |
| $(1,0)$ | 28 | 5 | 17 | 38,102 |
| $(4,0)$ | 28 | 4 | 18 | 40,221 |
| $(4,1)$ | 28 | 7 | 15 | 21,104 |

This exhausts the extra types and proves the bound.

## Replay

Run `python3 -B two_returns.py` with assertions enabled. Only
Python's standard library and the local layer and matching
definitions are required. To discover prices independently,
`--generate /tmp/other-prices.txt` uses SciPy to maximize
the priced requirement with $K\le1$, scales by 100,000 and
rounds. The integer test runs on the result in either mode.
