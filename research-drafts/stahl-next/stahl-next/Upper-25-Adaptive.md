# Forcing a payment by reserving four rows

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure at rank five, take a deficient
four-set without a five-extension choice. On the opposite ground
after singleton deletion write $l$ for the order, $a$ for
the weight, $T$ for the multiset of sizes of the $t$ remaining
prescriptions and $z$ for the number of unprescribed names.
Then
$$
             3\le a\le5,\qquad 1\le t-a\le3.
$$
The case $t=a+1$ requires $a=4$ and $l=15,16$.
At $l=14$ only $a=3$ and $T=23444,24444$ are possible.

The proof leaves 27 numerical profiles before the
[two-column majority theorem](Two-Column-Majority.md#paying-down-to-two-distinct-marks),
24 after it. They are necessary conditions at a single
deficient four-set. We first show how a bound that falls short
of excluding the cover can force some of the unprescribed
names to pay weights at their own centers.

## The sum of the smallest signed counts

Take the [completions and shortfall budget](Upper-25-Quartic-Budget.md#orders-and-weights-after-the-deletion).
Thus $z+t=l-5+a$, with at least $1+e_y$ prescriptions through
each point $y$. Reserve any four prescriptions. Assign every
other prescription to an arbitrary point in it, at zero cost.
Choose $j$ unprescribed names with specified centers, with a
bill listing their exceptions, meaning members avoiding their
center. Put $b=z-j$.

Fix $s\in\{10,11,12\}$. Suppose that on **any** $s$ points
the bill together with the extensions of the four reserved
prescriptions is insufficient for a saving of one name at
demand one plus arbitrary nonnegative integral point weights.
This hypothesis depends on the types of the chosen names and
the four reserved sizes. It allows changing $s$ and the four
reservations for each possible list of types.

Let $c_y$ be the number of assignments at $y$, including the
unreserved prescriptions. Put $x_y=c_y-e_y$. The total is
$$
                    \sum_y x_y=t-4+j-a=l-9-b .
$$
On any $s$-set $S$ we have
$$
                      \sum_{y\in S}x_y\ge s-8-b .                \tag{1}
$$
Indeed replace the assigned names by full stars, losing at most
the billed exceptions. Drop the four reserved names as well.
Give the $b$ other names the help of $(x_y)_+$ extra stars at
each $y\in S$. These names together must meet demand one plus
weights $(-x_y)_+$, up to the indicated losses. The hypothesis
gives $b+\sum_S(x_y)_+\ge s-8+\sum_S(-x_y)_+$.

Sort the signed counts increasingly. If the entry in position
$s+1$ were positive, (1) on the first $s$ would imply total at
least $l-8-b$, one too many. The first $s$ entries are therefore
nonpositive. They include all negative entries since the total
weight is at most six. Thus
$$
                \sum_y(e_y-c_y)_+\le u=b+8-s .                  \tag{2}
$$
In particular $u<0$ is an immediate contradiction.

## Which payments are forced

Suppose $0\le u<a$. Write $f$ for the number of unreserved
prescriptions of size at most $u+1$. **At least $a-u-f$ units
can be paid by the $j$ chosen unprescribed names alone**, each
name paying one unit at its own center.

To prove this, first pay as many of these units as possible.
Assign the $f$ short prescriptions next. If more than $u$ units
are still unpaid, protect any $u+1$ of them. Every other
unreserved prescription has a point outside their support.
Choose that point as its center. The protected units have
survived, contradicting (2). The order matters here. We choose
the protected units **after** assigning the short prescriptions.

Write $q=t-a$, so that $z=l-5-q$. The useful threshold is
$k=4-q$. If we can pay $k$ units with unprescribed names,
do so and charge the corresponding exceptions. For this second
argument use the original prescriptions afresh, forgetting which
were reserved. The number of unprescribed names left is $l-9$.
Of the remaining $a-k=t-4$ units, pay as many as possible
using distinct incident prescriptions. There are at most
$$
                    4+\delta(t-4)
$$
prescriptions left, where $\delta$ is the [Hall deficiency
bound](Upper-25-Quartic-Budget.md#orders-and-weights-after-the-deletion).
Indeed the degrees in the prescription list still dominate one
plus the current weights.

Ignore the remaining unpaid demand above one. If a cycle has
an internal edge in every surviving prescription and every
charged exception, its stable sites are covered by just $l-9$
names, contradicting Schrijver. Use the
[linear forest schedule](five.md#a-general-cycle-lemma) on
the smallest $4+\delta(t-4)$ sizes in $T$ and on the exceptions.
The actual remaining prescriptions can only be larger after
sorting, with dummy rows added if fewer survive. Hitting a
common subset of several exceptions suffices for all of them.

## Six size categories

Choose a maximum-degree center of each unprescribed completion
above triangle size and let $g$ count its exceptions. Use the
[exception size table](link.md#keeping-the-number-of-exceptions-in-the-price-table)
with the [tail graph proof](heavy.md#two-four-sets-suffice-above-triangle-size)
and [fourteen-point case](fourteen-centers.md#four-large-classes-on-one-matching).
There are five types of assignments. Smaller families have the
triangle bound and need no assignment. In the table $I$ denotes
an individual five-set, $Q$ all sites through a particular
four-set and $D$ all sites through a particular triple.

| Type | Condition | Bill on $s$ points | Sets to hit on a cycle |
|---|---|---|---|
| 1 | $g=1$ | $I$ | $I$ |
| 2 | $g=2$ | $2I$ | $2I$ |
| 3 | $g\ge3$, common four-set | $Q$ | $Q$ |
| 4 | $g=3,4$, no common four-set | $4I$ | $D$, or $3I$ if $l\le15$ and $g=3$ |
| 5 | $g\ge5$, no common four-set | $Q+I$ | $D$ |

For type 5 use [the longer list calculation](projection.md#longer-lists).
The entire list shares a triple, and all but at most one share
a four-set. Use Hilton–Milner size for type 1, $T_4(l)$ for type 2
and the largest size with the indicated intersection and length
in [the table generator](link.py) for types 3 through 5.

For ten and eleven points count every entry of the bill and
all extensions of the four reserved prescriptions. Take the
bill to be insufficient at fewer than 126 and [85](losses-eleven.md#theorem)
entries, respectively. At ten each complementary pair requires
a loss. At twelve use the [mixed matching table](mixed-lists.md#theorem)
on the total number of four-sets, the reserved pairs and triples,
and the individual sites. It leaves at most nine entries on one
matching, where [ten are necessary](ten-losses.md#theorem).
A list whose defining set is absent from the chosen points
may be padded by a dummy list of the indicated size.

## Replay

Run `leancap-run python3 -B upper25_adaptive.py`.
The [checker](upper25_adaptive.py) begins with
[the signed center counts](Upper-25-Center-Restriction.md#compatibility-between-prefixes).
Use [order seventeen](Seventeen.md#theorem) to require $l\ge14$,
[the bounds on shortfall](Upper-25-Shortfall.md#five-shortfall-units)
and [the interval test](Opposite-Intervals.md#result). This leaves
98 profiles.

For each profile enumerate all six category counts satisfying
the shortfall budget. Choose prefixes in orders $12435,12345,12354$
of the five assignable types. Try each $s$ and every choice of
the four reserved sizes. A negative $u$ in (2) suffices.
Otherwise, when the lower bound $w=a-u-f$ reaches $k$, take
every possible multiset of $w$ types within the chosen prefix.
Some $k$ of these must pass the cycle schedule for each such
multiset to certify a contradiction. For type 4 at $l=14,15$
try all splits between the two cycle charges. A profile is
eliminated only if every affordable category count gives a
contradiction.

The 27 surviving profiles are given as $(a,T)$. The replay
also gives the number of surviving category counts on each line.

| $l$ | $t-a=1$ | $t-a=2$ | $t-a=3$ |
|---:|---|---|---|
| 14 | | $(2,4444)$, $(3,23444)$, $(3,24444)$ | |
| 15 | $(4,34444)$, $(4,44444)$ | $(3,24444)$, $(3,33444)$, $(3,34444)$, $(3,44444)$ | $(3,222444)$ |
| 16 | $(4,44444)$ | $(3,34444)$, $(3,44444)$, $(4,224444)$ | $(4,2222444)$ |
| 17 | | $(3,44444)$, $(4,234444)$ | $(4,2223444)$, $(4,2224444)$, $(4,2233344)$ |
| 18 | | $(4,244444)$, $(4,334444)$ | $(4,2224444)$ |
| 19 | | $(4,344444)$, $(4,444444)$ | |
| 20 | | $(4,444444)$ | |
| 21 | | | $(5,22244444)$ |

Finally [payment down to two marks](Two-Column-Majority.md#paying-down-to-two-distinct-marks)
excludes the all-four profiles at $t-a=2$ with $l=3a+8$.
These are precisely the entries at fourteen with weight two,
seventeen with weight three and twenty with weight four. This
proves the theorem.
