# The last six pairs on eleven retained points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

A [minimal improvement below 27](two-loss.md#theorem) has **at least
twelve points** left after deleting the ordinary Hilton–Milner
centers and their colors. This holds with or without the smaller-trace
constraints.

By [returning a point to ten](return-ten.md#theorem) we need only
exclude eleven. Write $U$ for the eleven retained points. There are
at most nine removed centers (at most six without marks), at most
three of them with exceptions
internal to $U$. The [center graph](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers)
gives loss at most 29 on $U$. Every regular class has a maximal
[regular completion](nonstar-ten.md#restriction-while-preserving-diversity)
on $U$, of size at most 92. Here regular means diversity at least
two. We use the [list of 293 types](eleven.md#all-large-nonstars)
for sizes at least 68.

## One marked point

Write $x$ for the mark. Five regular classes would have to pay at
least $330+120-29=421$ units. Enlarge all five to regular completions
and select four by [largest gain on positive demand](one-eleven.md#selection-and-two-stopping-rules),
breaking ties by largest such gain outside $x$. With $i=0,1,2,3$
already chosen, the next gain is at least
$\lceil(421-92i)/(5-i)\rceil\ge73$. Use the same
[placement tests](one-eleven.md#bounds-during-placement), **omitting**
the test requiring essential members outside every star. A star
could be affordable at loss 29. The penultimate relaxation to a
star with $t$ exceptions uses budget $29+t$. With two colors left
discard a support having more than $96+29$ sites on some nine
points. With one left use vertex cover on the positive support,
charging an additional loss for every double demand.

If a Hilton–Milner color remains, its center is $x$ and its exception
$A$ is [intact](three-loss.md#what-survives-deletion). On the five
four-sets inside $A+x$ the original palette consists of just that
color by [ordered repair](center-loss.md#a-forced-loss-at-each-neighbor).
These sites account for four losses. Credit the color throughout
$U$ and set the remaining demand on these five sites to zero. We
have 325 positive sites with 20 double demands at $x+T$ for $T$
disjoint from $A+x$. Four regulars must pay $345-25=320$ units.
Again take completions by largest gain, with the same tie rule.
The next gain for $i=0,1,2$ is at least
$\lceil(320-92i)/(4-i)\rceil\ge68$. Every later size is at most
the first gain plus five since the initial support omits only five
sites. Use vertex cover for the last color.

| Regular colors | Prefix counts after one, two and three choices | Last-color tests |
|---|---|---|
| 5 | 18 → 19,406 → 5,522,487 | 6,042 |
| 4 | 1,675 → 709,542 → 25,872 | 25,872 |

The first row omits 62 prefixes rejected on nine points. Both
rows fail even with an unrestricted last color.

## Four unmarked colors

Complete the four classes and take a largest one $A$, of size at
least $\lceil301/4\rceil=76$. Some other completion $B$ of size
at most $|A|$ has at least $\lceil(301-|A|)/3\rceil\ge70$ members
outside $A$. Place these [as at eleven](eleven.md#placing-two-families).
On $R=\binom U4-(A\cup B)$ use [deletion to a bipartite graph](eleven.md#finishing-with-two-unrestricted-colors)
with budget 29. Of 113,010 pairs just six pass, with $|R|$ equal
to 155 three times, 158 once and 168 twice.

## Charging unserved triples to the removed colors

For each surviving pair, keep the first two completions as upper
bounds and return to the **actual** last two classes. For every site
of $R$ paid by either, choose one paying label. Drop exactly the
sites of $R$ paid by neither. Branch on these possibilities under
the disjointness constraints. In particular when paying a site with
its only remaining label, drop all its neighbors with that same
singleton list. Keep both label choices and the drop branch even
when the residual graph admits a two-coloring.

Maintain pools $P,Q$ of **all** four-sets in $U$ meeting the sites
already assigned to the respective labels. Thus the pools contain
the actual restrictions, including members in $A\cup B$. At any
node set
$$
 H=\{\text{drops so far}\}\ \cup\
 \left(\binom U4-(A\cup B\cup P\cup Q)\right),\qquad h=|H|.
$$
These are certain holes in the actual restricted palette. Reject
$h>29$. For $27\le h\le29$ call a triple $T\subset U$ bad if

* each of $P,Q$ lacks some four-extension of $T$, and
* more than $29-h$ members of $A-(B\cup P\cup Q)$ avoid $T$, and
  likewise with $A,B$ reversed.

No remaining class can serve $y+T$ at **any** removed center $y$
when $T$ is bad. For either of the last two, serving it means that
every assigned site meets $T$, putting every extension into its
pool. For the first, serving it would lose all the indicated sites
private to $A$ outside $H$, exceeding the total budget of 29.
The second has the same obstruction.

At least $h-26$ distinct sites in $H$ must be internal exceptions
since at most 26 are original losses. An internal exception $E$
at $y$ requires at least
$$
 1+\#\{T\text{ bad}: T\cap E=\varnothing\}
$$
removed colors. Indeed every $y+T$ in this count is loss-free and
missed by the class at $y$. Only another removed color can pay
there, spending its unique external exception. All these sites
are distinct even across different internal exceptions, since
each contains exactly one removed point. Thus the sum of the
$h-26$ cheapest costs over $H$ is at most six. Costs can be
truncated at seven for this test.

No branch survives. This last step allows arbitrary intersecting
families in both remaining positions. The first two completions
need only bound their actual restrictions from above.

## Replay

Run `leancap-run bash replay-return-eleven.sh`. The marked tests
use [one_eleven.cpp](one_eleven.cpp) in `retained` mode and
[return_hm.cpp](return_hm.cpp). The unmarked test in
[return_eleven.cpp](return_eleven.cpp) visits 299,603,212 nodes in
the first two-color test and 2,151,724 in the six searches with
pools. It uses the same packing bounds in both tests.
