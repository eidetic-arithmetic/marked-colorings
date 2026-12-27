# Switching the most frequent omission at thirteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two bounds for arbitrary multisets

Let a multiset of $L$ five-sets on twelve points have minimum
retention **thirteen** on a perfect matching. A matching retains
a site if it contains no pair of that matching. Call a matching
retaining thirteen occurrences tight. Some tight matching has

* at most **eight** occurrences omitting each edge if $L\le57$,
* at most **nine** occurrences omitting each edge if $L\le58$.

The same matching works for both applicable conclusions by
minimizing its maximum omission count $k$. No hypotheses on
the generation of the sites are needed.

## How many central switches must cost extra?

Suppose $k\ge9$ at 57 or $k\ge10$ at 58. Name the most
omitted edge $i$ and call the other five ordinary. The main
list consists of the $k$ occurrences omitting $i$. There are
$b=13-k$ extras, of which $b_j$ omit ordinary edge $j$. In
particular $2b<k$. Use the [signed counts](Simultaneous-Pairings.md#the-signed-counts)
$w,q,W,S$ on the full list and put $P=3W+S$.

Re-pairing the ends of two edges $u,v$ can remove either sign
product class among the sites using both. Write $r_{uv}$ for
the larger class size. The same $r_{uv}+e_{uv}$ occurrences
enter under either switch, with $e_{uv}\ge0$. With $A$ the
number of occurrences containing exactly one full pair and
$E=\sum e_{uv}$, the [switch count](Nine-Omissions.md#the-switch-budget)
and [simultaneous inequality](Simultaneous-Pairings.md#proof-by-two-opposite-choices) give
$$
 4A=130+W+2E,\qquad P+6E\le24L-99\cdot13\le H,
$$
where we take $H=81$ for $k=9$ and $H=105$ for $k\ge10$.
Let $T$ be the largest integer at most $(H-P)/6$ with
$130+W+2T$ divisible by four. We need $T\ge E$.

Use the [sixteen classes of five signs modulo reversal](Eight-Omissions.md#removing-repetitions-on-the-main-list).
Project each main occurrence to its class and each extra to
the two classes obtained by forgetting the sign at $i$ and
filling its missing ordinary sign with equal weights. The
same Fourier inversion gives $16a_x\le13+P/3$ for every mass
$a_x$. Thus each main multiplicity is at most two for $H=81$
and at most three for $H=105$.

Orient the main occurrences individually. Write $m_j$ for the
smaller multiplicity of the two signs at $j$ on the main list.
If $e_{ij}=0$ then every switch removing a largest class at
$i,j$ gives a tight matching. Its two new omissions together
contain exactly the $k+b_j$ occurrences previously omitting
$i$ or $j$, since any incoming occurrence uses both new edges.
One new omission has to reach $k$. Since $2b_j<k$, only the
side carrying a strict majority of the main list can do so.
Consequently
$$
           m_j\le b_j,\qquad
           2m_j\le b_j\quad\text{if } w_{ij}=0.
$$
Indeed in a tie both switches remove a largest class. Each
extra omitting $j$ joins the main majority for exactly one of
the two switches.

Minimize the number of violated coordinates over all orientations
of the main occurrences, fixing one by global reversal. Call
this minimum $d$. At least $d$ distinct central pairs require
positive $e_{ij}$, so $d\le T$.

## An ordinary switch and two charges

At an ordinary pair $u,v$ consider each switch removing a
largest class of size $r=r_{uv}$. Let $n$ extras be removed,
and let $o_l$ count surviving extras omitting $l$ for each
ordinary $l\notin\{u,v\}$. If
$$
                     r+\max_l o_l<k
$$
and $e_{uv}=0$, only $i$ can reach $k$ in the resulting tight
matching. Indeed the two new omissions together have size
$b_u+b_v<k$, and no other ordinary omission can reach $k$
even with all $r$ incoming occurrences. So at least $r-n$
incoming occurrences must omit $i$. Put $t_{uv}$ equal to
the largest such requirement over the qualifying switches,
or zero if there are none. The incoming list is common to the
two switches, justifying the maximum in a tie.

Every such replacement has one full edge, say $u$, and two
empty edges $v,i$. It enters only at $uv$ and $ui$.
Following the [two-capacity argument](Fifty-Five.md#a-necessary-test-without-choosing-the-signs),
designate $r_{ij}$ incoming occurrences at each central pair
and one extra at each of $d$ distinct central pairs with
positive excess. Discard an ordinary row if its excess is
positive or if it needs any undesignated occurrence. At most
$T-d$ rows are discarded, since an undesignated replacement
can serve only one ordinary pair. Hence the sum of the
$\max(0,10-T+d)$ **smallest** $t_{uv}$ must be at most
$\sum_j r_{ij}+d$.

## Finite check

The [checker](thirteen_switches.cpp) marks the orbit of each
main multiset under the $5!$ permutations and sixteen translations
of the sign classes. Each extra is specified, modulo reversal,
by its omitted coordinate and four ordinary bits after fixing
its central bit to zero. This gives 80 choices with repetition.
Only even products and omissions of the extras enter the tests.
The bound $S\ge15$ used for early rejection holds because in
every partition the three $q$ values sum to an odd number, so
their maximum signed score is odd and at least its mean zero.

| $k$ | Main orbits | Main multisets | With extras | $P\le H$ | $d\le T$ | Final |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 467 | 536,640 | 858,168,540 | 27,997 | 372 | 0 |
| 10 | 1,915 | 2,416,856 | 169,592,400 | 433,672 | 4,154 | 0 |
| 11 | 3,655 | 5,095,376 | 11,842,200 | 56,411 | 940 | 0 |
| 12 | 6,801 | 10,003,396 | 544,080 | 4,342 | 258 | 0 |
| 13 | 11,811 | 18,373,616 | 11,811 | 459 | 16 | 0 |

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra thirteen_switches.cpp -o /tmp/thirteen-switches
leancap-run /tmp/thirteen-switches
~~~
