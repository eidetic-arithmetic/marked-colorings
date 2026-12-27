# Three marks with missing columns at specified ordinary traces

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $m\ge14$ ordinary points and three marked points $T$ of
arbitrary nonnegative integral weights of sum $W$. The ordinary
trace of a site is its set of ordinary points. A lower trace is
an ordinary triple or four-set. Call a site $T+E$ with $E$ an
ordinary pair a top site.

For demand $1+e(S)$ on five-sets the price **$m-5+W$** persists
under either of the following changes.

1. **Three traces.** Omit every site on each of $l$ specified
   lower traces. Allow $3-l$ units of loss anywhere at the top
   sites, even with repetitions.
2. **A star.** Omit every site on one lower trace. At every
   top site whose pair contains a fixed point $v$ allow one
   unit of loss.

The upper bound uses ordinary coloring and marked stars.
The proof also applies to subsets of these omissions. In
particular a single triple can account for three different
two-mark columns.

## Two palette estimates

For a proper coloring of all five-sets of $N\ge13$ points
write $r=N-6+t$ for the number of colors and $b$ for the sum
over points of the positive excess of the number used off that
point over $N-6$. We use the following implications.

| Hypothesis | Conclusion |
|---|---|
| $b=0$ | $t\le1$ |
| $b\le N-10$ | $t\le2$ |
| $b\le N$ | $t\le3$ |

The first is [palette growth](palette-growth.md#theorem).
For the others let $H$ count cores of size at least three,
a core being the intersection of the sets with a given color.
The [core count](palette-growth.md#common-points-of-a-color)
gives
$$
                 3H\ge(t-2)N+12-2t-b .
$$
If $H\ge t+4$, delete a point losing at least $t-1$ colors
by averaging. If $h$ are lost, suppress another $t+4-h$
when positive, at most five, by prescribing consecutive pairs
in the remaining large cores. This leaves at most $N-10$
names on stable sets of $N-1$ points, contradicting Schrijver.
This excludes $t\ge5$ when $b\le N$ and $t\ge4$ when $b\le N-10$.

For $t=3$ and $b\le N-10$ we have $3H\ge16$, leaving only
$H=6$. Those six cores have total size at least $28$, so at
most one has size three. Suppress all six on the full ground,
using the [cut test](five.md#a-general-cycle-lemma) in order
of increasing size. Each step with a core of size $k$ has
fewer than $2k-2$ preceding edges. This leaves $N-9$ names,
again impossible.

For $t=4$ and $b\le N$ we have $3H\ge N+4\ge17$.
If $H=7$, the seven cores have total size at least $N+18\ge31$.
In increasing order the fifth has size at least four and the
last has size five, so the same test suppresses seven.
If $H=6$, the six have total size at least $N+16\ge29$.
At most one further core can have size below two, since the
large cores contribute at most 18 units above size two and
the required excess is at least 17. Use one pair, then the
six large cores, all but at most one of size five. Again
seven suppressions leave $N-9$ names. This proves the table.

## Ordinary lists

Suppose $p+2+W$ names suffice, $p=m-8$. Choose one ordinary
name per ordinary site. Write $P(A)$ for the choices used
off $A$. A top loss of $\lambda(E)$ permits
$$
                       |P(E)|\le p+1+\lambda(E).
$$

In case 1, off a point $x$ we have $N=m-1\ge13$ and
$b\le3\le N-10$. Thus $|P(\{x\})|\le m-5$, improved to
$m-6$ outside the endpoints of the damaged pairs. On the
whole ground $b\le 2(3-l)$. This gives $|P(\varnothing)|\le
m-3$ in all cases, $m-4$ if $l=2$ and $m-5$ if $l=3$.

In case 2 the same first estimate applies outside $v$. Off
$v$ we have $b\le N$, giving $|P(\{v\})|\le m-4$. Thus on
the whole ground $b\le m+1$. To see that $|P(\varnothing)|
\le m-3$ also here, apply the preceding proof with $N=m\ge14$.
For $t\ge5$ we still have $3H\ge(t-3)N+11-2t\ge3(t+4)$,
and a point losing at least $t-1$ exists. At $t=4$ the
required excess above two is at least $N+3\ge17$, just as
before.

## Signs

Use the [three-mark dual cells](three-marks.md#one-extra-symbol)
with $*$ and one symbol per omitted lower trace $D$. Its
positive sign is available at $(A,B)$ when $A\subseteq D$
and $B\cap D=\varnothing$, and the negative one by reversal.
As in the [separate symbol rule](ordinary-holes.md#a-separate-symbol-for-a-missing-site),
it never has both signs on a nonempty face, so its presence
gives a cone. The target has at most $m-1$ symbols by the
ordinary bounds.

At faces without any such sign the comparisons for
[$*$ in just one column](two-short-lists.md#comparing-the-columns)
apply. Indeed all single-mark columns on an exact side of size
four and all two-mark columns on an exact side of size three
are intact. Every four-set has at least one triple with the
first two-mark column intact since at most three triples can
be damaged. Thus common ordinary lists at sizes $(4,3)$ or
$(4,4)$ have size at most $p$. At equality on two four-sets
the orientation comparing their first single-mark columns is
constant on fixing either side. Two triples with common list
of size $p+1$ do not extend to such an oriented pair.

At total size $s\ge5$ with both sides of size at most four,
one side contains an intact pair. In case 1 there are at
least four pairs within sides, in case 2 one side has at
least three points. This gives the common bound $p+1$,
so the [size six through eight checks](three-marks.md#one-extra-symbol)
apply and at size five even $p+2$ including $*$ is less than
$m-s$. At size four one side has a pair losing at most one,
since two double losses are impossible. At size three an
ordinary bound $p+3$ suffices. If one pair loses three, use
the other side when it is a singleton outside this pair,
and an intact pair for a triple. At sizes one and two use
the singleton bound $m-4$ or the pair bound $p+4$.
In each case the common size including $*$ is less than
$m-s$. The alternating count gives the contradiction.
