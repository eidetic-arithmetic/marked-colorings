# Two doubles and three units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A [minimum-mass first failure](heavy.md#theorem) at rank five
cannot have weights **$2,2,1,1,1$**. This removes one of the
two weight patterns at mass seven with a double. The main
observation is that the two payments at a double can each be
used to repair a separate site.

## Three arbitrary losses at three marks

Take $m\ge17$ ordinary points and three marked points $T$
of arbitrary nonnegative integer weights of total $w$. The
price **$m-5+w$** for demand $1+e(S)$ persists with **any
three unit losses**, allowing repetitions.

Here are the details extending the
[three ordinary holes argument](ordinary-holes.md#a-separate-symbol-for-a-missing-site).
Suppose $p+2+w$ names suffice, $p=m-8$. Ignore the damaged
ordinary five-sets and take one name on each remaining ordinary
site. Write $P(A)$ for the chosen names off $A$. For a pair $E$
let $\lambda(E)$ count the losses at $T+E$. Then
$$
                     |P(E)|\le p+1+\lambda(E).
$$
Apply [growth](sparse-growth.md#theorem) first on the ground
off each point with excess at most three, then on the full
ground with excess zero. This gives
$$
          |P(\{v\})|\le p+2,\qquad |P(\varnothing)|\le p+3 .
$$
It works even with all three losses at one top site.

Take one symbol for each damaged site with fewer than three
marks. Use the signs from its ordinary trace, as in
[the separate symbol rule](ordinary-holes.md#a-separate-symbol-for-a-missing-site).
Neither sign can coexist with its opposite on a nonempty
face. With no such sign at $(A,B)$, all columns on either
exact side of size three or four are intact.

Use [the one-symbol comparisons](two-short-lists.md#comparing-the-columns)
on disjoint four-sets with equal ordinary lists and no damage
sign. Every four-set still has a triple intact in the first
column, since only three sites can be damaged. Thus equality
requires common size at most $p$. At equality $p$ we get
one direction of $*$, constant on fixing either four-set.
At a four-set and a triple with no damage sign, common size
is again at most $p$. At two triples of common size $p+1$
there is no extension giving $*$, since the omitted name
would be in all columns on both sides.

For clarity, use [the dual cells](three-marks.md#one-extra-symbol)
and cones as usual. If neither side contains a retained
ordinary site, a side of size at least five gives a cone
since every six-set contains a retained site. At small faces
without a cone and total size $s\ge5$ the common ordinary
size is at most $p+1$ unless the previous comparisons already
give a better bound. Indeed size $p+2$ would require a top
loss on every pair inside each side, at least four losses.
Thus the checks at $s=8,7,6$ are unchanged, and at $s=5$
the common size including $*$ is at most $p+2<m-s$. At
$s\le4$ it is at most $p+3<m-s$. The target uses at most
$p+3+1+3=m-1$ symbols. This contradicts
[alternating parity](rainbow-pairs.md#counting-interlacing-pairs).
The ordinary coloring and marked stars give the upper bound.

## Repairing a double in two steps

At five positive marks, $n\ge20$, suppose a unit $z$ centers
a class with exactly two exceptions and a double $y$ centers
two classes each with exactly two exceptions. In a minimum-mass
saving with maximal classes **this is impossible**, whatever
the other weights.

Both exceptions at $z$ are
[originally ordinary](two-exception-units.md#checking-the-exceptions).
Erase its class and unit and repair one of its exceptions $E$.
If tight, select a site $E-u+z$ outside both intended classes
at $y$. This is possible since the five choices miss $y$,
and each of those classes has only two exceptions. Take a
name there outside the palette at $E$, give it $E$ and drop
all its sites disjoint from $E$. These contain $z$ and lie
outside the erased class, so the unit pays, exactly as in
[ordered repair](repair.md#ordered-repair). A slack $E$
needs no action. Only the other originally ordinary site
can be short.

Now erase the classes at $y$ one at a time with a unit each.
At the first step repair one of its two exceptions $D$.
Choose any $v$ of weight zero in $D$, possible since at most
three positive points remain off $y$. The site $D-v+y$
is intact. If $D$ has no spare name it has at most its
demand, so at least **two** names on $D-v+y$ are absent at
$D$. Use one outside the other class at $y$, leaving that
class unchanged. Transfer and pay for drops as before.
The second step needs only one name outside the palette at
its chosen exception. The selecting site through $y$ is
still intact, since every possible loss so far misses $y$.
This argument pays for one deletion even at a site already
short. Each of the three erasures therefore leaves at most
one further loss. Three marks remain, contrary to the preceding
price.

## Forcing the three classes

Suppose the weights are $2,2,1,1,1$. The possible orders are
16 through 26 by the [lower cutoff](unpaid-fifteen.md#theorem)
and [rainbow ordering](rainbow-greedy.md#result).
In the [usual notation](no-triple.md#four-more-assignments-suffice)
we have $W=7$ and $k=f=0$. Indeed no Hilton–Milner center
is marked. A class with four common points of its exceptions
cannot have a [unit center](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
At a double there is only one other double, which by
[repair](repair.md#exceptions-through-a-common-trace) gives
at most one surviving exception, and that too can be repaired.

Thus we may use exactly the **mass-seven rows** of the
[assignment calculation](no-triple.md#replay). Its initial
tests only require these counts and the total weight. They
leave 480 rows, all with $n\ge18$. Write $j,d,a,u$ for the
original class counts, $c$ for small classes with two
exceptions, $r=j-c$, $\ell$ for long four-point lists,
$g$ for the three-exception lists among $d$ and $v$ for
those of length at least four among $d$.

Assign at most the weight at each marked point from among
the $d+c-g-v$ two-exception lists and, for $n\ge20$, also
the $g$ three-exception lists. At most one unit can pay
by [the two-exception test](two-exception-units.md#result)
and [the short-list test](two-short-lists.md#applying-the-result-to-unit-centers).
If there were at most four assignments the previous calculation
would already exclude the profile. Thus both doubles and a unit
pay in full. If $g=0$ and $n\ge20$ the three classes just
excluded are present.

Run `leancap-run python3 -B two_doubles_five.py` to check
the remaining arithmetic. The [checker](two_doubles_five.py)
uses the same deletion test raising the assignment limit to
five. At twelve also apply the
[mixed matching bound](mixed-lists.md#theorem) with
$g'=g\mathbf1_{n\ge20}$. When there are enough classes,
besides the five paid assignments delete the cheapest $n-12$
unassigned lists. In total these require at most
$$
 q=\max(0,n-12+5-u-(a-\ell+d+c-g-v)-g')
$$
long lists and at most $u+2(n-12+5-u-q)+g'$ individual
losses. Indeed no long list is assigned and all $u$ singletons
can be taken since $u<n-12$. There are 158 remaining splits.

### The final restriction

Delete all $u$ and any $h$ classes among the $a$, choosing
short lists first. Delete their ordinary centers and pad with
ordinary points to $m=n-u-h\ge12$. Put $l=\max(0,h-a+\ell)$.
There are at most $u+2(h-l)+(m-4)l$ losses. In the
[restricted charge count](triple-mass.md#two-further-charges-under-restriction)
retain the extra charge $(\ell-l+g+2v)\delta_m$. This leaves
57 splits, of which 50 have $g=0,n\ge21$.

In all seven others the last restriction is to fourteen
points and has less than eight units of slack. Each of the
$r$ small classes can retain at most $558$, eight above
triangle size. Thus each exceeds triangle size and has
[three exceptions on the original ground](projection.md#theorem).
Move just one to a star in the
[sorted comparison](triple-mass.md#using-the-two-charges-together).
At $n=19$ we have $r=3$ and at $21\le n\le26$ we have
$r=2$. On $s=9+r-1$ points the allowance
$$
             u+2(a+d+c)+g+3+(s-6)\ell+(s-5)v
$$
is strictly below 85 for $s=11$ and 126 for $s=10$.
This excludes all seven splits and proves the result.
