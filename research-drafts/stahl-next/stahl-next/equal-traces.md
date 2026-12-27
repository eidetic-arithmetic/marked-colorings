# Three equal four-sets among six marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a minimum-mass saving for $1+e(S)$ at $n\ge17$ with six
positive weights and mass at most eight, let $I$ be three
unit marks. There cannot be a common four-set $Q$ off $I$
such that each $i\in I$ centers a class $F_i$ whose exceptions
all extend $Q$. We may use maximal classes, so each $F_i$
contains all sites through $i$ meeting $Q$. In particular
the three classes are distinct.

The same exclusion holds if just two classes share $Q$,
$Q$ contains **all three marks outside $I$** and one
originally ordinary point, and the third class has its
own common four-set off its unit center.

Consequently if a first failure with weights $3,1^5$ admits
no saving at those weights with a unit Hilton–Milner center,
the assignments with four common points in the exceptions
use **exactly two four-sets** with multiplicities $2,1$ or
$2,2$. Indeed at least three centers are
[required](triple-units.md#result) and
[three distinct traces](distinct-traces.md#result) are impossible.

## Up to two retained marks in the four-set

Let $T$ be the three remaining marks, of total weight $W\le5$.
Put $m=n-3\ge14$, $p=m-8$. Erasing the three classes and
their units leaves $p+2+W$ names. The only possible deficits
are at extensions of $Q$.

* If $Q$ misses $T$, use [simultaneous repair](joint-repair.md#result)
  and [the compensated three-mark theorem](three-compensated.md#theorem),
  taking $H$ to include $I$ and one further ordinary point off
  $Q$, and choosing any ordinary triple $Z$ off $H$.
* If $Q=Z+3$ with $3$ the only mark of $T$ in $Q$, use
  that same theorem, omitting all extensions of $Q$.
* If $Q$ contains two marks of $T$, call them $1,2$.
  [The thin three-mark argument](thin-three.md#comparing-just-one-column)
  allows all sites of marked part $12$ to be missing.
  We can lose up to three names at one site with all marks,
  on the ordinary pair $R=Q-1-2$.

In the last case use [the ordinary bounds](three-compensated.md#bounds-on-ordinary-names).
The deficit of three at one pair is harmless. At total size
three, for $R$ opposite a singleton, the singleton is outside
$R$, so [palette growth](palette-growth.md#theorem) gives at
most $m-6=p+2$ names on that side. At total size two the
bound $p+4$ at $R$ suffices. At larger sizes one side always
has an intact pair. The core estimates need only total deficit
at most three. This gives the contradiction in all three cases.

## All three retained marks in the four-set

Write $Q=T+v$ and $I=\{a,b,c\}$, allowing a different
four-set $Q_c$ at $c$. For $i=a,b$ the other two centers are
the only possible leaves after
[ordered repair](repair.md#exceptions-through-a-common-trace).
Both must survive since $v$ is ordinary. Consequently the three
sites $Q+i$ have the same tight palette $L$ of size $W+2$
containing $F_a,F_b$. If $Q_c\ne Q$, then $F_c$ cannot
occur in $L$ since $Q+a,Q+b$ would force $Q_c=Q$.
Thus $Q_c$ misses $Q$ since $F_c$ misses $Q+c$.

In this different-trace case first
[keep the survivors](repair.md#keeping-the-surviving-exceptions)
at $c$. There are at least two, since $Q_c$ has at most
two originally marked points. As in
[the distinct-trace argument](distinct-traces.md#preserving-three-classes-while-transferring-exceptions),
neither of the other classes serves $Q_c+c$ off its own
center. Transfers preserve their exception conditions
and full pairs. Thus we still have the common tight palette
at all three $Q+i$, again called $L$, excluding $F_c$.
At any surviving leaf $i\in\{a,b\}$ of $c$, $F_i$ misses
$Q_c+i$ by disjointness from $Q+c$. This still holds after
the next operation, which preserves the palette at $Q+c$.

Choose center $a$ and [keep just its two survivors](repair.md#keeping-the-surviving-exceptions).
If either other class takes any transfers, its new exceptions
still extend $Q$, since a different $F_c$ is outside $L$.
Its full pairs through the center and $Q$
persist since all drops miss $Q$. The palettes at $Q+i$
are unchanged. Erase the three classes with their units.
A loss at an ordinary pair is now possible **only through
$v$ and is at most two**. Indeed each $Q+i$ retains at least $W-1$
names. At the other extensions of $Q$ only two erased
classes could have served.

We check the ordinary palette bounds needed for the
[three-mark construction](three-marks.md#one-extra-symbol).
Write $P(A)$ for the ordinary choices off $A$. Every triple contains
an intact pair, and two disjoint pairs cannot both suffer
losses. Thus at total sizes at least four the ordinary
bounds at equal lists hold as in the original proof.
At total size three a pair opposite a singleton has at most
$p+3$ names on the pair side, sufficient even with the extra
symbol. This bound also suffices at a pair opposite the
empty set.

The one- and two-mark comparisons are unchanged if all
three traces agree. Otherwise losses from $F_c$ on $Q_c+i$
with $i=a,b$ are paid by the unit at $i$ as just shown.
The only other possible losses from it are $Q_c+t$, $t\in T$.
The ordinary choice on $Q_c+c$ is still present at every such
surviving exception, by repair at $c$ and because the later
transfers at $a$ can only drop or add names from $L$.
More explicitly $Q_c+c$ misses $Q+i$ for any $i\in\{a,b\}$
outside $Q_c$, so it avoids $L$. Such an $i$ exists since
otherwise all survivors at $c$ would have leaves in $T$,
putting $F_c$ at $Q+c$ after keeping them.
Disjoint one- and two-mark sites through $c$ have a spare
name since neither other class can have exceptions there
and $F_c$ misses them. Thus
[the compensated comparisons](three-compensated.md#comparing-opposite-sites)
apply with $J=\{c\}$, taking $H$ to contain $c$ and avoid
$Q_c$. The separate bounds here replace only the estimates
on ordinary names.

### Deleting an ordinary point other than the special one

For every $x\ne v$ we have $|P(\{x\})|\le m-5$.
Indeed on the $N=m-1$ points left, each deletion leaves at
most $N-6$ names with just one exception allowed two more.
The [core bound](three-compensated.md#bounds-on-ordinary-names)
already gives at most $m-4=N-3$ before the deletion.
At equality there would be at least $3N-2$ total core size.
For $h$ cores of size at least three this gives
$$
                 3N-2\le2(N-3)+3h,\qquad h\ge6 .
$$
If $h\ge7$ delete a point losing at least three names
and suppress enough remaining large cores to lose seven
in total, at most four further suppressions, as in
[palette growth](palette-growth.md#common-points-of-a-color).
This leaves at most $N-10$ names on the stable sites of
$N-1$ points. If $h=6$ the six cores have total size at
least $N+16\ge29$. Prescribe an edge in each, beginning
with a smallest one. The [cut test](five.md#a-general-cycle-lemma)
applies since all but possibly the first have size five.
This leaves $N-9$ names on the stable sites of $N$ points.
Both cases contradict Schrijver.

In particular there are at most $m-2$ ordinary names overall.
Indeed only $p+2+W\le m-1$ are available. At equality
$m-1$, every point except possibly $v$ belongs to at least
four cores, giving at least $\lceil 2(m-1)/3\rceil\ge9$ cores
of size at least three. Delete a point losing four or more
names and suppress as before to lose nine in total. Five
further suppressions are possible, using
[four triples and one pair](palette-growth.md#common-points-of-a-color)
from the remaining large cores. This leaves at most $m-10$
names on the stable sites of $m-1$ points.

### Deleting the special point

We can arrange $|P(\{v\})|\le m-3$. Off $v$ an ordinary
site missing any one point of $I$ misses the corresponding
$Q+i$, so it uses only names outside $L$. On
sites using all three points of $I$ choose also from these
names whenever possible. If $b$ erased names belong to $L$,
there are $m-8+b$ remaining names outside $L$ and
$W+2-b\le7-b$ in it. If all sites requiring a choice in
$L$ have at least three names, $5-b$ fixed names in $L$
suffice to meet every such palette, using all if fewer.

Otherwise there is an ordinary site $D$ avoiding $v$ and
containing $I$, with at most two names remaining. It had
demand four, so at least two of the erased classes served it.
Thus at $Q+y$ for any $y$ outside $D$ and $Q$ there is at
most one loss, since those classes missed $Q+y$.

If $N-1=m-2$ ordinary names occurred off $v$, deletion of
each of these $N$ points would lose at least three names
and outside $D$ at least four. Indeed the two bounds after
deletion are $p+3=N-4$ and $p+2=N-5$. Thus the number of
cores of size at least three is at least
$$
                 (4N-5-2(N-1))/3=(2N-3)/3>7 .
$$
With nine or more such cores use the preceding deletion and
five suppressions, choosing the point outside $D$.
Exactly eight requires $N=13$. Then the core sum is between
47 and $8\cdot5+4\cdot2=48$. At least three of the four
smaller cores are pairs. Outside $D$ some point loses exactly
four names, since the five points of $D$ account for at least
fifteen of the 48 incidences. Deleting it leaves at least
four large cores and at least seven cores of size two or more.
We can therefore again suppress five further names. In all
cases we get at most $N-10$ names on $N-1$ points, impossible.

This gives the required special singleton bound. At total
size two with two singletons, at least one has the stronger
bound $m-5$. At total size one, even $m-3$ ordinary names
with the extra symbol give strictly fewer than $m-1$.
The alternating count completes the proof.
