# Three unit centers with six positive weights

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

At $n\ge17$ take a minimum-mass saving for $1+e(S)$ on five-sets
with **six positive weights**. Suppose each of three distinct
unit marks centers a maximal class with all its exceptions
through a four-set off the center. The remaining three weights
are arbitrary. Then **at least one of these four-sets consists
entirely of marked points**. In particular there is a saving
at the same weights with a unit Hilton–Milner center. Indeed
[keeping the survivors](repair.md#keeping-the-surviving-exceptions)
at an entirely marked trace leaves at most one exception and
zero would permit erasure.

Write $I=\{a,b,c\}$ for the three units, $T$ for the remaining
marks, and $W$ for the sum of the weights on $T$. Let the
classes be $F_i$ with traces $Q_i$. Suppose each trace contains
an originally ordinary point. We use the price with
[omitted lower traces](three-traces.md#theorem) on $m=n-3$
ordinary points including $I$.

## Three different traces

Use [simultaneous minimization](distinct-traces.md#preserving-three-classes-while-transferring-exceptions)
through (2) there. This part only needs the ordinary point
in each trace and equality of weights at the three erased
centers. In detail, each class needs two surviving leaves
by [repair](repair.md#exceptions-through-a-common-trace).
Another selected class serving its anchor off its own
center would have to contain both the anchor and a surviving
extension off that center, forcing equal traces. Thus
transfers can shorten the three lists to marked survivors
while retaining the full pairs through their centers and
traces. At a survivor with leaf $j\in I$ the class $F_j$
misses the site by equality with the anchor palette.

Erase the three classes with their units. At any site the
unit of an erased center pays its membership or, if it is
a surviving leaf of another list, the membership from that
list. There is no repetition since a leaf and site determine
the trace. All remaining losses are at $Q_i+t$ with $t\in T$.
For $|Q_i\cap T|=0,1$ this is just one lower trace. For
$|Q_i\cap T|=2$ it is at most one unit at a single top
site. A trace containing $T$ contributes no losses.
The three-trace price excludes this saving.

## Repetition away from the full set of retained marks

Write $Q_a=Q_b=Q$. For $|Q\cap T|\le2$ the following earlier
arguments apply directly.

* If $Q_c=Q$, use [up to two retained marks](equal-traces.md#up-to-two-retained-marks-in-the-four-set).
  That part takes the three units off and uses respectively
  simultaneous repair, the omitted triple or the omitted
  pair of columns. All three comparisons are for arbitrary
  $W$. The bound $W\le5$ there is needed only later in the
  treatment of the special point.
* If $Q_c\ne Q$ and $Q$ misses $T$, this is exactly the
  [internal-center theorem](internal-units.md#result).
* Otherwise with $Q_c\ne Q$ use [keeping the third trace short](six-traces.md#keeping-the-third-trace-short)
  through the end of the [one-retained-mark comparison](six-traces.md#a-repeated-trace-with-one-retained-mark).
  To specify the scope, shortening at $c$ uses the ordinary
  point of $Q_c$, and the payments at $a,b$ use equality
  **only at unit leaves**. A shortened site at $Q_c+t$
  needs only inclusion of the anchor palette, even at a
  heavy $t$. The anchor for a trace $B+s$ has $w_s+1$ or
  more remaining names. All comparisons use the individual
  sizes $1+w_s$, $p+1+w_s$ and the total $p+2+W$, with
  $p=m-8$. The top losses have total at most three, with
  the one-pair argument if concentrated. Thus neither the
  number of heavy retained marks nor their sum enters these
  sections.

## Repetition at all three retained marks

Let $Q=T+v$ with $v$ originally ordinary. We give a different
repair for this case. The only possible survivors at $a$
are the two extensions by $b,c$, and both are needed.
Thus the three sites $Q+i$ with $i\in I$ have identical
tight palette $L$ of size $W+2$. It contains $F_a,F_b$.

If $Q_c\ne Q$, then $F_c$ cannot be in $L$, by comparing
$Q+a,Q+b$. Consequently $Q_c$ misses $Q$ since $F_c$ misses
$Q+c$ and has all its full pairs. First keep just the marked
survivors at $c$. As in the different-trace case, the two
classes at $a,b$ cannot serve the anchor off their centers,
so their exception and full-pair conditions persist. Applying
the same necessity of the two survivors at $a$ again gives
the common palette $L$, still excluding $F_c$.

Now erase all three classes and units. Let $r=2$ or $3$ be
the number with trace $Q$. If $r=2$, an exception of $F_c$
with leaf $i=a,b$ is paid by the unit at $i$, since $F_i$
misses the anchor at $c$ and hence misses the exception by
equal weights. Its other exceptions all have the single
ordinary four-set $Q_c$ as lower trace. None of these
exceptions contains $c$.

Use the [multiple repair rule](multiple-repair.md#a-counting-rule)
at $Q$ with all $W+2-r$ surviving names of $L$. When $r=3$
take also one name outside $L$ at $Q-v+a+b$, possible by
demand $W+3$, and attach it to $\{a,b\}$. Thus the list has
length $W$ in either case. The initial deficits on extensions
of $Q$ come only from this group. In the different-trace
case all drops contain $I$ and so cannot use a unit already
paying for an exception of $F_c$.

The only remaining damage besides the possible lower trace
$Q_c$ is at most one loss per top pair containing $v$.
This contradicts the [star price](three-traces.md#theorem).
All possibilities have been excluded.
