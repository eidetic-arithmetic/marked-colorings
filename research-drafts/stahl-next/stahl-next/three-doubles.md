# At most two doubles

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) at rank
five, **at most two weights exceed one**. If there are two
then the weights are exactly **$2,2,1,1,1,1$**.
In particular every
assignment of a Hilton–Milner class or a large class with four
common points of its exceptions is at a unit. Indeed for a
double the former would require five further doubles, the
latter at least two, by [repair](repair.md#one-exception).

All weights are [at most two](no-triple.md#theorem).
With a double the [mass bound](double-ten.md#result) is nine
and at [five marked points](heavier-five.md#theorem) only
one double is possible. Thus it suffices to exclude three
doubles and three units, then two doubles and five units, on
$16\le n\le29$ points by [the order bounds](five.md#theorems).
We begin with three doubles.

## A unit Hilton–Milner center restricts all three doubles

Suppose a maximal Hilton–Milner class $H$ is centered at
a unit $x$. Write $B$ for the six marks, $E_i=B-i$ and
$P(S)$ for full palettes. The only exception of $H$ is $E_x$
and, by [one-exception repair](repair.md#one-exception),
$$
              P(E_i)\subseteq L=P(E_x),\qquad |L|=9,
$$
with equality at all units. At a double $y$ at most one
name of $L$ misses $E_y$.

We show that $y$ centers **at most one** maximal class
with four common points of its exceptions. Suppose two
such classes $F,G$ have traces $Q,R$. Write $a,b$ for the
other two doubles. As in [the fully paid case](multiple-repair.md#three-fully-paid-doubles)
the traces avoid the doubles. For each trace $Q$, the
extensions by $y,a,b$ have the same tight palette $L_Q$.
Distinct traces are disjoint and have disjoint palettes.
Both $F,G$ miss $E_y$ since their traces contain an ordinary
point.

If $Q$ contains a unit, $F$ serves $E_i$ for a different
unit $i$, so belongs to $L$. If $Q$ is ordinary,
[keep just the two survivors](repair.md#keeping-the-surviving-exceptions)
in $F$. This leaves $H$ unchanged since $Q+y$ misses $E_y$
and $H$ serves $E_y$. Now $F$ belongs to $L$ since $E_x$
contains $y,a,b$. Recompute the palettes after the change.
The same one-name bound holds since $H$ persists and the
weights are unchanged.

For $Q\ne R$, the procedure at either ordinary trace leaves
the other selected class unchanged. Indeed its old anchor
palette is disjoint from the processed one. The two anchor
palettes persist since any drops miss the processed trace
and involve only its own names, and additions only use
extensions of that trace. After any required shortenings both
classes are in $L$ and miss $E_y$, impossible.

### When the two traces agree

Only $Q=R$ ordinary remains. Shorten $F$ as above. This
may move extensions of $Q$ to $G$, preserving its trace,
its sites through $y$ meeting $Q$, and its membership on
the three double extensions. The palette there is still
$L_Q=\{F,G,h\}$ for some name $h$. Since $E_y$ misses $Q+y$,
the only name of $L_Q$ in $L$ is $F$. In particular both $G$
and $h$ miss $E_x$.

Erase $H,F,G$, the unit at $x$ and both units at $y$.
At $E_x$ the two $y$ units pay for $H,F$. Elsewhere possible
deficits are confined to extensions of $Q$. Give $h$ every
deficient extension where it is absent, dropping its old
uses disjoint from additions. A drop must contain $y,a,b$
and is not $E_x$. It is paid by a free $y$ unit since at
least one of $F,G$ served the extension causing the drop
and therefore missed this site. All ordinary extensions now
have a name, with $h$ at $Q+y$ and on every still deficient
extension.

Give $Q+a,Q+b$ one more name each. Choose distinct names
outside $L_Q$ at $Q-v+y+a,Q-v+y+b$ respectively, with $v\in Q$.
Each of these sites originally has at least five names and
neither belongs to $H$. Every new drop contains $y$, misses
$Q$ and misses one of $a,b$, so no previous drop coincides
and $E_x$ is unaffected. Both $F,G$ served both extensions,
so both $y$ units are available at any such drop.

There remain at most four losses of one each, on marked
extensions of $Q$ sharing $h$ with the ordinary $Q+y$.
The [four-mark argument for the same trace](double-lists.md#the-same-trace-twice)
applies with the four marks off $x,y$. This proves the
one-class bound.

## Assignments

Use [the usual assignment](paid-centers.md#assigning-classes-to-marks),
writing $j,d,a,u$ for the class counts, now summing to $n$.
Write $k,f$ for the paid counts among $u,a$ and
$U=u-k,\ V=a-f$. Choose a saving at the given weights with
a unit Hilton–Milner center if one exists, then take maximal
classes. By [the six-point theorem](two-hm.md#theorem),
$k\le1$.

* If $k=1$, the preceding bound gives at most three
  assignments of the second kind at doubles. At most one
  further unit can have such an assignment by
  [moving the center](moving-hm.md#theorem). Thus $f\le4$.
  At $f=4$ all $U$ are ordinary. A second copy of the marked
  Hilton–Milner class would survive the move to the other
  unit, contrary to the six-point theorem.
* If $k=0$ and $n\ge17$, at most two units can have
  assignments by [the arbitrary-weight unit theorem](arbitrary-six.md#theorem)
  and at most five payments can be made at doubles by
  [multiple repair](multiple-repair.md#three-fully-paid-doubles).
  Thus $f\le7$. At $n=16$ simply allow $f\le9$.

## Two doubles and five units

Use the same counts. The doubles cannot pay for any of the
classes in $u,a$. At seven marks
[at most two units](triangle-omissions.md#seven-positive-points)
can have Hilton–Milner centers. At $k=0$ allow $f\le5$.
At $k=1$ allow $f\le3$ by [the bound inside one block](seven-three.md#result)
and the single mark outside it. At $k=2$ we have $f\le2$
by [moving either center](seven-centers.md#moving-either-center).

In this last case the two centers have the same block.
Indeed distinct blocks would omit the other center and
have identical exceptions containing a unit, impossible
by [exchange](seven-centers.md#result). The argument applies
to any choices at the two centers. There is **at most one**
unassigned Hilton–Milner class at marked points. Otherwise
delete both centers and four classes there. The exceptions
disappear and the order and weight both decrease by two,
contrary to minimal order. At $f=2$ there is no such class.
Each center can be moved while leaving all but the moving
class and its replacement unchanged. A duplicate at either
would therefore give three centers after its move.

## The last deletion

Use the [profile and deletion tests](paid-centers.md#removing-the-unassigned-classes)
including $U<n-12$ and the [sorted comparison](triple-units.md#charging-four-remaining-classes).
At each deletion of $i$ unassigned Hilton–Milner classes
allow one assigned companion if $k=1$, $i>0$, $f<4$.
For $k=2$ reserve any unassigned class at a mark for last,
allowing one companion only at $i=U>0$ with $f<2$.
In all other cases allow none. Use the resulting bounds on the long
lists and extra charges as in
[the two-charge test](triple-mass.md#using-the-two-charges-together).
Run the sorted comparison again with these bounds.

Every remaining row has $0<t=n-12-U\le V$. Take all $U$
and $t$ of the $V$, deleting their centers and padding by
ordinary points. In general allow all assignments to go too.
There is one useful improvement at $n\ge17$ when $k=0$,
$f=7$ and $t<V<8$. The seven assignments consist of two
units, two full doubles and one half-paid double. Among the marked
centers only **the four fully paid ones** can have unassigned
classes. One of the four has at most one of the $V$ classes
since $V<8$. Choose the $t$ to avoid it. The half-paid center
also stays, so at most **five assignments** need to go.

With at most $b$ four-set classes going, take $q$ the smaller
of $b$ and the bound on long lists. Use the [mixed list table](mixed-lists.md#theorem)
on twelve points for $q$ four-sets and $u+2(b-q)$ individual
sites. Using fewer long classes or fewer deletions only helps
the exclusion. This disposes of every row.

## Replay

Run `leancap-run python3 -B three_doubles.py`. The
[checker](three_doubles.py) uses the existing profile,
charge and sorted tests. After the preliminary comparisons
55 rows on six marks and 22 on seven marks reach the final
deletion. The improved choice of centers applies to 33 of
the former.
