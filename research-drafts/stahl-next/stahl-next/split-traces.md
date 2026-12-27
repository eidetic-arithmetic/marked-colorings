# Four common leaves at a mark in a pure exception

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Take maximal classes in a [minimum-mass first failure](heavy.md#theorem)
at $n\ge16$. Write $B$ for the **six positive points**. At an
ordinary Hilton–Milner center call its exception pure if it is
$E_i=B-i$. Call it split if two distinct ordinary centers have
that exception. Let $y$ be a unit. Consider classes with a fixed
four-set $Q$ off $y$ contained in every member missing $y$.
Call $Q$ mixed if it has both marked and ordinary points.

* If $y$ lies in a split exception there is **no mixed four-set**
  at $y$.
* If $y$ lies in any pure exception there is **at most one
  distinct mixed four-set with two or more ordinary points**
  at $y$. It can occur in at most two classes. If repeated,
  it has exactly one marked point, the index omitted by
  **every** pure exception containing $y$.

In particular, when all marks are units and a split occurs,
the mixed four-leaf centers are confined to its omitted mark.
Two distinct splits exclude them altogether. With two distinct
pure exceptions the second bound applies at every unit, and
with three there is no repetition in that bound.

## A four-set missing the exception

Fix $E_i$ containing $y$, with ordinary center $x$. Write $P$
for the palettes. By [exchange at the ordinary center](thirtyfive.md#four-distinct-intersecting-exceptions),
$$
                 P(E_i-y+x)\subseteq P(E_i).
$$
The latter palette is tight and $y$ is a unit. Thus at most one
of its names can disappear. With a split at $x,x'$ the copy at
$x'$ already disappears, so every name other than the two
copies must persist in **both** exchanges if present at $E_i$.

A class $F$ as in the result contains all sites through $y$
meeting $Q$. If $Q$ meets $E_i$ then $F$ serves $E_i$. For
two or more ordinary leaves it misses $E_i-y+x$. Even with one
ordinary leaf it misses at least one of the two exchanged
sites in a split.

Suppose instead $F$ misses $E_i$. Then $Q$ misses $E_i$ and
is $A+i$ with $A$ three ordinary points. Moreover **$x\notin A$**.
Otherwise the class would serve $E_i-v+x$ for $v\in E_i-y$,
contrary to the same exchange inclusion. This holds at both
centers in a split.

[Keep only the surviving exceptions](repair.md#keeping-the-surviving-exceptions)
in $F$ after processing the other names at $Q+y$. There are
at least two survivors $Q+t$. Otherwise the unit at $y$ can
be erased, using an ordinary point of $A$ for a last repair.
Every such $t$ is marked by [the anchor inclusion](repair.md#exceptions-through-a-common-trace).
It is different from $i$ and $y$, so belongs to $E_i$.
Consequently the replacement serves $E_i$ and misses
$E_i-y+x$. The Hilton–Milner class at $x$ is unchanged since
$Q+y$ lacks $x$ and is not its pure exception. The same is
true at $x'$ in a split. Applying exchange in the new saving
proves the split assertion. This step is needed even for a
class whose only marked pair is $yi$, outside the split site.

## Counting distinct traces

For two different mixed traces $Q,R$ at the **same** $y$ the
class with trace $R$ cannot occur at $Q+y$. Indeed every name
there is present on the two surviving extensions of $Q$,
whose intersection is $Q$. Since both miss $y$ this would
force $R=Q$. In particular two distinct traces are disjoint.

Now take $Q,R$ with at least two ordinary points each. Both
classes would miss $E_i-y+x$. They cannot both occur at
$E_i$. If one misses it, use the replacement just proved.
It leaves the other class unchanged. That other class already
serves $E_i$, since two traces missing $E_i$ would both contain
$i$. Again two names would disappear in the same exchange.

A repeated mixed trace already gives two names. Three are
impossible by [deleting the unit and an ordinary leaf](thirtythree.md#zero-or-one-crossing-edge).
If the repeated trace has at least two ordinary points and
meets $E_i$, both names disappear at $y$. Thus it must be
$A+i$ for every $E_i$ containing $y$, as claimed.

## Six units at order 28

Choose the saving as in [the six-mark choice](ordinary-paths.md#a-choice-at-six-marks).
In the presence of a pure exception it has no marked
Hilton–Milner center and no $M_{44}$. At $n\ge28$ we also
have [no $M_{40}$](rainbow-columns.md#result) and
[no $M_{43}$](rainbow-erasure.md#a-class-at-the-sixth-mark).
Thus one split allows only the omitted mark to center any
four-leaf class, and two splits allow none. In the
[old split cases](thirty.md#six-unit-marks) case 8 is
unnecessary. With one split the total weight of marked centers
in the second [deletion collection](twentynine.md#three-simultaneous-deletion-tests)
is at most one.
