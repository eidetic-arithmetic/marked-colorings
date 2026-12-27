# Eight lists and the price on the opposite ground

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take a [minimum-mass first failure](heavy.md#theorem) of Stahl's
last residue at rank five, with maximal classes, at $16\le n\le26$.
Use the [reduced weights](one-double.md#theorem), of mass $W\le10$
with at most one double. Assign any classes to points $x$ with
either property below, each class at most once.

* At most four members miss $x$.
* All but at most one of the members missing $x$ contain a fixed
  four-set $Q$.

With $c_x$ assignments at $x$, every simultaneous choice satisfies
$$
                       \sum_x(c_x-e_x)_+\le n-13.              \tag{1}
$$
Consequently **at least four classes admit neither assignment**.
In particular each of those classes is at most triangle size
$K=3\binom{n-3}3+\binom{n-3}2$ by the
[large-class calculation](Opposite-Repairs.md#the-eleven-point-test-works-at-all-twelve-orders).
The same bound covers small classes admitting either assignment.

The [seven-list lemma](Opposite-Repairs.md#seven-simultaneous-lists)
is sharp. Even eight lists each having a common triple can defeat
the matching test, as the [example below](#the-eight-list-obstruction)
shows. We instead count what the colors *without* a surviving list
must do on the deleted points. At least 56 exceptional payments
are necessary there. The corresponding losses in class size occur
on the original ground.

## Two opposite restrictions

The [eleven-point test](Opposite-Repairs.md#the-eleven-point-test-works-at-all-twelve-orders)
already guarantees at least three classes admitting neither assignment.
Indeed either format gives at most eight members on any eleven points
off the center. Assign every eligible class to see this. The
[sixteen-point test](Opposite-Repairs.md#four-classes-are-necessary)
gives (1) outright at sixteen.

For $n\ge17$ put $s=n-12$. Reserve up to $e_x$ assignments at $x$.
Suppose we can select $s$ unreserved assignments. Delete their
centers, padding to an $s$-set $X$ by ordinary points, possible
because at most ten points carry weight. Remove the selected
classes and all reservations there. Write $Y=V\setminus X$,
$h=e(X)$ and $w=e(Y)$. Each selected center had its full reservation,
so there are $s+h$ removed and $3+w$ retained classes. Write $p$
for the number of removed classes with members on $Y$.

Every retained class has a member on $Y$. Here are the details of
the [opposite count](Opposite-Repairs.md#consequences-at-twelve-surviving-points)
in these hypotheses. If $z$ retained classes were empty there,
then $330z\le198+9p$ by Erdős–Ko–Rado on twelve points, since
the retained classes must supply at least $792+330w-9p$ payments.
Only $s+h-p+z$ classes can serve sites inside $X$, by intersection.
For $s\ge10$ the price at the smaller order requires $s-8+h$ such
classes, giving $p\le8+z$. For $5\le s\le9$ the heaviest five
points of $X$ have weight at least $h-(s-5)$, so $p\le2s-6+z$.
Either way $p\le12+z$, forcing $z=0$.

The [ten-loss theorem](ten-losses.md#theorem) and the seven-list
lemma give $p\ge8$. This excludes $s=5,6$. At $s=7$ we have $p=8$.
In this case at most $s+h-8=h-1$ classes can serve $X$.
Each has a center in $X$, and at most four exceptions there since
only three extensions of a four-set fit in $X$. Thus they can pay
at most $15(h-1)+4(h-1)$ times, less than the required
$21+15h$ since $h\le8$.

## Fifty-six exceptional payments

Now $8\le s\le14$. Put $t=s+h-p$. Only these $t$ removed classes
without a surviving list on $Y$ can serve $X$. Count their assigned
centers at $x\in X$ by $a_x$. The integers $a_x-e_x$ sum to $s-p$.
Take the eight smallest, on $Z\subseteq X$. Their sum is at most
zero. Otherwise the eighth is at least one and the total is greater
than $s-8$.

On $Z$, payments through the assigned centers total at most
$35\sum_{x\in Z}a_x$. Demand totals $56+35e(Z)$. Thus the $t$
classes need at least **56 payments off their centers on $Z$**.
Each has at most five, so $t\ge12$. This excludes $s=8,9$,
since $h\le s+1$ and $p\ge8$. For $s\ge10$ we already know $p=8$.

If $w=0$, three retained classes on $Y$ have omissions covered by
the eight lists. With $q$ lists of the second format these are covered
by the extensions of $q$ four-sets and at most $32-3q$ individual
sites. The [unmarked square bound](square-cover.md#theorem) requires
$32-3q+4q\ge42$, impossible. Hence $w\ge1$.
Also at most one of the eight positive lists is a singleton, since
two singletons could be combined into one list of size two before
applying the seven-list lemma.

## Paying for exceptions twice

Put $A=\binom{n-1}4$. For the original sizes use the following caps.
$$
\begin{aligned}
 H &= A-\binom{n-6}4+1,\\
 M &= A-2\binom{n-6}4+\binom{n-7}4+n-4,\\
 L &= A-\binom{n-5}4-\binom{n-6}4+\binom{n-7}4+n-3 .
\end{aligned}
$$
Here $K<L<M<H<A$ at the orders in use.

* Every class has size at most $H$ by Hilton–Milner.
* An assigned class with two or more exceptions has size at most
  $M$. The four other points of each member through its center
  must meet both of two fixed exceptions, whose union has size at
  least six. There are at most $n-4$ exceptions in either format.
* An assigned class making five exceptional payments on $Z$
  has size at most $L$. Four of the five are extensions of $Q$
  and the fifth is an outlier $J$ missing a point of $Q$. A member
  through the center must use four other points meeting $Q$ and
  $J$, or use the four distinct extension points. The union of
  $Q,J$ has size at least six, giving the stated bound.

Among the $t$ classes take $a$ with a single original exception and
$b$ further classes making at most four exceptional payments on $Z$.
There are no stars. Thus
$$
             a+4b+5(t-a-b)\ge56 .
$$
The eight positive lists cost at most $H+7M$ in original size. Among
the $3+w$ retained classes are the three classes admitting neither
assignment, giving at most $3K+wH$. The resulting necessary condition is
$$
 \binom n5+(h+w)A\le
       3K+(w+1)H+7M+aH+bM+(t-a-b)L.                            \tag{2}
$$
For fixed $n,h,w$ maximize the last three terms over the indicated
integers with $a,b\ge0$, $a+b\le t=s+h-8$. At order 22, $t\ge12$
already contradicts $w\ge1$. For the remaining orders the left side
of (2) exceeds its upper bound as follows.

| Order | Choices of $(h,w)$ | Least excess | Attained at |
|---|---:|---:|---|
| 23 | 1 | 8043 | $(9,1)$ |
| 24 | 3 | 6962 | $(8,1)$ |
| 25 | 6 | 4682 | $(7,1)$ |
| 26 | 10 | 830 | $(6,1)$ |

This proves (1). Assigning all eligible classes gives at most
$n-13+W$ assignments among $n-9+W$ classes.

## The eight-list obstruction

Label twelve points by the bits in a twelve-bit mask. Take the
eight four-sets and outliers in corresponding columns below.

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $Q$ | 15 | 51 | 197 | 337 | 616 | 898 | 1185 | 1556 |
| $J$ | 283 | 2226 | 2260 | 1305 | 728 | 722 | 1417 | 692 |

Each list consists of all eight extensions of $Q$ and the site $J$.
Every $J$ meets its $Q$ in three points. Over the 10,395 perfect
matchings the minimum number of retained entries with multiplicity
is ten, attained 153 times. This is an obstruction to the list
argument alone. It supplies no coloring.

Run `python3 -B opposite_eight.py` for the [two short counts](opposite_eight.py).
For the two list bounds used in the proof run
```sh
leancap-run bash -c 'g++ -std=c++17 -O3 -march=native seven_lists.cpp -o /tmp/seven-lists && /tmp/seven-lists'
leancap-run bash replay-square-cover.sh
```
The [weighted ten-loss replay](ten-losses.md#theorem) is separate.
