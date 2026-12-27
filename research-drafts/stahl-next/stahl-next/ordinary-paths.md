# Hiding paths in the ordinary restriction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two paths

In a [minimum-mass first failure](heavy.md#theorem) on $n\ge16$
points take maximal colors. Suppose there are $z\ge6$ marks and
$m=n-z\ge10$ ordinary points. Use the
[class notation and trace bounds](thirtytwo.md#hiding-classes-on-a-cycle).
Put $\sigma=b-(m-8)$ where $b=n-9+W$ is the number of colors.
Let $A$ count colors absent on ordinary sites and $p$ count
$O_{53}$ colors. Then
$$
               A+p/D\le\sigma,\qquad
 D=\begin{cases}4&z=6,\\ \lfloor4z/3\rfloor&z>6.\end{cases}       \tag{1}
$$
In the trace bounds one may count only a specified subset of
the absent colors in $A$.

Indeed the ordinary part of an $O_{53}$ consists of all ordinary
five-sets containing its center and at least one of its two ordinary
leaves. Put the center **between** the leaves on a cycle. This
hides the entire class on stable five-sets. Schrijver therefore
gives $A+1\le\sigma$ if $p>0$. Each mark occurs in at most
[four distinct exceptions](thirtyfive.md#four-distinct-intersecting-exceptions)
of ordinary Hilton–Milner classes. Exceptions with ordinary
points [cannot repeat](thirtyfour.md#which-colors-can-close-a-triangle),
so $3p\le4z$.

Suppose $z=6$ and $p\ge5$. Two meeting exceptions with different
ordinary leaf pairs give compatible paths. The centers are distinct
and outside both exceptions by the
[two-center argument](thirtyfive.md#four-distinct-intersecting-exceptions).
The paths can share at most one end, so their union extends to a
single cycle. This gives $A+2\le\sigma$.

To see that such a pair exists, group the exceptions by their
ordinary leaf pair. If none exists, different groups have disjoint
marked supports. One group alone has size at most four since all
its exceptions intersect. With more than one group there are
exactly two, each using just three marks. Each has just one
exception, again impossible. This proves (1).

## Four leaves at a mark

Write $F=M_{40}$ with marked center $x$ and ordinary leaves $Q$.
**Either $F$ is absent on ordinary sites, or it has at most $n-5$
members outside its forced pairs.** This holds for any positive
weight at the center.

Indeed [repair at the common four-set](repair.md#exceptions-through-a-common-trace)
requires at least two actual exceptions $Q+v$ with $e_v\ge e_x$.
With just one possible survivor use any ordinary point of $Q$
for the last repair. With none erase the color and one weight
unit directly after the transfers. Either outcome would contradict
minimality of the mass. An ordinary member gives a third
exception. With $j$ exceptions their total together with the
unforced members through $x$ is at most
$$
           j+\binom{n-5-j}{4-j}\le n-5 \qquad(3\le j\le n-5),
$$
using zero for negative lower index. The four-set accompanying
$x$ must contain all $j$ extra points if it misses $Q$.

Use the absent alternative in $A$, with zero ordinary bill for
[deletion](thirtytwo.md#pricing-deletion-of-ordinary-points).
Use the other alternative in the quadruple count, with its
usual ordinary bill. In particular a ban on quadruple traces
still permits the absent alternative.

## A choice at six marks

Suppose $z=6$ and $d=W-z\le1$. Take a saving with a marked
Hilton–Milner center if any saving for these weights has one.
If there is none, **no $M_{44}$ occurs**.

Indeed let $x$ be its center and $Q$ its four marked leaves.
Write $v$ for the remaining mark. Process the other colors at
$Q+x$ as in [ordered repair](repair.md#ordered-repair). If no
tight exception survives we can erase the color and one weight
unit. Thus $Q+v$ survives and every processed color already
contains it. Replace the original class by the Hilton–Milner
class at $x$ with this exception. Every old member through $x$
meets it. Every drop through $x$ meets it as well since the
dropping color contains it, and no such site was an old member
or dropped twice. All tight exceptions are retained or
transferred. This gives the required saving, which we may enlarge
to maximality.

If a marked Hilton–Milner center exists, the
[six-mark restrictions](thirtytwo.md#six-marks) apply. In
particular every marked center with four leaves is a unit.
By [moving the center](moving-hm.md#theorem) every $M_{40}$
then has the **same** center as the marked Hilton–Milner class.
In the crossing groups at unit marks only $M_{40}$ can give a
group of size four. Hence at most one unit mark can have such
a group. This counts groups with multiplicity even at that mark.

## Counting classes at marked centers

For $z=6,7$ and $d\le1$ at most **three classes in total** are
Hilton–Milner at marked centers. Their centers must be units,
and all exceptions use only marks, by
[one-exception repair](repair.md#one-exception).

At six marks there is [at most one center](two-hm.md#theorem).
At seven there are [at most two](triangle-omissions.md#seven-positive-points).
At a single center two different exceptions are impossible.
Exchange a unit of one exception for the center, retaining a
point of the other exception. This is possible since the
exceptions meet in at least three points. The palette must
stay unchanged, yet the other class now serves the site.
With two centers the two six-point blocks
[agree](seven-centers.md#result), since the exceptions contain
units. Thus either way there is a pair of units transversal
to every one of the classes. Deleting the two points would
erase four such classes if they existed, giving a saving at
smaller order.

## Triangles by number of marked leaves

Refine the [triangle calculation](thirtyfour.md#which-colors-can-close-a-triangle).
Let a wedge of an ordinary Hilton–Milner class with $h$ marked
leaves, $1\le h\le3$, be closed by an edge $uv$ of another
color. Write $x$ for the wedge center and $E$ for the exception.
If the closing class is a pair star $O_{tk}$ at $u$, its leaves
all lie in $E-u$. In fact it serves $E$ and hence $E-u+x$
by equal-weight exchange, and $x$ is unavailable as a leaf since
$ux$ already belongs to the wedge class. A closing triangle
class $D_k$ must likewise have its third vertex in $E$ since
$x$ is unavailable. Thus the possible indices satisfy
$$
\begin{array}{ll}
 O_{tk}:& k\le h,\quad t-k\le4-h,\\
 D_k:& k\le h,\quad 2-k\le4-h .
\end{array}
$$
A four-leaf closer has $h=k$ and determines $E$ uniquely.
For all other closers each edge still closes at most four
Hilton–Milner wedges. A Hilton–Milner class cannot itself close
one. When all marks are units and $h=1$, the tight palette
at $E$ has room for only one closing color. A star restricted
to the four ordinary points of $E$ can close at most three edges there,
as can a triangle. Thus use $a_1=3$ in place of six in this
case. Otherwise put $a_h=\binom{5-h}{2}$.

For a triangle price $a$ choose three prices $0\le c_h\le a$.
Pay $(a-c_h)a_h$ for each $O_{5h}$. For an eligible closer
with $e$ ordinary edges pay $e$ times the maximum eligible
$c_h$ (zero for no choice), multiplied by four if it has
fewer than four pairs. Keep the original charge $a$ per
possible triangle with non-Hilton–Milner repeated color.
These payments cover $a$ times the number of ordinary triangles.
