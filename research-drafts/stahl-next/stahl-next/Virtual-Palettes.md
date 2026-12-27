# Allow blank six-sets in the row bound

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The statements

Take a proper partial three-coloring of five-sets on twelve
points. Assume every active miss has a private four-face.
[Activity](Cone-Squares.md#active-misses-already-occur-in-private-components)
means that the seven exterior points have a triangle whose
pairs carry three distinct labels, each label being the color
on the other five exterior points.

**If no six-set contains all three colors, there are at least
86 misses. If also every inactive miss has at most seven disjoint
misses and sees all three labels, there are at least 90.**
Every inactive miss sees all three labels in any coloring of
maximum coverage. Blank six-sets are allowed.

More generally let $M$ denote the original misses. Choose
any set $X$ of colored sites whose removal would leave no
six-set containing all three colors. The estimate without
the degree and label conditions is
$$
      |M|\ge90\qquad\text{or}\qquad
      485(|M|+|X|)\ge 17\cdot693b_6/8.                         \tag{1}
$$
Here $b_6\ge28$ by the [cube price bound](Curl-Pressure.md#result).
One way to choose $X$ is to take the union, over the six-sets
showing three colors, of a smallest color class there.
The private faces in the theorem are required only in the
**original** coloring. They may disappear upon removing $X$.

## The incidence choices

For each pair of complementary six-sets $S,H$ assign virtual
palettes $P(S),P(H)$, disjoint and nonempty, containing all
the colors still present after setting $X$ aside. Use the
original palettes whenever both were nonempty. When one was
empty, keep the actual remaining colors on the other side and
supply a color on each empty side, avoiding collisions.
This is possible by the condition on $X$.

Let $G$ be all original active misses. By private comparison
all their six-set extensions are monochromatic and every cross
pair is colored. In particular if $C\in G$, $C+i$ and its
complement were both nonblank, since we can pair $i$ with a
different exterior color. The virtual palettes therefore keep
all these six-set colors.

Assume no odd private component, as otherwise 90 is already
proved. Choose original colored-site bits by
[the split equations](Winding-Deletion.md#the-incidence-test).
When both sides were nonblank use the original equations.
Otherwise include a formal witness for each virtual color and
impose the same equations on the virtual witnesses and remaining
colored sites. Sites in $X$ whose colors are no longer represented
at the split can keep arbitrary bits there. The original equations
are vacuous at such a split. Thus the resulting graph is zero on
all original colored pairs, and the [original private erasure](Winding-Deletion.md#erasing-the-private-transitions)
still cancels every edge from $G$ to an original colored site.

Mark the retained members of $M\cup X$ on a matching. At each
$C\in M\setminus G$ take the exterior graph after setting $X$
aside. Give point $i$ a color $a_i\in P(C+i)$. The incidence
argument with actual or formal witnesses gives the same
[matching winding lists](Matching-Winding.md#the-weighted-bound)
at these rows. All their edge labels are outside $X$. The new
misses in $X$ require no winding choices of their own since
their opposite colored rows already vanish. They are inactive
in the reduced graph since their exterior labels omit their
own original color, and no formerly inactive miss becomes active.

## Transfer with empty label sets

At every $C\in (M\cup X)\setminus G$ take
$L_i=P(U\setminus(C+i))$, a singleton or doubleton.
These sets contain the incident labels. Define $z,p$ from these
$L_i$ on blank pairs in the new exterior graph, as in the
[row transfer](Winding-Rows.md#seven-disjoint-partners).
The injection from $p$ at one end to $z$ at the other works
unchanged since it uses just complementation and the singleton
palettes on extensions of $G$. Thus (1) follows once we bound
$w+(8/17)(z-p)$ by $128/17$ at each row. For $X$ take $w=0$,
and use $z\le16$ at every zero-price row.

For positive $w$ we can shrink each $L_i$ to the actual incident
labels, retaining just one arbitrary virtual label on an isolated
point. This cannot decrease $z-p$. Indeed a doubleton shrinking
to a singleton cannot destroy a pair counted by $z$ or create
a pair counted by $p$. Without isolated points apply the existing
[positive row table](Winding-Rows.md#rows-of-positive-price).
With at least one isolated point the additional entries are

| $d$ at most | $w=2$ | 3 | 4 | 6 | Assignments |
|---|---:|---:|---:|---:|---:|
| 11 | – | 2 | 2 | 1 | 132,288 |
| 21 | 4 | 4 | 2 | 1 | 1,125,016 |

There are no other positive prices and none at all through
$d=7$. To reproduce the table use the [row checker](winding_rows.cpp)
with its isolated-point option.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra -DISOLATED_ROWS winding_rows.cpp -o /tmp/isolated-rows
leancap-run /tmp/isolated-rows
~~~

The loop at $i$ is used only by the label assignment recursion.
It chooses either color different from $a_i$. It is absent
from the actual neighborhood masks and so does not affect
any price calculation. This proves (1) and the 86 bound.

## Seven partners

Now let $X$ be empty and impose the two additional requirements
on inactive misses. As in the [original row argument](Winding-Rows.md#rows-of-positive-price)
take $t=2$ and bound $w+2(z-p)$ by six. We need check only
rows with isolated points. Here $d\le7$ permits just one isolated
point and at most one blank edge on the other six. A pair of
different singleton incident label sets among those six would
have to be that blank edge. Every other vertex there would
then see both labels and could not receive a third, contradicting
saturation. So all singleton sets on those six vertices have
the same label. At most three can be singletons, since the
remaining vertices must support edges of two further labels.
Including the virtual singleton at the isolated point therefore
gives $z\le3$, while $w=0$ by the table. The same total estimate
as before gives 90.
