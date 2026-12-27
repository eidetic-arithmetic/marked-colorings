# Missing ordinary sites in the signed-face argument

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A separate symbol for a missing site

With three designated points of arbitrary nonnegative integer
weights of sum $W$ and $m\ge14$ ordinary points, one may **omit
any three ordinary five-sets**. The price for $1+e(S)$ on
all remaining five-sets is still **$m-5+W$**.

We first give the part of the argument which works in any
rank. Use the [signed faces and their dual cells](rainbow-pairs.md#images-of-the-dual-cells)
on the ordinary ground, with the positive labels allowed on
$(A,B)$ coming from ordinary sites avoiding $B$, and the
negative ones from sites avoiding $A$. Include in the lists
only sites with an actual choice. Call a face regular here if
at least one side contains a retained ordinary site. Suppose
each ordinary $(k+1)$-set contains a retained $k$-set.

Assign a separate new symbol to each omitted ordinary $k$-set
$D$. Allow its positive sign at $(A,B)$ when
$$
                    A\subseteq D,\qquad B\cap D=\varnothing ,
$$
and its negative sign by reversal. These permissions pass down
to subfaces. **There is no nonempty face permitting both signs.**
This is why an extra symbol can represent a hole without any
change in the comparisons between palettes.

* On regular faces construct chains by subdivision using labels
  of retained sites as usual. All enlargements are regular.
* On other faces with a side of size at least $k$, that side
  is an omitted $k$-set. Its symbol gives a cone. Fill the
  chain by coning the required boundary, in order of increasing
  dual dimension. In dimension zero take the apex.
* On smaller faces use the same cone rule whenever a new sign
  is allowed. At all remaining faces no enlargement is affected
  by a new sign and the original local checks apply.

These rules work in opposite pairs. The symbols only cost room
in the **total** dimension count. In particular they require
no name in common with any marked site.

## Growth with holes

We record the minor change in [palette growth](palette-growth.md#theorem).
On $N\ge13$ ordinary points with up to three omitted five-sets,
if every deletion leaves at most $N-6$ chosen names, there are
at most $N-5$ in total.

Use the same cores and write the number of names as $N-6+t$.
All cycle arguments still apply. After prescribing the edges
inside the cores, prescribe one inside each remaining omitted
set. At most five core edges are needed in the proof at
$N\ge13$, so fewer than eight edges precede each new choice.
Use the [linear forest lemma](five.md#a-general-cycle-lemma).
In particular at $t\ge3$ the strict core count gives at least
$t+4$ cores of size at least three. After a point deletion
losing $h\ge t$ names, suppress up to $t+4-h\le4$ more if
necessary on the remaining cycle. At $t=2$ the case of four
or more large cores is excluded as before since $N>12$.
For three large cores the final graph has $s\ge N-1\ge12$
vertices and at most $s-4$ edges. The independent set bound
$s^2/(3s-8)>5$ gives six independent vertices, so one of their
five-sets is retained. This proves the growth assertion.

## Applying the three-mark proof

Put $p=m-8$. A saving would use $p+2+W$ names. Keep one name
per retained ordinary site. Every deletion of two points leaves
at most $p+1$ names by the opposite site with all three marks.
The preceding growth bound applied twice gives at most $p+2$
after one deletion and at most $p+3$ in total. Every six-set
has a retained five-set.

The [three palette comparisons](three-marks.md#what-is-needed-from-the-marked-sites)
use only inclusions in these lists and the intact marked sites.
Thus the [one-symbol fillings](three-marks.md#one-extra-symbol)
apply wherever no new sign is permitted, with the other
fillings given above. Even after including three new symbols
the target uses at most $p+3+1+3=m-1$ unsigned symbols.
Alternating-word parity gives the contradiction. The usual
ordinary coloring with stars gives the upper bound.
