# Two lists with four common points at a double

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Take a minimum-mass saving by maximal intersecting classes on
five-sets at $n\ge14$ with **five positive marks of weights
one or two**. A class at $y$ has trace $Q$ if every exception
there contains this four-set off $y$.

* At a double $y$, **at most one class with a trace can have
  just two exceptions**.
* If there are at most three doubles, **at most one class at
  $y$ has a trace**, even allowing arbitrarily many exceptions.

We use the [opposite-column price](opposite-column.md#theorem)
to erase both payments at $y$ together.

## Keeping only the two survivors

For a class $F$ with trace $Q$ at $y$ write $P$ for full
palettes. It serves every site through $y$ meeting $Q$, by
maximality. By [ordered repair](repair.md#exceptions-through-a-common-trace)
there are at least two surviving exceptions $Q+t$ after
processing the colors at $Q+y$. Indeed with just one,
exchange a point of weight less than two from that exception
for $y$ to finish the repair. Every five-set off $y$ has
such a point. At each survivor $t$ is a double and
$$
                 P(Q+y)=P(Q+t),\qquad |P(Q+y)|=3+e(Q).
$$
Thus either hypothesis about the lists gives **exactly two**
survivors per list. In the second case there must be exactly
three doubles in total.

Suppose two classes $F,G$ at $y$ have traces $Q,R$ respectively,
both with exactly two survivors. If $Q$ meets $R$, then $G$
serves $Q+y$ and hence both survivors of $F$. Consequently
$R=Q$. We handle equality separately below.

Suppose $Q,R$ are disjoint. The two anchor palettes at
$Q+y,R+y$ are disjoint. In fact $R$ omits two of the at
most three doubles off $y$ and hence contains at most one
of the two surviving leaves of $Q$. The other survivor is
disjoint from $R+y$.

Apply [repair keeping the surviving exceptions](repair.md#keeping-the-surviving-exceptions)
at the two classes **simultaneously**. The two procedures
use disjoint sets of names by the preceding paragraph.
Each independently preserves or increases every site count,
so their changes can be added. Thus we may work with two
classes with just two exceptions each. The common anchor
palettes at their surviving sites persist. Indeed within one
procedure the survivors are already in every processed
color, and the other procedure drops sites only through $y$.
The latter does not remove any name of the anchor palette.

## One loss of our choice on each list

Write $T$ for the four marks off $y$. For each trace choose
one of the two surviving leaves at which to allow a loss.
Erase the two classes successively, each with one unit at
$y$. At each step repair the exception $D$ on the other
leaf. Take $v$ ordinary in $D$ and select a name at $D-v+y$
absent at $D$ if $D$ has no spare name. This selecting site
is intact since all earlier losses miss $y$. At the first
step the demand difference of two permits us to avoid the
second class. Transfer $D$ and pay for the drops by the unit
as in [the two steps at a double](two-doubles-five.md#repairing-a-double-in-two-steps).
Thus at worst we have one loss at the chosen extension of
each trace, with all original names of its common palette
except the erased ones still present on both extensions.

Here are all possibilities for $|Q\cap T|,|R\cap T|$ up
to interchange. Each size is at most two. The sum is at most
three since the two pairs of surviving leaves have a
common double outside both traces.

* **$0,0$.** The two pairs of surviving leaves have a
  common double. Allow both losses there. At each trace
  a common name remains on this and the other surviving
  column. Use the [opposite-column theorem](opposite-column.md#theorem)
  with the common double as column two.
* **$0,1$.** Let $i$ be the mark of $R$. Allow the loss on
  $R$ at a double $j$. The loss at $Q$ can be at either
  leaf. Number that leaf 2 and number the marks so that
  $ij$ is $12$ or $34$. Apply the same theorem with one
  shortened site.
* **$1,1$.** Let $i,j$ be the two marks in the traces.
  We can make the marked parts of the losses complementary
  or identical. Indeed each list has a leaf outside $ij$.
  If we cannot take different such leaves, the only outside
  choice is the same on both lists, so they also admit
  $j,i$ respectively. Apply [omission of complementary pairs](missing-pair.md#theorem).
* **$2,0$.** The two leaves of $Q$ are the two remaining
  marks outside $Q$. Take a common leaf of both lists for
  mark 2. Allow the loss at $R+2$ and at the **other** leaf
  of $Q$. This last loss is at the ordinary pair of $Q$
  with marks $1,3,4$. These are exactly the two types
  allowed by the opposite-column theorem.
* **$2,1$.** Take either choice on each list. The loss
  over $Q$ is missing one of the four marks. Call that
  mark 2 and number the others so that the marked pair
  at the second loss is $12$ or $34$. Use the same theorem.

In every case the remaining palette is one short of the
four-mark price. This excludes disjoint traces.

## The same trace twice

Let $Q=R$. The surviving leaves agree, since each class
is in the palette at $Q+y$ and serves both survivors.
Write these two sites as $Q+a,Q+b$. Process the colors at
$Q+y$ for $F$, possibly using $G$ as a recipient, and erase
$F$ with one unit. The processing can add to $G$ only
exceptions extending $Q$ and removes none of its members
off $y$. It retains $Q+y$.

Repair the loss at $Q+a$ as part of this first step, using
the site $Q-v+a+y$ with $v$ ordinary in $Q$. This site
through $y$ belongs to $F$, so has not suffered any drop
from the ordered procedure. If the survivor was tight the
original demand difference of two gives a name outside the
original palette at $Q+a$. In particular this name is not
$G$ and was not processed earlier. Its drops miss $Q+a$,
so cannot include a site of an earlier processed name,
all of which served that survivor. Thus the same first unit
pays for all drops. We have left just one possible loss at
$Q+b$.

Now process the remaining colors at $Q+y$ for $G$. Erase
$G$ and the last unit there. All new losses are at marked
extensions of $Q$ by the remaining marks $T$. If this step
adds a loss at $Q+b$, repair that deletion as well, leaving
at most the previous shortfall. Indeed $Q-v+b+y$ still
belongs to $G$ and has its current demand. The palette
at $Q+b$ before this deletion is at most its demand in
the case of a further loss. A name absent from it on the
selecting site works as above. The argument also works
when a previous loss is present because it is paid for
separately.

At most one name is now missing at each of the four or
fewer marked extensions. With two or one marks inside $Q$
apply respectively [two omissions](two-omissions.md#theorem)
or [three omissions](three-omissions.md#theorem). With no
marks in $Q$, all shortened extensions have a common name
present also at the ordinary $Q+y$. Indeed choose any
original name there besides $F,G$. It survives on both
first-step survivors and on every final survivor, since
all processed names already served the survivors and no
transfer drops $Q+y$. With one, two, three or four shortened
extensions use respectively
[one shortened column](nine-centers.md#shortening-column-two),
[two columns](two-columns.md#theorem),
[one intact column](one-column.md#theorem) or
[a virtual four-set](virtual-foursets.md#theorem).
With zero the [four-mark theorem](four-marks.md#theorem)
applies directly. Again the palette is one too small.
