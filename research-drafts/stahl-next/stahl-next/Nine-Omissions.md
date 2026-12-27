# Charging the same incoming loss at two switches

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A nine-omission bound at 53

Let $D$ be a multiset of 53 five-sets on twelve points. Suppose
each perfect matching retains at least twelve occurrences, where
retention means containing no matched pair. Call a matching
retaining twelve **tight**. There is at least one, since the
average is $53\cdot8/33<13$.

**Some tight matching has at most nine occurrences omitting
any one edge.** At every tight matching the [signed counts](Simultaneous-Pairings.md#the-signed-counts)
satisfy $P=3W+S\le84$. We allow repeated sites throughout.

Choose a tight matching $M$ minimizing its largest omission
count $k$. Suppose $k\ge10$. Call a pair omitted $k$ times
the central coordinate $i$. Call the $k$ occurrences the main
list and the $b=12-k$ other retained occurrences the extras.

## The switch budget

For two coordinates $u,v$, let $a_{uv}$ count incoming
occurrences when those coordinates are re-paired. These are the
same for both switches. Let $r_{uv}$ be the larger of the
two counts removed by those switches. These count the two
sign products among occurrences selecting both coordinates.
Set
$$
 e_{uv}=a_{uv}-r_{uv},\qquad E=\sum_{u<v}e_{uv},\qquad
 E_i=\sum_{u\ne i}e_{iu},\qquad V=\sum_{u\ne i}|w_{iu}|.
$$
Every $e_{uv}$ is a nonnegative integer. For each coordinate
pair choose one switch removing a largest class, breaking ties
arbitrarily. Its resulting matching retains exactly $12+e_{uv}$.

Each occurrence with exactly one full pair of $M$ has two empty
pairs. It enters for exactly the two coordinate pairs coupling
the full pair with either empty one. Thus if there are $A$
such occurrences, $4A=120+W+2E$. Using the
[simultaneous bound](Simultaneous-Pairings.md#proof-by-two-opposite-choices)
gives
$$
 24\cdot53\ge69\cdot12+12A+S,\qquad P+6E\le84.             \tag{1}
$$

Use the [projection with a randomly filled sign](Eight-Omissions.md#removing-repetitions-on-the-main-list)
on the five ordinary coordinates modulo simultaneous reversal.
Among the sixteen classes, each main occurrence contributes
one unit to one class, each extra half a unit to each of two.
Writing $a_x$ for the resulting masses, the same Fourier
inversion gives
$$
 V+|16a_x-12|\le P/3\le28-2E.                                \tag{2}
$$
There is an empty class since $k+2b\le14$. Hence
$2E+V\le16$. Also $16a_x\le40$, so a class holds at most
two main occurrences. At least five classes occur on the main
list. At least three ordinary coordinates therefore use both
signs on that list.

There is a varying coordinate $u$ never omitted by an extra,
since $b\le2$. Switching $i,u$ splits the $k$ main occurrences
between the two new omissions. No other occurrence can have
either omission. In particular all incoming occurrences meet
both new pairs. In a tight result every unchanged omission
would have size at most $12-k$, contradicting minimality of $k$.
Thus
$$
                             E_i\ge1.                          \tag{3}
$$

## Two uses of an incoming occurrence

Consider the ten chosen switches on ordinary pairs $u,v$.
Let $g$ count those with $e_{uv}=0$ retaining more than $b$
main occurrences. Such a switch is tight, and in its new
matching the only omission that can have size at least $k$ is
$i$. Thus every removed main occurrence has to be replaced by
an incoming one omitting $i$.

At least four main occurrences are removed. Indeed if $z$
extras select both $u,v$, the larger class removes at least
$(k+z)/2$ occurrences, including at most $z$ extras. This costs
at least $(k-z)/2\ge4$ on the main list.

Each required incoming occurrence has one full old pair, say
$u$, and exactly two empty old pairs $i,v$. It can serve only
**one** ordinary switch, and it also enters for $i,u$.
Consequently
$$
 4g\le\sum_{u\ne i} a_{iu}=2b+V/2+E_i.                       \tag{4}
$$
For the equality, the extras each select $i$ and four other
coordinates. The larger product class sizes therefore sum to
$(4b+V)/2$ on the pairs incident with $i$.

## Counting switches that require replacements

At most $E-E_i$ ordinary pairs have positive $e_{uv}$.
Every other ordinary pair missed by $g$ removes at least
$k-b\ge8$ main occurrences, so $|w_{uv}|\ge4$.

If $E\le4$, (1) gives
$$
 g\ge10-(E-E_i)-\tfrac14(28-2E-V)
   =3-E/2+E_i+V/4\ge1+E_i+V/4.
$$
Thus $4g\ge4+4E_i+V>2b+V/2+E_i$ by (3), contradicting (4).

If $E\ge5$, (2) gives $16a_x\le30$. The main occurrences
now have distinct classes modulo reversal. Each product class
contains exactly eight of the sixteen classes. An ordinary
switch removing at least $k-b$ main occurrences is therefore
impossible for $k\ge11$. For $k=10$ it requires all eight
classes of one product sign. Two different coordinate pairs
cannot both do this. Their two sign products are independent,
so the corresponding classes of size eight intersect in four
and their union would need twelve main occurrences.

Thus $g\ge9-E+E_i\ge1+V/2+E_i$, again contradicting (4).
This proves the bound.
