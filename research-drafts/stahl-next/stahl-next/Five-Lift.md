# Overlapping rows on a ten-point support

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure at sixteen, let $X$ be a deficient
four-set. If none of the repairs has five extensions, there is
**only one remaining trimmed profile**. It has three rows of size
four, four empty cores and eleven points of positive entry. One
point of entry two belongs to two rows and every other point of
positive entry belongs to exactly one. In particular all three
row colors have four extensions of $X$.

We prove the exclusion of ten positive entries for either five
or six units. The key is to test the same palettes at the ends
of all the edges of a five-cube. We need to activate a shorter
trace only when the full choices containing it have few enough
common names.

## Opposite full choices

Take the notation of [trimming the rows](Lower-Active.md#assigning-just-the-necessary-incidences).
We work with maximal families and write $Y$ for the complement
of $X$. On $Y$, let $s_y$ count families with singleton core $y$,
put $a_y=1+e_y-s_y$ and let $P$ consist of points with $a_y>0$.
There are $e(X)$ classes absent from $Y$. Of the rest, $z$ have
empty core and three have cores of size at least two. Call the
latter three row classes. A member of a row class lying in $Y$
must contain its whole trimmed row. Let $\mathcal K$ consist of
the row classes and the $e(X)$ absent classes.

By [the support bound](Lower-Active.md#theorem) and
[the disjoint case](Lower-High.md#theorem) it suffices to exclude
$|P|=10$. By [the unit reduction](Lower-Seven.md#theorem) all
weights are at most one. The rows have sizes $344$ at $z=3$ and
$444$ at $z=4$, and their multiplicities at points of $P$ are
exactly $a_y$. Put $w_y=a_y-1$ on $P$, so $w$ consists of
$z-2$ units, at the doubled points.

Match $P$ into five pairs so every row contains an internal pair
and each doubled point is paired with a point of weight $w_y=0$.
Indeed each row has at least two points that occur in no other row.
Take a pair of these in each row and match the remaining four
points as required.

Write $C(A)$ for the set of empty-core names on a full choice $A$
of one endpoint per pair. No row fits. The singleton families at
its points supply at most $s(A)=e(A)-w(A)$, so $|C(A)|\ge1+w(A)$.
The opposite choice needs the complementary number. Thus
$$
  |C(A)|=1+w(A),\qquad C(P\setminus A)=[z]\setminus C(A),
$$
and every singleton family at a point of $A$ is compulsory there.

## How an edge forces the outside singleton families

A trace $D$ is a nonempty proper subset of a full choice. Call it
tight if
$$
                  \left|\bigcap_{A\supset D} C(A)\right|\le w(D),
$$
where the intersection is over full choices. In particular a
tight four-set $T$ lies on an edge whose two choices $T+i,T+j$
have at most $w(T)$ common names. Let $R=P\setminus(T+i+j)$.
The palettes on those two choices have union of size at least
$2+w(T)+w_i+w_j=z-w(R)$. Hence $R$ is tight too, by
complementarity.

**Every tight $D$ contained in a tight four-set $T$ forces**
$$
    |\text{palette}(D\cup I)\cap\mathcal K|\ge1+e(I)
                 \qquad (I\subseteq X,\ |D|+|I|=5).
$$
First, on a site $D\cup I$ an empty-core name must belong to
every $C(A)$ for $A\supset D$, by comparison with the opposite
choices. This leaves at most $w(D)$ such names. For a singleton
center in $P\setminus D$ take a full choice through it avoiding
$D$. The family is compulsory there so it cannot help. For
$v\in Y\setminus P$ use $R+v$. It contains no row and can receive
at most $w(R)$ empty-core names by the union bound just proved.
Its available singleton families number
$e(R)-w(R)+1+e_v$. Every one is therefore compulsory, excluding
all singleton families at $v$ from $D\cup I$. The remaining
singleton supply is at most $s(D)=e(D)-w(D)$, as claimed.

The argument uses actual colors and allows slack on the original
sites. In particular a subtrace dropping a doubled point is
tested against its own $w(D)$.

## The finite test

Add a star in $\mathcal K$ at each unmarked point of $X$. Thus
seven names must supply $1+|I|$ on the sites in the preceding
display, with disjoint lists on disjoint sites. These requirements
are impossible.

Number the five pairs in order and call their first endpoints
the zero choices. The doubled points are the first endpoints of
the first $z-2$ pairs. On the subcube of full choices avoiding
all doubled points, the palettes are singletons. There are three
tests after the following normalizations.

1. For either $z$, if the singleton labels vary, take an edge
   on which they differ. Put it in the last direction and
   arrange the other undoubled pairs with their first endpoints
   on the edge. Normalize the two labels by permuting $[z]$.
   Both its four-set $T$ and the opposite $R$ are tight.
2. At $z=4$, suppose the singleton label is constant, say $c$.
   Among a complementary pair of choices containing one doubled
   point each, one has $c$. Call it $A$, and put the double it
   uses first. Flip the other double into $A$ to get $B$.
   Its palette omits $c$ by complementation. Thus the intersection
   of the palettes at $A,B$ has size at most one, so again $T$
   and $R$ are tight. Permute the names fixing $c$ to prescribe
   the second name at $A$.
3. At $z=3$ with constant singleton label, every edge in the
   first direction has disjoint palettes. All traces on the
   four other pairs are tight, since a full choice and its
   neighbor in the first direction extend each such trace.
   The corresponding sites include every five-set on these
   eight points and $X$ taking at most one endpoint per pair,
   after pairing $X$ internally. This contradicts the
   [matching price](paired-steps.md#theorem) with four units.

In either of the first two cases choose any pair $E$ in $R$
containing its doubled points. This pair is tight since
$w(E)=w(R)$. For one fixed $x\in X$, the disjoint sites
$T+x$ and $E\cup(X-x)$ thus need two and four names of the
seven. Trim their lists and put them on consecutive intervals
of names by permutation.

Run `leancap-run python3 -B Five-Lift.py` with python-sat
1.9.dev27. The [checker](Five-Lift.py) uses the cube choices
and subsets from [the unweighted test](lower16_split.py).
The bit for a common name at a trace implies membership in
every containing full choice. Unless the tight bit is set, the
checker requires at least $1+w(D)$ such names. A tight four-set
sets the hit bit on every nonempty subtrace, including itself.
If both hit and tight are set, require the stated demand on
each corresponding site among 970 possible sites. Encode a
lower bound $r$ by requiring a hit on every set of names of
size one larger than the number of names minus $r$. Disjoint
sites may never share a name. These one-way implications suffice
since the actual palette data would satisfy them all.

For the [eleven-point application](Five-Lift-Eleven.md#paying-for-both-omitted-points)
the checker allows one relaxation at $z=3$. A trace omitting
the first pair can escape the demand test if **no** full choice
through the undoubled point of that pair, disjoint from the trace,
is incident to a tight edge. An escape bit implies this absence
by one clause per candidate witness. Neither of the two sites
used for the normalization above omits the first pair at $z=3$.
The constant singleton case is unchanged since every full choice
is incident to a tight edge.

Glucose 4 generates contradictions. A separate MiniSat 2.2
instance checks each retained addition by unit propagation
under its negation, ignoring deletions.

| Empty-core names | Singleton labels | Clauses | Checked additions |
|---:|---|---:|---:|
| 3 | varying | 238,418 | 169,021 |
| 4 | varying | 235,211 | 218,477 |
| 4 | constant | 235,219 | 31,562 |

This excludes ten positive entries. At eleven the $344$ rows
would be disjoint, already excluded. The three trimmed rows
therefore have size four and total multiplicity twelve, forcing
the single overlap claimed in the theorem.
