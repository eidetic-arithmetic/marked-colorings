# Two marked points at fourteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On fourteen points with arbitrary nonnegative integer weights
supported on at most two points, demand $1+e(S)$ on five-sets
costs exactly **$6+W$**. An ordinary coloring and the marked stars
give the upper bound. We prove the lower bound using only the
ordinary sites and those with one of two designated points.

## Projection on five actual names

Take twelve ordinary points $U$ and two more points $x,y$ carrying
nonnegative integer weights $a_x,a_y$ of sum $W$. Suppose $5+W$
names supply $1+e(S)$ on five-sets. Choose one name $f(S)$ on
each ordinary set $S$, and let $P_i(A)$ be the names on $A+i$
for an ordinary four-set $A$ and $i=x,y$. Say $B$ sees a name
if an ordinary five-set in $B$ was assigned that name. Every
nine ordinary points see at most four names by the demand on
their complement.

For any four names $C$, call a site exceptional if it has no name
in $C$, using only the chosen name on an ordinary site. Consider
cyclic orderings with $x,y$ consecutive. In every such ordering
there are two disjoint stable exceptions. Otherwise keep one name
in $C$ wherever possible and use a fifth common name for all the
stable exceptions. This would color the stable Kneser graph at
fourteen in five colors. No stable site uses both marked points.
Two disjoint sites using different marked points need $W+2$
distinct names, one more than all names outside $C$. Hence at
least one exception of the pair is ordinary.

For $i=x,y$ and $B\subset U$, let $Z_i(B)$ consist of the names
seen by $B$ together with all $P_i(A)$ for $A\subseteq B$. If
$|B|=8$, then for every four-set $A\subset B$,
$$
 |Z_i(B)\setminus P_i(A)|\le 3.
$$
Indeed $Z_i(B)$ avoids $P_j(U\setminus B)$ for the other point
$j$, giving $|Z_i(B)|\le a_i+4$, while $|P_i(A)|\ge a_i+1$.
In particular a marked exception $A+i$ cannot have $A$ contained
in any eight-set seeing all of $C$.

Keep **five** actual names $M$ including $C$. For $c\in M$, let
$E_i(B,c)$ mean that some four-set $A\subseteq B$ satisfies
$P_i(A)\cap(M\setminus\{c\})=\varnothing$. At size eight
$E_i(B,c)$ forces at least one member of $M\setminus\{c\}$ to be
absent from $Z_i(B)$. Also $E_x(B,c)$ and $E_y(B',c)$ cannot
both hold on disjoint grounds. These tests use the gap of three
for every choice of four names in $M$. They are independent of
both weights.

## Four cases

Choose a smallest $D\subset U$ seeing four names $C$ and write
$H=U\setminus D$. Its size $s$ is at most eight by the
[incident-square theorem](square-cube.md#theorem) on the twelve
ordinary points. An ordinary exception uses at least $10-s$
points of $H$ by the nine-point bound. A marked exception uses
at least $9-s$ of them by the eight-point bound. Thus $s=6$
is impossible, as the disjoint stable exceptions would use at
least seven of the six points of $H$.

**Case 1.** For $s=7$, the pair must consist of an ordinary
exception with three points of $H$ and a marked one with two.
They split $H$. Put $H$ consecutively in any order, with $x,y$
consecutive elsewhere. The split alternates along $H$. As in the
[triple prescription](seven-fourteen.md#prescribing-an-outside-triple),
putting two specified points of $D$ at the ends forces the
ordinary exception to avoid them. Hence each triple of $H$ with
any five points of $D$ contains an ordinary exception. With six
points of $D$ it sees at most three names of $C$. Each pair of
$H$ occurs on a marked exception.

For $s=8$ put the four points of $H$ consecutively. An ordinary
stable exception must now use exactly two of them.
**Case 2** is the existence of two disjoint ordinary exceptions
both using two points of $H$. If this fails, **case 3** is such
an ordinary exception disjoint from a marked exception using one
point of $H$. These existence tests concern all sets.

**Case 4.** If both tests fail, a stable pair as above must split
$H$ two and two, one exception ordinary and one marked. Every
split can be forced by ordering the four points alternately.
For a fixed pair $R\subset H$ call a triple $Q\subset D$ active
if $R+Q$ is an ordinary exception with a disjoint marked
exception using $H\setminus R$. Fix any split $R,T$.
Every ordering of $D$ has an active triple for $R$ or $T$ without
consecutive points, by appending the alternating four points and
the two marked points. In one of the two families the intersection
of the active triples has size at most one. Otherwise prescribe
a common pair in each nonempty family. Up to two edges fit in a
path on $D$, contradicting this property.

Use this side as $R$. Choose one of its active triples and designate
one of its points as 0, choosing the common point if there is one.
For each $j\in D-\{0\}$ some triple avoiding $j$ makes an ordinary
exception with $R$. Thus $D-j+R$ sees at most three names of $C$.
This argument uses an ordinary exception on the nine-set.
The bound on $Z_i$ by itself only applies on eight points.

## Choosing the missing names

Number $U$ from 0 to 11, putting $D$ first. In all cases use
$C=\{0,1,2,3\}$. Call the name of the first ordinary exception 4
and keep these five names in $M$. Collapse any other ordinary choices
to symbol 5. The table gives point sets in the first two columns.
In cases 1, 3 and 4, interchange the marked points if needed so that
the second exception uses $x$.

| Case | First | Second | Permutable blocks of $D$ |
|---|---|---|---|
| 1 | $01+\{7,8,9\}$ | $23+\{10,11\}+x$ | $01,\ 23,\ 456$ |
| 2 | $012+\{8,9\}$ | $345+\{10,11\}$ | $012,\ 345,\ 67$ |
| 3 | $012+\{8,9\}$ | $345+\{10\}+x$ | $012,\ 345,\ 67$ |
| 4 | $012+\{8,9\}$ | $34+\{10,11\}+x$ | $0,\ 12,\ 34,\ 567$ |

In case 2 the second name is 5. In the other cases the marked
palette at the second exception avoids all of $M$ because it is
disjoint from the first exception.

In cases 1 through 3 use one window per point $j$ of $D$. Start with
$D-j$ and adjoin the $H$ part of the first exception if $j$ is
outside that exception, and of the second otherwise. With an ordinary
exception the nine-point window misses at least one name of $C$.
With a marked exception the eight-point window $B$ satisfies
$|Z_x(B)\cap M|\le3$, by the projection bound applied to its four
ordinary points. Record a missing name of $C$ in each window,
using $Z_x$ in the latter case.

In case 4 use $D-0$ and the seven windows $D-j+R$ just proved to
miss names of $C$. The first window misses a name by minimality of
$s$. The seven later windows miss **at most three distinct names
in the recorded word**. Otherwise choose one of their points $j$
per name, leaving four other points in $D$. Those four with one
point of $R$ must use a name in $C$ since they fit in $D$ with
one added point. They lie in each of the four selected windows,
a contradiction.

For all cases a name can be recorded at most five times because
some five-set inside $D$ bears it and must contain all the
corresponding points. Take the least word under permutations of
$C$ and permutations inside the indicated blocks. These preserve
all window rules and fixed sites.

## Replay

The [checker](two_fourteen.py) uses the [propagation format](local-thirteen.md#certificate-specification).
Positive literal $6(gN+r)+c+1$ specifies group $g$, row $r$ and
symbol $c$. Here $N$ is the number of subsets of sizes four
through nine of $U$, ordered first by size then lexicographically
from zero. The groups are as follows.

* Group 0 records the symbols seen, using one choice per five-set.
  The bounds are three on $s-1$ points and four on nine.
* Groups 1 and 2 record $Z_x,Z_y$ restricted to $M$. On four-sets
  these are the projected palettes. Each contains some name of
  $C$ whenever the four-set fits with $D$ on eight points.
* Groups 3 and 4 record $E_x,E_y$ for $c\in M$. Each is implied
  on a four-set when its corresponding projected palette has no
  member of $M-\{c\}$.
* All groups are increasing by inclusion. An ordinary real symbol
  implies its occurrence in both unions. Real names cannot occur
  on disjoint grounds in the ordinary group, between ordinary and
  either union, or between the two different unions. The analogous
  exclusion across the two $E$ groups follows from their definition
  and the sum of the demands.
* After $30N$ come the selectors for the possible words in
  lexicographic order. At least one is true and each rules out
  the specified names in its windows.

Other inputs are the fixed data, the projection bounds and the
consequences of the cyclic orders in the four cases. In particular
for every path on four points of $H$ when $s=8$, some nonconsecutive
pair extends with three points of $D$ to an ordinary exception.
In the last case every split has an ordinary exception on one side
and a marked one on the other. The proof uses $E_i(B,4)$ for absence
of $C$ at the marked site with four-set $B$.

Run `python3 -B two_fourteen.py`. The files in
[local-certificates](local-certificates/) use xz compression and
the same text format as the earlier gzip files. The checker
validates the following counts and derives the empty clause in
each case, ruling out a saving.

| Case | Words | Inputs | Additions |
|---|---:|---:|---:|
| 1 | 104 | 23860 | 1094 |
| 2 | 188 | 64871 | 8385 |
| 3 | 188 | 101956 | 8527 |
| 4 | 207 | 226536 | 38859 |
