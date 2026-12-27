# How many units can have four ordinary leaves?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Consider a saving on five-sets with demand $1+e(S)$, total
weight $W$ and $z$ positive weights. This means that $n-9+W$
intersecting families suffice. Take maximal classes. Say a mark
$i$ has trace $Q$ in a class if $Q$ is a four-set off $i$
contained in every member of that class missing $i$. Then the
class contains every site through $i$ meeting $Q$.

* For $n\ge12$, $z\ge4$, at most **$z-4$ distinct unit marks**
  can have an entirely ordinary trace. The other weights are
  arbitrary. There is no condition on repetitions of the trace.
* At $n\ge17$, $z=6$, in a minimum-mass saving of mass at
  most eight with at most one nonunit mark, at most **two**
  distinct units can have a trace containing **even one**
  ordinary point.

The second assertion includes the patterns $1^6$, $2,1^5$ and
$3,1^5$. The first assertion can be strengthened at support five
to [no trace of any kind](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark)
for $n\ge14$.

## Compensation with intact two-mark sites

Take $m\ge9$ ordinary points $U$ and three designated marks
with weights $w_i$ of sum $w$, allowing zeros. Require disjoint
palettes at disjoint sites, and demand $1+e(S)$ except for
arbitrary shortfalls on sites with one mark. Choose one name
on each ordinary site. At each shortfall $\delta>0$ at $X+t$,
with $X$ an ordinary four-set, require a nonempty
$J\subseteq U\setminus X$ such that

1. for each $j\in J$ the chosen name on $X+j$ belongs to the
   palette at $X+t$,
2. every site with one or two marks containing $J$ and disjoint
   from $X+t$ has at least $\delta$ names above demand.

Then **$m-5+w$ names are necessary**. Here the witnesses $J$
need not belong to a fixed small set. This is the version of
[compensation](three-compensated.md#comparing-opposite-sites)
used for [internal centers](internal-units.md#transferring-a-group)
when all the two-mark sites are intact.

Indeed suppose $p+2+w$ names suffice, $p=m-8$. Use the
[three-mark notation](three-marks.md#what-is-needed-from-the-marked-sites)
$P(A),V_i(X),K_i(D)$ for ordinary names chosen off $A$, the
palette at $X+i$ and the complement of the palette at the
triple $D$ with the other two marks. For $X,D$ disjoint,
$$
 P(D)\cup V_i(X)\subseteq K_i(D),\quad
 V_i(X)\cap P(X)=\varnothing,\quad |K_i(D)|\le p+1+w_i .
$$
If $P(X)=P(D)=C$ and $V_i(X)$ is short, then $J\subseteq D$.
In fact all choices on $X+j$ for $j\in J$ are absent from
$P(X)$ and hence from $P(D)$. Thus $X+j$ must meet $D$.
Consequently $|K_i(D)|\le p+1+w_i-\delta$, giving $|C|\le p$.
A full column gives the same conclusion directly.

Suppose disjoint four-sets $X,Y$ have equal lists of size
at least $p$. A shortfall at $X+t$ would likewise imply
$J\subseteq Y$. For $i\ne t$ the palette $V_i(Y)$ has at least
$2+w_i$ names. Any triple $D$ of $X$ now gives a contradiction
since $K_i(D)$ contains both $P(X)$ and $V_i(Y)$, disjointly.
Thus all columns on both sides are full. Comparing against
any triple on the other side gives common size exactly $p$
and $V_i(Y)=K_i(D)\setminus P(X)$. This proves the sign rule
and the exclusion of a tight extension of two equal
$(p+1)$-list triples exactly as in
[the three comparisons](three-marks.md#what-is-needed-from-the-marked-sites).
The intact sites with three marks give $|P(A)|\le p+1$ for
$|A|\ge2$, so the [ordinary bounds](three-marks.md#the-last-two-palette-bounds)
and [one-symbol construction](three-marks.md#one-extra-symbol)
give the contradiction.

## Erasure down to three marks

If there were $z-3$ such units, choose them for $I$ and keep
the other three marks $T$. Choose one witnessing class for
each $i\in I$. The classes are distinct since a site through
$i$ and one point of $Q_i$ can avoid $j$ and fail to contain
$Q_j$ for any different $j\in I$.

Apply [simultaneous repair](joint-repair.md#result) to these
classes. The traces avoid both $I$ and $T$, and for repeated
traces $Q$ every $Q-u+i+j$ has demand three. After erasure
$m=n-3$ points are ordinary, and every shortfall has both
properties just proved sufficient. The remaining weight is
$w=W-|I|$. There are $n-9+w=m-6+w$ remaining names, one fewer
than necessary.

## Six marks

For the stronger assertion take three unit centers and a
witnessing trace at each, all containing an originally ordinary
point. Again the full pairs ensure that the classes are distinct.

Apply [three different traces](distinct-traces.md#result),
which assumes at most one nonunit, and
[three equal traces](equal-traces.md#result), which assumes
mass at most eight. If just two traces agree, write $Q$ for
the repeated one and $R$ for the other. Count the three
remaining marks in $Q$.

* For zero use [transfer with internal centers](internal-units.md#result).
* For three use [deletion of the special point](equal-traces.md#all-three-retained-marks-in-the-four-set).
* For [two](six-traces.md#a-repeated-trace-with-two-retained-marks)
  or [one](six-traces.md#a-repeated-trace-with-one-retained-mark)
  use the proof for $3,1^5$. In
  [shortening the third trace](six-traces.md#keeping-the-third-trace-short)
  only the three erased weights must equal one. The surviving
  leaves are marked, with equality of palettes at leaves in
  the erased triple. All size comparisons on the retained
  marks use $|K_s|\le p+1+w_s$ and the sum $w$ of their actual
  weights. The bounds at ordinary pairs allow three losses
  irrespective of $w$. Thus both proofs apply also at masses
  six and seven.

In particular in a first failure with six marks and $W\le7$
use the [choice of saving](ordinary-paths.md#a-choice-at-six-marks).
Without a marked Hilton–Milner center there is no $M_{44}$
and every four-leaf marked center is a unit. Hence all
$M_{4k}$ classes together have at most two centers.
With a marked Hilton–Milner center the same limit follows
by [moving the center](moving-hm.md#theorem). In that case
only the original center can have an ordinary leaf in such
a class.
