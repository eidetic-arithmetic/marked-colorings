# A zero across the full internal block has offset zero

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Full exterior lists](No-Short-Columns.md) ·
[The central band](Matched-Exterior.md)

## Result

Take a minimizing extension with $q+r=n$ in the
[actual marked setting](Opposite-Slices.md#two-distances).
Take any shortest four-unit interval $X=IK,Y=JK$
with all its lists full, oriented with offsets one.
Use the [four residual names](Three-Residual-Colors.md#the-lists-and-four-remaining-names)
$L,P,R,Q$, omitting subscripts. For $x$ in the
central band $r\le |x\cap J|\le q-r$ write $-x$
for its complement in $I\cup J$.

**Whenever $E(xK,-xK)=0$, both offsets are zero.**
The states on the two sides need not be assumed
equal. In particular two clean states giving this
equality are identical singletons and the exterior
arrays obey [the propagation rules](Matched-Exterior.md#result).

## If both offsets were one

The exterior interval $xK,xV$ with $V$ complementary
to $K$ outside $I\cup J$ is shortest with excess
three. The offsets at $xK,-xK$ are equal and belong
to $\{0,1\}$, and the arrays have [full lists](No-Short-Columns.md#result).
Suppose these offsets are one. Write $U$ for
the original internal lists and $U'$ for the
$2sq$ names distinguishing $xK,-xK$.

By the [one-error and leaf rules](Static-Exterior.md#result)
the states at the two starts come from this table.
A point in the last column specifies the list
carrying the error.

| Reading | Error | Point pool |
|---|---|---|
| $LR,LQ,PR,PQ$ | none | |
| $L$ | surplus | $J$ |
| $R$ | surplus | $I$ |
| $LPQ$ | omission | $I$ |
| $RPQ$ | omission | $J$ |

Indeed the offsets give these error signs and
[the orientation](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces)
gives the indicated pools. Every reading has excess
two from each of $X,Y$, including the effect of its
possible error.

The two sides cannot err on the same name since
the signs would be opposite and their readings
would then have to agree by excess zero. Thus
$U'$ is obtained from $U$ by deleting the erroneous
names and inserting the residual names on which the
readings differ. **The number of deletions in $I$
equals the number of insertions in $LP$.** With
just one error, the clean pair differs by one bit
from the given singleton or triple. That bit is in
$LP$ for $R,LPQ$, and in $RQ$ for $L,RPQ$.
With two errors the readings differ by two bits.
These are either the two singletons, the two triples
or a singleton and its containing triple. In every
case one error is on each pool and one difference
in each of $LP,RQ$.

It follows that $X$ has exactly $sq$ names in $U'$,
as does $Y$. The original static names retain their
values at both starts. The names outside $U'$ on
which $X,Y$ disagree thus number four. Of these,
two are present at $X$, two at $Y$, and two at
the common start reading off $U'$. The two sets
$D_X,D_Y$ of differences of that common reading
from $X,Y$ off $U'$ are disjoint pairs. Indeed each
has size two by adding the two excesses from the
given endpoint to $xK,-xK$, since the contributions
on $U'$ sum to the combined baseline $2sq$.
Each pair contains one present and one absent name
at the starts.

## The late exterior step

No exterior first step at either start can change
both members of either pair. For example let $S$
be its changes and compare the complementary step
at the other internal choice, at exterior distance
$r-1$ from $K$. On $U'$ this latter vertex has the
other start's values. Off $U'$ it has changed all
names except $S$ from the common reading, giving
exterior excess two. Thus its excess to $X$ is
$$
                    2+2-2|D_X\setminus S| .
$$
The distance is below $q$ by the central band,
so this is at most three. The same holds with
$D_Y$.

But at offset one the two arrays have common gains
on $sr$ of the $sr+1$ absent names off $U'$.
Their common losses and two extra losses cover
every present name there. Hence at least one of
the two pairs has its absent name gained in a
column, and its present name lost somewhere in
that column, a contradiction.
