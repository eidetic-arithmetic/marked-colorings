# At equality the four-unit distance is at least twice the three-unit distance

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Full four-unit interval](Full-Four-Interval.md) ·
[Exterior freezing](Exterior-Freezing.md)

## Result

Take a minimizing extension in the
[actual marked setting](Opposite-Slices.md#two-distances).
Then
$$
                     q+r=n\quad\Longrightarrow\quad q\ge2r .
$$
By [opposite slices](Opposite-Slices.md#two-distances)
it suffices to exclude $q=2r-1$. Use a
[full shortest four-unit interval](Full-Four-Interval.md#result)
$X=IK,Y=JK$ with both offsets one. Keep the
[natural lists and four residual names](Three-Residual-Colors.md#the-lists-and-four-remaining-names),
writing $LP$ at $X$ and $RQ$ at $Y$, with $L,R$
the repeated losses. The internal choice $x$ means
the vertex $xK$, with $-x$ denoting complementation
inside $I\cup J$.

## The two middle ranks

Consider the lower rank $p=|x\cap J|=r-1$ and
the upper rank $p=r$. They interchange under the
internal antipode. Call a choice high if its
offset is one, low if zero.

Every choice in these ranks has one of the
following forms.

* High, clean at $PQ$.
* Low, obtained from the reference with natural
  lists and reading $PQ$ by deleting a single
  name. In the lower rank the deletion is $Q$
  or a name on a present $J$ list. In the upper
  rank interchange $Q,J$ with $P,I$.

Moreover every neighbor across the ranks of a
low choice is high.

For a lower choice put $e=E(X,xK)$ and
$f=E(Y,xK)$. The distances are $r-1,r$, so
$e\le2$ and $f\le3$. Since $e+f$ is four plus
twice the number of changes outside the endpoint
differences, there is no such change and we have
$(e,f)=(2,2)$ or $(1,3)$. The upper rank uses
the reversed statement.

In the first case both distances are at most
$r$. Thus each first step at either endpoint
towards the choice must use only distinguishing
names. Otherwise the remaining distance below
$r$ would have excess at least $2-1+2=3$.
From $X$ this forces the departed $I$ lists and
arrived $J$ lists correct, with $L$ lost. From
$Y$ it forces the remaining lists correct and
$R$ lost. Hence the reading is clean $PQ$ or
clean empty.

In the other case $xK,Y$ form a shortest
three-unit interval. In particular $x$ is low
by [full exterior lists](No-Short-Columns.md#result),
since $Y$ is high. Every neighbor in the upper
rank is a first step toward $Y$, so is high
and therefore clean at $PQ$. The same reasoning
applies with the ranks interchanged. This also
rules out the clean empty case above. Its offset
would be $-1$, so a neighbor across the ranks
could not come from the three-unit case. But
either clean neighbor requires losing the entire
departing list, impossible at that offset.

For the deletion description, take a low $x$ and
an upper neighbor $x-i+j$. The step between them
is full, with losses exactly the natural list of
$i$ and gains the natural list of $j$ plus one
extra. Indeed the first steps at $Y$ on the
shortest three-unit interval to $xK$ have all
their original lists and the repeated loss $R$,
so by [the full-list calculation](Signed-Intervals.md#rigidity-on-all-proper-intermediates)
these are the common lists. Equivalently the
available gains at $Y$ are already of size $s$,
and the common losses at $Y$ omit the one repeated
extra. Here $r\ge3$ ensures each direction has
at least two indices. Reading the clean upper
neighbor backwards gives the single deletion.
As $e=1$, the deleted name is absent at $X$,
as claimed.

## An odd graph

Use the lower choices as vertices. Join $x,y$
when $x$ and $-y$ are adjacent. A vertex is
equivalently a pair of $(r-1)$-sets,
$I\setminus x$ and $J\cap x$. Adjacency means
disjointness in both entries. Thus the graph
is not bipartite. For example use the same
cyclic ordering on the two pools and in both
take consecutive blocks of length $r-1$, advancing
by $r-1$ each time. This gives an odd closed walk
of length $2r-1$.

Color a vertex white if both $x,-x$ are high
and black otherwise. We show this is a proper
two-coloring.

## Two white vertices

At a white $x$ the two identical clean pairs
give $E(xK,-xK)=0$, hence the exterior arrays
have full lists. Their changes on replacing
$K$ by $T=K-u+v$ have common losses $D_u$ and
gains $G_v$ of size $s$, with one additional
loss on each side. These losses together cover
all $sr+2$ common present names. The common
gains cover all but one common absent name.

On the first side $xK$ no step can change both
$P,R$. Indeed complement this step to read
$-x$ at exterior distance $r-1$ from $K$.
There the excess to $Y$ would be four. On
the internal lists the referenced distance
contributes precisely the baseline. Off them
the original two differences from $Y$ were
$P,R$, and the complementary exterior changes
of size $2s(r-1)+2$ would avoid both. This is
impossible since the total distance is
$(r-1)+(r-1)=q-1$. Likewise at $-xK$ no
step can change both $Q,L$, by comparison with
$X$ on the opposite side.

If $x,y$ were adjacent white vertices, the
exterior changes at $xK,-yK$ would agree in
each cell. Indeed all these steps avoid the
internal lists, and the new vertices already
differ on the two moving lists. There is room
for at most one further change, whereas the two
steps have equally many changes. Thus they
coincide. Similarly the arrays at $-xK,yK$
agree. So **both** arrays at $x$ avoid both
forbidden pairs. But at least one of $R,L$ is
a common gain, and its partner in the forbidden
pair is lost in some row of one of the arrays,
a contradiction.

## Two black vertices

If $x,-x$ are both low, every neighbor in the
graph is white by the cross-rank rule. Otherwise
one is low and the other high. At the low choice
the single deletion cannot be on an internal
list, since against the high choice at the exact
antipode it would give negative excess at
distance $q=n-r$. Thus a low lower choice here
is clean $P$, and a low upper choice clean $Q$.

For adjacent black vertices $x,y$, the low
choices must be in the same rank since $x,-y$
and $y,-x$ are adjacent across ranks. Thus
the two states reverse on $x,-y$ and their
antipodes, using $PQ$ and a single clean
singleton. The [exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension)
forbids this. This proves the claimed two-coloring
and hence the result.
