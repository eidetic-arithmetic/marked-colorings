# Four extra labels and a connected set of readings

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[The square root bound for three labels](Growing-Faces.md#the-bound) ·
[Uniform assignments](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)

## Statement

Let $s\ge0$ be integral. For $2sn+4$ binary labels on the
$n$-cube, opposite at antipodes and changing at most $2s+1$
positions on an edge, the first distance $r$ with excess **four**
above $2s$ times input distance satisfies
$$
                             r\ll\sqrt n .                     \tag{1}
$$
The constant is absolute. The same holds on $J(2n,n)$ by
restriction to a matching cube. Here the number of extra
labels is four. The [second threshold in an actual saving](Opposite-Slices.md#two-distances)
uses three extra labels, so it need not satisfy the first
hypothesis of the word lemma below.

In fact the [marked word lemma](Growing-Faces.md#a-lemma-on-words-and-marked-coordinates)
still gives $r\ll\sqrt n+L$ if its second hypothesis allows
**three** word differences. Keep the one-bit bound and the
one-mark bound on unmarked edges. The new feature is that
several large groups of words can coexist. We use the connected
component of the initial word and record its vertices of high
degree.

## Diameter three inside a Hamming cube

Let $C$ be any finite connected set of binary words of Hamming
diameter at most three, with edges between words at distance
one. Call a vertex large if its degree in $C$ is at least five.

1. There are at most two large vertices.
2. Every simple path contains at most 80 vertices.
3. If no vertex is large then $|C|\le264$.

For the first fact two large vertices at distance $d=2,3$
would each have at least two neighboring directions outside
their differences. Choose one at each end, distinct from one
another. The corresponding neighbors have distance $d+2$,
impossible. A binary cube contains no triangle.

For the other facts we can assume the diameter $d$ is two
or three. Translate a pair realizing it to zero and the
indicator of $d$ coordinates. Call these coordinates the core.
A word differing from zero at $k$ positions outside the core
has sum of distances to that pair equal to $d+2k\le2d$.
Thus $k\le1$. There are at most eight words supported in
the core. After deleting these, each remaining component
uses one fixed outside position, so has at most eight words.
A simple path visits at most eight core words with at most
nine intervening or end segments, giving $8+9\cdot8=80$.
If no vertex is large, at most $8\cdot4$ edges leave the
core words, so by connectedness $|C|\le8+32\cdot8=264$.

## Choosing a word

Use the [same face at $x,I$](Growing-Faces.md#a-lemma-on-words-and-marked-coordinates)
with free axes $I\setminus B(x)$ and all the clean corners on
it. Form the graph of distinct clean words joined at Hamming
distance one and take its component $C$ containing $W(x)$.
This is a graph of words. Its vertices can occur at widely
separated corners of the face.

* With no large vertex set the rank equal to $|C|$, choose
  the least word in $C$ in a fixed order, and witness every
  vertex of $C$.
* With $a>0$ large vertices set the rank equal to $264+a$,
  choose the least large vertex, and witness a simple path
  from $W(x)$ to each large vertex together with five of its
  neighbors.

To witness a word use one clean corner carrying it, using $x$
for its own word. The ranks are between one and 266. At most
264 witnesses suffice, since $2(80+5)\le264$. The chosen word
is always attained on the face.

Enlarge the mask by one axis $j$. When no witness marks $j$
all witnessed words survive and remain connected to $W(x)$.
Witnessed large vertices remain large. Thus the rank does not
fall. If it stays equal, the chosen word stays the same, since
either all words of the old component survive with the same
size or all old large vertices survive with the same number
of large vertices.

As in the [merging step](Growing-Faces.md#adding-an-axis),
for $y=x^j$ exclude witness hits at both ends and exclude
$I$ meeting $B(x)\triangle B(y)$. The enlarged faces now
coincide. The two initial words lie in the **same component**
there, by the one-bit edge bound. Hence the two old chosen
words agree unless at least one rank increased.

## Counting

Take $r\ge20$ and $R=\lfloor r/10\rfloor$.
Repeat the [count over a random mask size](Growing-Faces.md#counting-the-changes).
Each endpoint has probability at most $264L/(n-R)$ of a
witness hit. The mean rank change is at most $265/R$ and a
decrease on a hit is at most 265. Thus (4) there becomes
$$
        \frac{7r}{10n}\le\frac{530}{R}
              +\frac{2\cdot266\cdot264L}{n-R}+\frac{R}{n-1}.
$$
This proves the stated word lemma.

To get (1) write $E(x,y)$ for the excess. We have
$E(x,-y)=4-E(x,y)$ and $E\le3$ below distance $r$. Splitting
paths gives $|E|=O(n/r)$ uniformly. Use [the retained lists,
error bits and separate readings](Growing-Faces.md#application-to-complementary-labels)
exactly as for three extra labels. Equal words give nonpositive
excess, hence distance at most $n-r$ by complementation.
On unmarked pairs of distance below $r$ the word distance is
the excess, now at most three, and on unmarked edges it is
at most one. Thus $L=O(n/r)$ suffices and (1) follows.

## Where the argument changes

At diameter four connected families of arbitrarily many
words can have maximum degree two. Use the singletons
$\{1\},\ldots,\{m\}$ and the consecutive pairs
$\{i,i+1\}$ for $1\le i<m$. Their induced graph is a path.
This obstructs the bounded count of witnesses above. It
does not give a complementary labeling of a cube with large
first distance.
