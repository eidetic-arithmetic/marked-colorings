# Four units on growing faces

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The growing face argument](Growing-Faces.md#a-lemma-on-words-and-marked-coordinates) ·
[Uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)

## Diameter three on the clean words

Take a binary word $W(x)$ and a set $B(x)$ of at most $L$
marked axes at each vertex of the $n$-cube. Suppose every
word class has diameter at most $n-a$. Suppose two vertices
differing only on axes unmarked at both ends have words
at distance at most **three** whenever their input distance
is less than $b$. On each such unmarked edge require word
distance at most one and $|B(x)\triangle B(y)|\le1$.
Here $1\le a,b\le n$. Then
$$
                   a\ll L+\sqrt n+n/b.                          \tag{1}
$$
In particular for $a=b$ we have $a\ll L+\sqrt n$.
The constants are independent of the word length.

The difficulty with allowing a third change is that there
can be arbitrarily many edges joining distinct leaves of
two adjacent stars. We will recognize the two centers first.
If there is no center to use, every connected component of
the word family has bounded size.

## A bounded choice on a family of diameter three

In any set $A$ of binary words of diameter at most three,
join successive words at Hamming distance one. Call a word
of $A$ popular if it has at least four neighbors in $A$.

* Each popular word is at distance at most two from every
  word of $A$. Indeed a word at distance three from it
  would be at distance four from one of the four neighbors.
  Two popular words are at distance at most one, by applying
  the same argument with distance two to the second word
  and its neighbors. Thus there are at most two popular
  words, since the cube has no triangle.
* Every component has graph diameter at most seven. Otherwise
  take nine consecutive vertices of a shortest path. Its five
  even visits are pairwise at Hamming distance two, by parity
  and distinctness. They are five leaves of a single star.
  Indeed on translating the first to zero the other four
  become pairwise intersecting pairs, which have a common
  point. An odd visit between successive leaves must be
  either their common center or the result of flipping
  their two different bits at the center. The first choice
  would shortcut the path to a nonconsecutive even visit.
  The first and third odd visits in the second choice are at
  Hamming distance four, impossible.

In the absence of popular words each component therefore
has at most $M=1+3(2^7-1)$ vertices, by growing a tree
of shortest paths from one vertex with degree at most three.

Given $w\in A$, make a choice $D(A,w)\in A$ and give it
a rank as follows, using one fixed total ordering of words.
If there are $j>0$ popular words choose the least of them
and use rank $M+j$. Otherwise choose the least member of
the component of $w$ and use its size as rank.

Keep the word $w$ and at most $M$ further witnesses.
In the first case retain the popular words and four
neighbors of each, in the second the whole component.
In any other family $A'$ of diameter at most three
containing these witnesses, the rank at $w$ cannot drop.
Equality implies the same choice, since either all popular
words have persisted or the component has persisted.
Also, within a single family the choices and ranks at
equal or adjacent words coincide.

## Counting axis additions

Set $R=\min(\lfloor\sqrt n\rfloor,b-1)$, with $b=1$
trivial. As in [growing faces](Growing-Faces.md#adding-an-axis),
at $x$ and a $t$-set $I$, $0\le t\le R$, use all corners
on the axes $I\setminus B(x)$ through $x$ whose marks
avoid those free axes. Their words give a set $A$ of
diameter at most three containing $W(x)$. Write $D_I(x)$
for our choice at $W(x)$. Take one such corner per witness,
using $x$ itself for $W(x)$.

Choose $X$ uniform, $t$ uniform in $0,\ldots,R-1$, $I$
uniform of size $t$ and $j$ uniform outside $I$. Enlarge
$I$ by $j$. The chance that $j$ hits any witness mark at
$X$ is at most $(M+1)L/(n-R)$. Otherwise all the witnesses
survive. The mean increment of rank is at most $(M+1)/R$
by telescoping. Since a drop costs at most $M+1$ and requires
a hit, the chance of a hit or a strict increase is
$O(1/R+L/(n-R))$. The same holds at $Y=X^j$, also uniform
independently of the axis choices.

Off the hits the edge is unmarked. Conditional on $X,j,t$,
if this edge is unmarked, the chance that $I$ meets the
symmetric difference of the endpoint marks is at most
$t/(n-1)$. Otherwise the two enlarged free faces coincide.
Their clean words coincide, and the two base words are
equal or adjacent. Unless a rank increased the two old
choices must therefore be identical. This proves
$$
               \Pr(D_I(X)\ne D_I(Y))
                       \ll 1/R+(L+R)/n
$$
for $n\ge4$. Each chosen word occurs within distance $t$
of its base. The classes of the choices have diameter at
most $n-a+2t$. By the [mean degree bound](Growing-Faces.md#mean-degree-and-diameter)
the left side conditional on $I$ is at least
$(a-3t)/(n-t)$, allowing all $t$ inside directions.
This gives (1).

## Four extra labels

On the $n$-cube give the axes arbitrary nonnegative
integer weights $w_i$ of sum $w$. Take $w+4$ binary labels
opposite at antipodes, with distance at most $w_i+1$ on
an edge in direction $i$. Let $r$ be the first distance
where the output distance exceeds the total moving weight
by at least four. Then
$$
                              r=O(\sqrt n).                      \tag{2}
$$
In particular this applies to $2sn+4$ labels on the
middle layer $J(2n,n)$ with exchange bound $2s+1$,
and also to arbitrary integral point weights there when
an exchange has bound the sum of its two weights plus one.
Use any matching, summing the two weights in each pair.

Indeed the excesses to opposite corners sum to four.
Splitting paths into lengths below $r$ and complementing
one endpoint gives absolute distortion $O(n/r)$. The
[uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
puts at most $w_i$ predictions on each axis after setting
aside $O(n/r)$ labels. Put the errors of the retained
predictions and all bits set aside into $W$. Mark all
short axes and all owners of errors, giving $L=O(n/r)$
marks. Equal words have nonpositive excess and so their
classes have diameter at most $n-r$. Off the endpoint
marks the excess is exactly the word distance. Thus a
single such edge also changes the marks by at most one.
Apply (1) with $a=b=r$.

The four in the number of extra labels matters. With
only three extra labels, equal words can have excess
zero, which gives only three at the complementary pair.
This argument alone does not localize the first excess
of four in that problem.

## The next diameter

Both steps in the bounded choice can fail at diameter
four. Take the singletons and pairs of an arbitrarily
large set. There are arbitrarily many popular words.
Taking instead just the consecutive pairs and the
singletons on a long path gives a component of arbitrarily
large graph diameter even at maximum degree two. These
examples concern the family of words. Realizing such
families simultaneously on the growing faces of one cube
is an additional requirement.
