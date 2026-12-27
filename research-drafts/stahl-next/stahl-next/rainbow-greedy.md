# Four groups outside the rainbow pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A least-order saving on five-sets with weights supported on at most
five points has **at most 26 points**. The proof works for arbitrary
nonnegative integral weights and uses a small finite check on eleven
vertices. It needs only the [rainbow pair and the ordering of its
exceptions](rainbow-exceptions.md#the-two-four-sets). The argument
below also applies to any such pair with the same restrictions on
its colors.

## Two fours and a triple

Write $T$ for the five marks of total weight $W$, $X,B$ for the
ordinary four-sets and $R$ for the other $n-13$ ordinary points.
Only the $W+4$ names in $P=L\cup C$ can occur at $X+i,B+i$ for
any mark $i$. On sites in $R\cup T$ a name outside $P$ has an
index $v\in R$ and needs both $v$ and a point of $E_v$, its chosen
exception.

Join each $v$ to the points of $E_v\cap(R\cup T)$, calling them
its predecessors. They are marks or earlier ordinary points, at
most three in all since the exception meets both sides. There are
no edges between marks. Every independent five-set uses only $P$.
There is no independent ordinary five-set since $P$ is unavailable
on ordinary sites in $R$.

Here are two configurations that cannot occur. The ordinary parts
of the indicated sites are disjoint and each site is independent.

* Three ordinary fours with one distinct mark each. Add $X+i,B+j$
  for the two remaining marks. The five disjoint sites require
  $W+5$ names.
* Two ordinary fours with marks $a,b$ respectively and a triple
  with marks $c,d$, all four marks distinct. Add $X+e$ with the
  remaining mark. These four sites require exactly $W+4$ names, so
  $X+e$ has precisely the same palette as $B+e$ by using the latter
  instead. Keep the two fours with $a,b$, take $X+c$ and $B+d$,
  and take this common palette. The five palettes are pairwise
  disjoint, since the common one can be read on either side. They
  require $W+5$ names.

## A graph lemma

In any graph with five initial independent marks and **fourteen**
ordered ordinary vertices, each with at most three predecessors,
there is an independent ordinary five-set or one of the two
configurations above. This gives the result on taking just the
first fourteen ordinary vertices if available.

Suppose all three possibilities fail. Give the marks four labels,
one label appearing twice. Any such assignment extends to a proper
four-coloring by going forward in the order. The labels here are
auxiliary. In **every** extension the numbers of ordinary vertices
of each label are $4,4,3,3$. Indeed none exceeds four. Three fours
would give the first configuration by choosing one mark per group.
The group with two marks must have four ordinary points, since a
triple there with two fours elsewhere gives the second configuration.

### The forest after two choices

Take two different marks as singleton groups, given priority in
that order. For the first, go forward taking every ordinary point
with no predecessor already in this group, including the mark
itself among the blockers. Repeat on the remaining points for the
second singleton. These choices extend for **every** split of the
other three marks into a pair and a singleton. Indeed each remaining
point used a predecessor in **each** priority group, so has at most
one predecessor left.

The two chosen sizes must both be three. Otherwise they are four
and three, and we have seven ordinary vertices left. Their graph
with the three remaining marks is a forest, with at most one mark
per component. The last vertex of a cycle or the last internal
vertex in the order on a path between two marks would have two
predecessors.

For each split, color this forest with two labels, giving the pair
label to the two specified marks and the singleton label to the
third. The difference in the two ordinary counts, pair minus
singleton, is always one. Any unmarked component is balanced,
since we can reverse its labeling. At each mark $i$ write $b_i$
for the number of ordinary points at even distance from it minus
the number at odd distance in its tree. For every permutation of
the three marks we have
$$
                       b_i+b_j-b_k=1 .
$$
Thus each $b_i=1$. Its tree must contain an odd-distance point
and at least two even-distance ordinary points. This takes nine
ordinary points, a contradiction.

### Eleven vertices with two predecessors

Take the first priority singleton and remove its group. We have
eleven ordered ordinary vertices with at most two predecessors
each and four marks. Add edges to these marks to give **exactly**
two predecessors per ordinary vertex. This preserves all
exclusions. Every proper extension of a pair and two singleton
labels on this graph still gives a proper coloring before deletion
by putting back the first group with its own label.

For each nonempty set of one or two of the four marks, start with
that set and go forward adding every ordinary point with neither
predecessor selected. This gives the following necessary conditions.

* The ordinary independence number is at most four.
* Each of the four singleton runs takes three ordinary points, by
  the forest argument with that singleton second. The added edges
  preserve the argument since the remaining vertices still have
  at most one predecessor left after the second choice.
* Each of the six pair runs takes four ordinary points. The
  remaining vertices have at most one predecessor left, so we can
  complete with the two singleton labels. The pair label must
  have four ordinary vertices.

No such ordered graph exists, by the enumeration below.

## Replay

Run the [standalone check](rainbow_greedy.cpp) here with a C++17
compiler.

```sh
leancap-run bash -c 'g++ -O3 -std=c++17 rainbow_greedy.cpp -o /tmp/rainbow_greedy && /tmp/rainbow_greedy'
```

Number the marks first. Order pairs of predecessors by their
larger index, breaking ties by the smaller. We can number the
ordinary vertices so that their pairs are nondecreasing. Choose
at each step the least pair available among vertices with both
predecessors already numbered. Newly available pairs come after
the pair just used. The run decisions depend only on the two
predecessors and hence are unchanged by this reordering. By
renaming marks the first vertex uses the first two.

Try all such sequences of pairs, allowing repetitions. Each
vertex has a ten-bit mask of the runs taking it. At a mark use
the runs containing the mark. For a new vertex take the complement
of the union of the masks of its two predecessors. The counts
start at one for the singleton runs and zero for the pair runs,
so all targets are four. Reject an excess and reject a count that
cannot reach four even with every remaining point.

Maintain the independent ordinary pairs and triples. Each new
independent four forces **every later pair of predecessors** to
meet it to avoid an independent five. Intersect the bit sets of
permitted pairs as the fours arise, stopping at an empty set if
more points are required. These are all the tests. The numbers
of prefixes entered, starting at size zero, are

```text
1 1 10 105 1256 16124 191296 1635499 7601124 14806577 8513887 0
```

This computation uses no palette sizes or weights. The only
coloring information entering the last step is the ten greedy
counts and the absence of an independent five.
