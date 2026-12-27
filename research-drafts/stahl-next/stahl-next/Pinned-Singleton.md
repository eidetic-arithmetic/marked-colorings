# A fixed singleton in an unbalanced rainbow component

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The dichotomy

In a proper four-coloring of the five-sets of twelve points,
use the [rainbow components](Separated-Four.md#the-test).
In one component suppose

* two specified colors $p,q$ have at least two representatives
  at every member, and
* there is no balanced member.

Write $x,y$ for the other two colors. At least one of $x,y$ is
a singleton at every member, by the sum of the four part sizes.

**Either one name has the same singleton point throughout, or
the component is bipartite, with just $x$ singleton on one side
and just $y$ singleton on the other.** In particular the first
alternative holds on any component of odd interlacing parity.
The [balanced case](Balanced-Neighborhood.md#the-theorem) already
gives 90 uses of every color without the first hypothesis.

## Two common representatives

Call a member of type $X$ if just $x$ is singleton, of type $Y$
if just $y$ is singleton, and of type $D$ if both are singleton.

**Local lemma.** Suppose $X,Y$ are members of the indicated
types. Suppose also that $P_x(X)=\{e\}$, $P_y(Y)=\{f\}$ and
$$
                   e\in P_x(Y),\qquad f\in P_y(X).
$$
Then every neighbor of $X$ is of type $Y$. Adjacency of $X,Y$
is not required. We give the finite proof below.

To see the dichotomy, if both types $X,Y$ occur, take a shortest
path between them. Its internal members are all of type $D$.
On a transition a singleton point must be chosen and keeps
its name on the other side. Thus $e$ and $f$ satisfy the
hypotheses of the lemma, even through any number of internal
members. The first step already gives a member of type $Y$.
On every edge between types $X,Y$ the lemma applies in both
directions, so by connectedness the two types alternate on
the entire component. If one type is absent the other singleton
name is present everywhere and its point is constant along edges.

## Checking the local lemma

Use the [integer checker](pinned_singleton.cpp). Mark a
four-set as active only when it must lie in the given component.
Keep a list of possible colors for each of the 792 five-sets,
initially all four. Prescribing a member activates it and
assigns the specified extension colors. Propagate the following
necessary rules until stable or contradictory.

1. A forced color is forbidden on disjoint five-sets.
2. At every active member the required minimum counts for
   $p,q,x,y$ are $2,2,1,1$. If only the required number of
   sites are still possible for a color, force all of them.
   Fewer give a contradiction.
3. At an active member, if two extensions are forced in one
   of $x,y$, the other must be singleton. Exclude a second
   occurrence once one is forced.
4. When four forced extensions at an active member exhibit a
   transversal, activate the opposite member and force its
   colors on those representatives.

An empty list is a contradiction. In a second pass at any
extension of an active member we can try one color and run
the same propagation on a copy. Delete the color if this
produces a contradiction. Repeat to stability. All these
tests use only necessary conditions.

Identify $e,f$ with points 10 and 11, respectively. In the
remaining ten positions write 0 for membership and $1,2,3,4$
for exterior colors $p,q,x,y$. The two words at $X,Y$ have
multisets
$$
        000011224i,\quad i\in\{1,2,4\},\qquad
        000011223j,\quad j\in\{1,2,3\}.
$$
Indeed each protected color occurs at least twice and the
nonsingleton flexible color needs at least one more point
besides its common representative. Sort the first word, then
the second within ties, by relabeling those ten points. This
leaves 2,821 cases. Of these 76 survive propagation and eight
survive the second pass.

For each survivor take every transversal at $X$, including
every choice of the $y$ representative. At its opposite $Z$
the four representatives retain their colors. **The $x$
representative must be $e$** since $P_x(X)=\{e\}$. If $Z$
is not of type $Y$, its $x$ part must therefore be exactly
$\{e\}$, whether or not $y$ is also singleton. Enumerate the
$4^4$ assignments to the other four exterior points of $Z$,
which are precisely $X$. Keep those with $P_x(Z)=\{e\}$
and both protected counts at least two. All 4,800 retained
assignments lead to a contradiction under propagation.
This proves the lemma. Run in this directory with

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra pinned_singleton.cpp -o /tmp/pinned_singleton
leancap-run /tmp/pinned_singleton
~~~

## The eleven-point reduction

For a component of odd interlacing parity, nonbipartiteness
follows from the [signed word identity](Separated-Four.md#projecting-the-component).
Delete the common singleton point and its color. Every
transition used that point as a representative. The same
members and transitions remain, with interlacing parity
unchanged in the induced order. All remaining extensions
of members are colored consistently and properly in the
three other colors. The possible profiles are permutations
of $3,2,2$, $3,3,1$ and $4,2,1$, with $p,q$ still protected.

The [ordered-pair theorem](Signed-Pairs.md#the-result)
now gives **at least 90 members**. Restoring the singleton
gives at least 90 distinct sites of its color. If all
profiles are $3,2,2$ in some order, [each remaining color
also has at least 90 distinct sites](Distinct-Extensions.md#the-sharp-bound-on-eleven-points).
The remaining counting question is whether each of those
three shadows still has size at least 90 when the other
two profiles are allowed. A bound on the number of members
alone does not control repetitions in a prescribed color.
