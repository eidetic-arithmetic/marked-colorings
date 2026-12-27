# Two unit centers in a six-point block

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass saving on $n\ge14$ points with **six positive
weights**, at most **one** point of weight one can center a
Hilton–Milner class. The other weights can be arbitrary.

We first isolate a small fact about coloring two copies of the
four-sets. Each of the two copies uses one new point. We need
disjointness across the copies and no constraint within either.

## Two columns with a name lost at each point

Take $N\ge8$ points $V$, two further points $a,b$, and $N-3$
names $O$. Give each five-set of $V$ at least one name, and
each $X+a,X+b$ for $X\in\binom V4$ at least two, all in $O$.
Require disjoint palettes on disjoint sets. Suppose deleting
any point $v\in V$ loses at least one name among all these sites.
If $N\ge9$, we may require just one name in each column at
**one** designated four-set $Q$.

**Some name in $O$ is unused on the five-sets of $V$.**

Assume all are used there. Assign each $v$ to a name lost by
its deletion. Every use of a name must contain its assigned block,
whose size is at most five. Write $h$ for the number of unassigned
names and $r$ for the number assigned at least twice. The union
of the repeated blocks has size $s=3+h+r$, and $r\ge1$.

On the $s$ points in repeated blocks, use only sites containing
no whole block. Only the $h=s-3-r$ free names are available.
Prescribe one edge per block and the edge $ab$ and extend to a
cyclic order on these $s+2$ points. For $s\ge8$ Schrijver
requires $h\ge s-6$, so $r\le3$. For $s<8$ this follows from
the block sizes alone.

For $r=1$ the block has size four or five. Take four points
including exactly three of it if its size is four, and any four
of it if its size is five, choosing a four-set different from
$Q$. In either case at most one name is
available. For $r\ge2$ choose eight points including as many
of the $s$ as possible, and split them into two four-sets, neither
containing a repeated block. Indeed we can keep two points of
each block, one per side, since $r\le3$. If $Q$ lies in the
union of the blocks we can use two of its points in a single
block as the two to separate. Otherwise omit a point of $Q$
outside that union, possible since $N\ge9$ when $Q$ is present.
The first four-set
with $a$ and the second with $b$ need four different names, so
$$
                       h+\max(0,8-s)\ge4 .
$$
If $s\le8$ the left side is $5-r\le3$. Thus $s\ge9$.

### Ten or more points in repeated blocks

For $s=10,11$ we have $h\le5$, since two blocks have at most
ten points. Take ten points keeping an edge in each block and
complete the edges to a perfect matching. Again if $Q$ lies in
the union use an edge inside $Q$ in one of the blocks. Thus no
transversal four-set is $Q$. On the retained sites
the [two columns on a cube](paired-columns.md#theorem) require
six free names.

For $s\ge12$ there are three blocks. Any two together have at
least $s-5\ge7$ points. Thus the
[extra color from two columns](spare-column.md#theorem) requires
at least $s-5$ free names, whereas $h=s-6$.
The [omitted trace rule](spare-column.md#omitting-some-traces)
applies since $Q$ if present contains two points of one block.

### An odd cycle with only four names

There remains $s=9$. The four-name inequality forces $r=2$,
$h=4$, with block sizes four and five. Order the nine points
cyclically with the first four a mixture
of the blocks and without four consecutive points of the smaller
block, by alternating until the last point. Permute within
blocks so $Q$ is not a four-point window. Indeed every window
is mixed, and every mixed split of four admits at least twenty
sets with that split, against just nine windows. Write
$A(X),B(X)$ for the two-name choices in the columns $a,b$ on a
window $X$ of four consecutive points. Only the same four free
names are available. Passing forward by four points gives a
disjoint window, so exchanges the two lists and complements
both in the free names. After nine steps we return to the same
window. Hence $A(X),B(X)$ are complementary. But the five points
opposite the first window contain neither block and need a free
name outside both lists. This contradiction proves the fact.

## Returning to four marks

Suppose $a,b$ are two such unit centers. Use maximal classes,
and write $T$ for the other four positive points. By
[one-exception repair](repair.md#one-exception) the exceptions
are $T+b,T+a$, with identical palettes of size $W$, the total
weight. Every five-set using at most one positive point, which
if present is $a$ or $b$, avoids one or both of these palettes.
Thus the two-column system on the $N=n-6$ remaining points $V$
uses only the other $n-9=N-3$ names $O$.

For $v\in V$ the site $T+v$ needs $W-1$ names and belongs to
neither of the two classes. Those classes are absent on the
two-column system as well. All sites of that system avoiding
$v$ therefore use at most
$$
                         n-9+W-2-(W-1)=N-4
$$
names together. The two-column fact supplies a name absent on
the pure five-sets of $V$. Choose names avoiding it also on all
$X+a,X+b$, using their second choices.

Erase the two classes and the two units. Choose any remaining
name on ordinary sites containing both $a,b$. The only possible
losses are on $T+a,T+b$. Put $m=n-4$ and $p=m-8$. The chosen
ordinary names on $V+a+b$ after any singleton deletion number
at most $p+2=N-4$, by the opposite marked site at $v\in V$
and by the choice just made at $a,b$.

This is sufficient for the [four-mark theorem](four-marks.md#what-remains-to-fill).
Indeed the sites containing all four marks are used to bound
the ordinary singleton lists. The sign, replacement and
boundary arguments use only those lists and the palettes with
one through three marks. In the
[cycle argument](four-marks.md#a-triangle-and-a-further-pair),
count even the missing sites as having no name in the specified
list. Any stable site disjoint from one of them is ordinary
and already has a name in the list. Two disjoint stable sites
outside the list must still have two marks each. The proof thus
gives the same contradiction.
