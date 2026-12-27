# Two successive tests of an almost tight matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The [eleven-loss classification](Eleven-Deficits.md#the-bounds)
now supplies the hypothesis for arbitrary point weights.

## The conditional bound

Let $D$ be a multiset of five-sets on twelve points. A perfect
matching retains each occurrence containing none of its edges.
A **layer** consists of all ten transversals of five of the
edges choosing a specified end exactly twice, one specified end
per edge. The sixth edge is the spare.

Suppose that **whenever a matching retains at most eleven
occurrences, the retained multiset contains a layer**. Then
$$
                             |D|\ge52.
$$
In fact if any matching retains at most eleven, then $|D|\ge53$.
At minimum twelve or above use the
[abstract covering theorem](Matching-52.md#an-abstract-covering-theorem).
Here we prove the stronger conclusion in the other cases.

## The change of reference

Fix a minimizing matching $M$ retaining a layer $F$ and put
$L=|D|$. Use [the three averages](Matching-48.md#three-averages-around-a-layer)
with their precise labeling. Thus $M$ pairs $i$ to $i+5$ for
$0\le i<5$ and has spare $(10,11)$. Its specified ends for $F$
are $0,\ldots,4$. The three test matchings $A,B,C$ retain
respectively two, four and one members of $F$. Take uniform
translates by the group permuting the five ordered edges and
allowing the spare ends to switch.

If a test matching $X$ retains at most eleven, choose a layer
$G$ among those retained. Put
$$
  f=|\{S\in F\setminus G:X\text{ retains }S\}|,\qquad
  g=|\{S\in G\setminus F:M\text{ retains }S\}|.
$$
Since each layer already accounts for ten occurrences, both
$f,g\le1$. Repetitions can only make the available room smaller.
For $X=B$ this is impossible, since the four retained members
of $F$ omit two different edges twice each. For $X=A$ their
two omissions differ, hence $f=1$. In this case **$g=1$**.
Moreover writing $t$ for the unique site counted by $f$, we have
$$
    t\text{ meets the spare of }G\text{ once and takes at most
    three of its five specified ends}.                         \tag{1}
$$

Try each of the six omissions of $A$ and each of $2^5$ choices
of specified ends. Make $G$ by taking those ends in every choice
of two positions and the other ends elsewhere. The counts by
$(f,g)$ are

| $f$ | $g=0$ | $g=1$ | $g=2$ | $g=3$ | $g=4$ |
|---|---:|---:|---:|---:|---:|
| 1 | 0 | 12 | 0 | 8 | 0 |
| 2 | 8 | 32 | 108 | 0 | 24 |

In the twelve cases, the number of specified ends taken by $t$
is $0,1,2,3$ with frequencies $2,4,2,4$ respectively. The
[replay](layer_return.py) also gives the two types together.

## Using the change twice

If $M$ retains ten, we have $g=0$ for any such comparison.
Every translate of $A$ and $B$ therefore retains at least twelve.
The [average identity](Matching-48.md#three-averages-around-a-layer)
charges exactly $12/5$ to every member discarded by $M$, so
$$
     \tfrac{12}5(L-10)\ge 6(12-2)+3(12-4)+2(10-1)=102.
$$
This gives $L\ge53$.

Suppose now the minimum is eleven. At **any** minimizing
reference matching write the occurrences as a layer $F$ and
one extra $e$. Write $(a,z)$ for the numbers of specified ends
and spare points taken by $e$. These determine its orbit.
Let $w$ be the expected charge to $e$ from $A,B,C$ with weights
$6,3,2$. For $A$ to retain eleven, $e$ must be the unique site
counted by $g$ in one of the twelve cases. Let $p$ be the fraction
of the orbit of $e$ which occurs in that role, counting each
possible site once. Thus the probability that a random translate
of $A$ retains eleven is at most $p$.

| $a$ | $z$ | Size | Size times $w$ | Size times $p$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 5 | 0 |
| 0 | 1 | 10 | 50 | 0 |
| 1 | 0 | 5 | 25 | 0 |
| 1 | 1 | 40 | 152 | 1 |
| 2 | 0 | 10 | 26 | 0 |
| 2 | 1 | 60 | 156 | 1 |
| 3 | 0 | 10 | 26 | 0 |
| 3 | 1 | 40 | 152 | 1 |
| 4 | 0 | 5 | 25 | 2 |
| 4 | 1 | 10 | 50 | 1 |
| 5 | 0 | 1 | 5 | 0 |

The fourth column counts all members of the orbit retained
by each fixed matching with the indicated weights. The last
column counts the six different extra sites from the twelve cases.
Both tables can be checked with `python3 -B layer_return.py`.

Averaging gives
$$
 \begin{aligned}
       \tfrac{12}5(L-11)+w
             &\ge6(12-p-2)+3(12-4)+2(11-1)\\
             &=104-6p .
 \end{aligned}
$$
If $L\le52$, then $w+6p\ge28/5$. Since $w\le5$, an actual
translate of $A$ must retain eleven, using the same inequality
with its actual probability in place of $p$. Make **that**
matching the reference, with layer $G$ and extra $t$. By (1)
we have $z=1$ and $a\le3$ in its own coordinates. Every such row
has $w+6p\le5$, a contradiction. This proves the bound.
