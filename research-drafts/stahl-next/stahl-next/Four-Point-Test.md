# A four-point test allowing missing single extensions

**Jason Gray and Nick Etz** · Eidetic Arithmetic
Research draft with OpenAI Codex assistance in the proof, checker and exposition.

## Ninety misses with two points common to the doubles

Let green, red and blue be intersecting families of five-sets on twelve points. Say that $ab$ is a transversal pair of green, so every green member meets $\{a,b\}$. On the ten other points call $A$ a double when both $a+A$ and $b+A$ are green.

**Theorem.** If the doubles all contain some fixed pair $xy$, at least **90** sites are missed. The single extensions may avoid $xy$.

This removes the extra condition on the singles in the [earlier four-point theorem](Four-Roles.md#a-pair-inside-the-doubles-at-twelve-points). Together with the [inverse theorem](Eleven-Inverse.md#twelve-doubles-are-necessary) and [two-leaf bound](Two-Leaf.md#theorem), this says that in a strict improvement, after maximal extension, at most one transversal pair occurs in total. If there is one, at least twelve doubles are required and their intersection has size at most one.

## A test without a transversal pair

Distinguish four points $S$ and call the eight others $U$. Each of the following conditions concerns green alone.

1. No green site is contained in $U$.
2. For each four-set $A$ of $U$, at most one site $A+i$, $i\in S$, is green. For at most **26** four-sets is there even one.
3. For every triple $e$ of $U$ there are three distinct pairs $P$ of $S$ with empty total intersection such that $e+P$ is outside green for all three.

**Claim.** Under these conditions there are at least **90** misses. The three tested pairs may depend arbitrarily on $e$.

To obtain the theorem suppose there are at most 89 misses and set $S=\{a,b,x,y\}$. Condition 1 follows at once. By the inverse theorem at least twelve doubles occur. Write them as $xy+J$ for edges $J$ on $U$. Each green single extension on $A\subset U$ meets every edge, by testing it against the opposite extension of each double. Its complement in $U$ therefore spans a clique in a graph with at most 16 edges. There are at most $\binom64=15$ such four-cliques by Kruskal–Katona, since $16=\binom62+\binom11$. This proves condition 2, as no $A\subset U$ can be a double. For condition 3 use $xy$, $xi$, $yj$ for some $i,j\in\{a,b\}$. Indeed neither $x+e$ nor $y+e$ can be a double, and $xy+e$ avoids $ab$.

## Counting by the number of appearances

Keep one of red and blue where available on the $4\cdot70$ sites $A+i$. Denote the resulting counts over $A$ by $r_A,s_A$. Put
$$
        F_j=\sum_A (j-r_A-s_A)_+,\qquad j=3,4.
$$
By condition 2 these sites lose at least $F_3$ and at least $F_4-26$.

In the block indexed by $e$ take the bare $U\setminus e$ and the three sites of condition 3. For one color let $h$ be the number of distinct special points it uses on $A+i$ with $A\cap e=\varnothing$. An extension $e+P$ can receive this color only if $P$ contains all $h$ points. Accordingly at least $\min(3,h)$ extensions are forbidden. This uses the empty total intersection for $h=1$ and distinctness for $h=2$.

If the two resulting prices are $p,q$, at least $\min(p,q)$ sites in the block are missed. Indeed using at most one color on the extensions gives this directly. Using both loses the bare site and at least $(p+q-3)_+$ extensions, which suffices for $0\le p,q\le3$ integral. Therefore the weaker block sum
$$
 B=\sum_e\min\left(3,\max_{A\cap e=\varnothing}r_A,\max_{A\cap e=\varnothing}s_A\right)
$$
is a lower bound for these losses. The blocks are disjoint. A strict improvement requires
$$
              F_3+B\le89,\qquad F_4+B\le89+26.       \tag{1}
$$

## Shifting all four special points together

On just the sites $A+i$, [shift red and blue oppositely](Opposite-Shifts.md#opposite-shifts) first in $S$, then in $U$. Intersection within each color and disjointness of the two lists are preserved. The special shifts have no effect on the counts. They make each color use an initial segment of its own order at every $A$, a property preserved by the ordinary shifts.

For a transposition in $U$, counts of one color on exchanged four-sets become the maximum and minimum, and the other color takes its maximum in the opposite direction. Thus $F_4$ is unchanged and $F_3$ cannot increase. Indeed the two sums of red and blue counts are either unchanged up to order or move inside their old range with the same total. Use convexity of $x\mapsto(3-x)_+$.

For $B$, a fixed triple has unchanged maxima. For exchanged triples, one color's new maxima are at most the larger and smaller of its old maxima respectively. On the side taking the smaller bound, a disjoint witness either works for both triples or survived only because its mate was present. The other color takes the smaller bound on the opposite side. At each level $l=1,2,3$ let $a,b$ count the sides where each color's old maximum reaches $l$. There were at least $(a+b-2)_+$ common sides. The bounds just obtained put the new attaining sides inside two segments of lengths $a,b$ beginning at opposite ends, with at most $(a+b-2)_+$ common sides. Sum over levels. This proves preservation of (1).

At termination red's maximum for $e$ occurs on the first four points of $U\setminus e$ and blue's on the last four.

## Integer certificate

The [checker](four_point_test.cpp) excludes the two necessary inequalities (1) after shifting. It uses 560 Boolean variables, one per color and site $A+i$. In each color number the positions $0,1,2,3$ in its preferred order. Impose the initial segments, the adjacent shifts in $U$, mutual exclusion at the same physical position (indices summing to three), and exclusion of distinct positions of the same color on complementary four-sets. When $A$ lies coordinatewise below its complement, red cannot occupy the second position at the complement, since shifting would force two red positions also on $A$. Similarly blue cannot occupy the second position on $A$.

For each weight $w$ in $4,1,27,11$, (1) implies
$$
                 F_4+(w-1)F_3+wB\le89w+26.            \tag{2}
$$
For $F_3$ charge one when red position $l$ and blue position $2-l$ at $A$ are both false, $0\le l<3$. For $B$ charge one for each $l<3$ true in both colors on their respective maximizing four-sets for $e$. In each case the initial segments give precisely the desired count. The total number of false variables is $280+F_4$.

Use the two literals of each variable in the [integer flow test](Four-Roles.md#the-integer-check). A truth assignment puts true literals on the source side and false ones on the sink side. Each hard implication and its contrapositive receive capacity 100000. For a priced forbidden pair of literals, direct each to the negation of the other with the indicated price as capacity. For a forced literal use hard arcs from the source to that literal and from its opposite to the sink. Charge one per false variable by these last two arcs at unit capacity for the positive literal.

The cut of a valid assignment thus costs twice the left side of (2) plus 560. A larger flow than twice $280+89w+26$ excludes the branch. The residual cut otherwise only suggests the next variable to split. Both truth values are checked, and every leaf is excluded by an integer flow.

Run with assertions enabled.

```sh
leancap-run g++ -std=c++17 -O3 -Wall -Wextra four_point_test.cpp -o /tmp/four_point_test
leancap-run /tmp/four_point_test
```

The replay visits **2,863** nodes including the root.

## Where the numerical test stops

The number 26 is best possible for (1) with just the stated shift, exclusion and intersection constraints. In increasing order of the four-set bit masks on $U$ the strings
```text
r  4444444444220004444422000222000000044444220002220000000222000000000000
s  0000000000001110000000111111111444400000111111114444444111444444444444
```
give $F_3=28$, $F_4=55$ and $B=61$. Use the first $r_A$ special indices for red and the last $s_A$ for blue. The replay also checks this example. It shows that an allowance of 27 admits (1) in the relaxed problem. Realizing such counts with a green family and all the omitted sites is a separate question.
