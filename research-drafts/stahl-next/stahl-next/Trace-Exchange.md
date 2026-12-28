# Simultaneous trace selection and an exchange on complementary pairs

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Three traces at sixteen](Trace-Completion.md#the-order-of-selection) · [Four traces in the independent audit](trace-audit/Trace-Audit.tex#page=4) · [A class covering unused points](Lower-Four-Lists.md#a-retained-class-covering-the-unused-points)

A matching **hits** a set when it contains an edge in that set. One edge can hit many sets. We consider a list of sets, with repetitions allowed. Two issues enter a deletion argument. The centers used to pay the weights have to work with the *same* matching. A minimal list without such a matching can sometimes be replaced, using incidences with names that were going to be retained. Both arguments below work without fixing a rank. The application to four triples at rank five needs no enumeration of the unmatched types.

## Localizing the failure of a common matching

For a sublist $B$ put
$$
                   d(B)=2|B|-\left|\bigcup B\right|.
$$
Here and below a sublist is a subset of the indices. Take $d(\varnothing)=0$.

**Lemma 1.** Choose any sublist $B$ maximizing $d$. The whole list can be hit if and only if $B$ can be hit. In fact **any** matching hitting $B$ within its union extends by using fresh points for the other rows. Every inclusion-minimal failure on $p$ rows has support of size at most $2p-1$, and its deficiency strictly exceeds that of each proper sublist.

**Proof.** For any sublist $A$ outside $B$,
$$
              \left|\bigcup A\setminus\bigcup B\right|\ge 2|A|
$$
by $d(A\cup B)\le d(B)$. Give every row outside $B$ two copies in Hall's theorem, using just the points outside $\bigcup B$. The resulting disjoint edges can be appended to the matching inside. A matching hitting $B$ can always be restricted to edges contained in its union. In a minimal failure no proper sublist can maximize $d$, and the empty sublist has deficiency zero. $\square$

This is the distinct-representative argument for pairing strategies, applied **after** extracting the whole part of maximum deficiency. Positive deficiency alone does not imply failure. For example, arbitrarily many copies of one pair can use the same edge.

**Lemma 2.** Every list of at most $2t-3$ sets of size at least $t$, for $t\ge2$, can be hit by one matching.

**Proof.** The case $t=2$ is immediate. If an edge lies in two or more sets, choose it. Discard all sets containing it, then delete its endpoints from the others. At least $t-1$ points survive in each, and their number of sets is at most $2(t-1)-3$. Induct. Otherwise the union of any $s$ rows has size at least
$$
                      st-\binom{s}{2}\ \ge\ 2s
$$
by pairwise intersections of size at most one. Use Hall as in Lemma 1. $\square$

For instance, any $k-1$ traces of size at least $k-2$ have a common matching for $k\ge6$. At $k=5$ any three work and four may fail. The triples $012,034,135,245$ have no repeated edge and would need eight points.

## Paying weights after choosing the matching

Let $r$ be the number of unreserved large classes, with assigned centers. At each point $x$ let $w_x-d_x$ classes be reserved at $x$, where $0\le d_x\le w_x$ are integral. The unreserved large centers have $d_x=0$. We want to delete $s\ge r$ points, removing $s+w(X)$ classes for the deletion set $X$. Write $q=s-r$ and $b=\sum d_x$. Assume there are enough debt-free points to pad the deletion, for example at least $s$ in total.

An additional candidate is a different class with either a fixed center and a trace $T$, or a flexible center in $T$. In the latter case it can use any $x\in T$ and the trace is then $T-\{x\}$. After deleting the center the main part of the class is through its trace. Further deletions hitting the trace kill that part. Any exceptional entries outside the main part must be priced separately. These descriptions may already be on a projection deleting some of the unreserved large centers.

**Theorem 3.** Suppose $q+b$ additional candidates are available, all distinct from the reserved and unreserved large classes. If their recorded sets $T$ admit a common hitting matching and each flexible set has at least three points, the deletion and payments can be made so that every surviving selected trace is hit by a single matching on the remaining points. In particular this holds when all recorded sizes are at least $t\ge3$ and $q+b\le2t-3$.

**Proof.** Fix a witnessing edge in each recorded set. Give each flexible candidate a center in its set outside this edge. If $a_x$ counts the resulting centers, then
$$
                   \sum_x(a_x-d_x)_+\ge q.
$$
Choose integers $0\le h_x\le(a_x-d_x)_+$ summing to $q$. At each point with $h_x>0$ take $h_x+d_x$ of its candidates. This uses at most $q$ points. Combine them with the unreserved large centers and pad to $s$ debt-free or selected points. Then every point of $X$ with debt is selected. Removing the unreserved large classes, reservations at the deleted points, and chosen candidates removes
$$
           r+\sum_{x\in X}(w_x-d_x)+q+\sum_{x\in X}d_x=s+w(X)
$$
classes. If a chosen witness edge is lost to the deletion, its trace is dead. The remaining witnesses are compatible by construction. $\square$

In the [order-sixteen application](Opposite-Repairs.md#matching-before-payment) this works with $s=4$ and $q+b=j-3$ for $j$ small classes. It keeps the joint choice valid even if fixed triples meet the final pairs. The old greedy rule failed at this point. At $012$ with fixed $034,156$, use $12,03,56$ and orient the first triangle at zero. The pair $12$ meets the *set* $156$ but misses its witnessing edge.

## A one-class exchange in every rank

On $Y$ of size $2k+h$, $h\ge2$, suppose $W+h+1+p$ **nonempty** intersecting families of $k$-sets cover every $S$ to demand $1+w(S)$, with $w$ nonnegative integral of sum $W$. Write $K_i$ for the whole intersection of family $i$. Suppose
$$
                   |\{i:y\in K_i\}|\ge1+w_y\qquad(y\in Y).
                   \tag{1}
$$
Take $p$ proposed removals, $1\le p\le k$. For each let all but at most $e_i$ members contain a trace $T_i$. Include $K_i$ in $T_i$ by taking the union, which does not increase the error. This enlargement is essential. Set $E=\sum_i e_i$.

**Theorem 4.** Assume that each proper sublist of the enlarged traces can be hit and that
$$
        \sum_{i=1}^p \binom{2k-|T_i|}{k-|T_i|}+E
                         <\tfrac12\binom{2k}{k},              \tag{2}
$$
with an impossible extension counted as zero. After at most **one exchange** of a proposed removal for a retained class, some matching on $Y$ leaves at most $E$ members of the removed classes free of matching edges, counted with multiplicity. It can be extended to a maximum matching of the complete graph. If the original traces cannot be hit, **any** one of the proposed removals may be returned in the exchange.

**Proof.** A common hit proves the first alternative. Otherwise $D=\bigcup_i T_i$ has at most $2p-1$ points by Lemma 1. Fix any $h$-set $H$ outside $D$, possible since $p\le k$. All the incidences (1) at points of $H$ are in retained classes.

Suppose no retained core meets $H$ twice. At least $h+w(H)$ different retained classes are then unusable on $Y\setminus H$. Of the $W+h+1$ retained classes at most $1+W-w(H)$ can contribute there. Each contributes at most one incidence to a complementary pair of $k$-sets. The total demand on each pair is $2+W-w(H)$. Consequently the proposed removals must supply at least one incidence on **every** pair. This is impossible by (2), which bounds their total number of incidences on this ground.

Thus some retained class has two core points in $H$. Remove that class instead of any one of the $p$ chosen classes. Use the pair of core points as a matching edge. All other proposed removals have simultaneous witnesses *inside* $D$ by hypothesis. Only their exceptional members can remain. $\square$

The argument proves an incidence condition for larger failures as well. For any proposed removals obeying (2), if $H$ is disjoint from their cores then some retained core contains a pair of $H$. Equivalently, on the points outside the removed cores the graph joining pairs in retained cores has independence number less than $h$. This assertion needs neither a bound on $p$ nor any matching hypothesis. To turn it into one exchange, the surviving witnesses have to avoid the chosen pair.

**Corollary 5.** Under (1) and (2), for $p\le\min(k,2t-2)$ traces of size at least $t\ge2$, there is always such a removal and matching. If $p\le2t-3$, the given removals themselves suffice without (1) or (2).

This follows from Lemma 2 on proper sublists. In the regime $p=k-1$ with traces of size at least $k-2$ and at most two errors each, (2) holds for every $k\ge5$. The left side is at most $(k-1)(\binom{k+2}2+2)$, which is 92 at five against 126. Its ratio on passing from $k$ to $k+1$ is at most $\frac{k}{k-1}\frac{k+3}{k+1}<2$, while the right side grows by more than three.

## The four triples at sixteen

Take the positive restrictions on twelve points in [Section 4 of the trace audit](trace-audit/Trace-Audit.tex#page=4). When four positive lists are to be removed there are $W+7$ positive restrictions. Exactly the weight of the deleted four points many families are absent, giving (1) by coverage of the opposite sites. Suppose the four lists are through triples up to two outliers each. Apply Corollary 5 with $k=5,h=2,p=4,t=3$. The matching leaves at most **eight** entries from four removed lists, contradicting [ten losses](ten-losses.md#theorem) for the $W+3$ retained names. This avoids both the seven-type enumeration for this case and the separate estimate on extensions with core points outside the triples. It does not replace the payment tests involving flexible pairs.

For $k\ge6$ the matching part of this particular $k-1$ row test is automatic. A rank-independent application to Stahl still needs a source of sufficiently long traces and a lower bound on the losses of the retained names. The matching argument does not posit either one.
