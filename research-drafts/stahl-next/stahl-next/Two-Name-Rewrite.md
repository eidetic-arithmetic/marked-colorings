# Rewriting whole names in a rank contraction

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Astra found the two majority names to change in the [simultaneous example](All-Pair-Contraction.md) and the balanced-row obstruction. We give general tests, retain the deleted points' names too, and quantify changes on the ordinary part of that example. Sol checked the construction against the original families.

## Two different costs

Delete $x,y$ from $N$, where $|N|=2k+h$ and $h\ge2$. Write $M=N\setminus\{x,y\}$, $r=k-1\ge1$. A row has size $r$ in $M$ and a bare site has size $k$ in $M$. A retained occurrence must remain compatible with **every** new use of the same name. We may add occurrences. Distinguish the number of old incidences erased from the number of names suffering any erasure.

**Theorem.** In the construction of [All-Pair-Contraction](All-Pair-Contraction.md#the-theorem), for every deleted pair, redistribute its mark units in any manner among the remaining points, keeping all other units in place. Write $e'$ for the result. There are simultaneous lists on rows and bare sites of sizes at least $1+e'(S)$ in the original palette. Disjoint sites have disjoint lists, also across the two layers. **Every old bare occurrence survives except possibly those of the same two majority names $u,v$**, independent of the pair and redistribution. At most $O_h(4^k/k)$ old occurrences need be erased.

For $h=2$, odd $k$ and deletion of the two points of the auxiliary block $P$, **every** contraction, even allowing an arbitrary new marking of the same total, has to erase $\Omega(4^k/k^2)$ ordinary bare occurrences of $u,v$ alone. These are outside all the local modifications in the construction.

Thus a contraction that must erase exponentially many memberships can be done by rewriting two names. The example uses $W+h+2$ names. The next two operations are valid at **any** price. We identify where the application uses the extra name.

## Saturate one layer and leave two names free

Here is an exact test for contraction with arbitrary protected occurrences. Prescribe an intersecting family of bare sites for each name except two which are completely free. We may impose lower demands on any rows and bare sites, writing $d(S)$ for the demand and zero elsewhere.

For each protected name extend its prescribed family to some inclusion-maximal intersecting family $\mathcal B$ on the bare layer. Use the name on $\mathcal B$ and on **all** rows $A$ with
$$
                        A+z\in\mathcal B\qquad(z\in M\setminus A).             \tag{1}
$$
There is no further conflict test within this name. Two disjoint rows could be extended to disjoint bare sites since $h\ge2$. A row disjoint from a bare site could likewise be extended away from it. Conversely a row meeting every member of $\mathcal B$ satisfies (1) by maximality.

Subtract from each demand the number of names just supplied, obtaining a possibly negative integer $b_S$. Use the disjointness graph of the two layers. The necessary and sufficient test for **these** choices of maximal extensions is
$$
 \begin{aligned}
 b_S&\le 2,\\
 b_S+b_T&\le2 && (ST\text{ an edge}),\\
 \sum_{S\in C} b_S&\le |C|-1 &&(C\text{ an odd cycle}).
 \end{aligned}                                                        \tag{2}
$$
Necessity follows by counting the two independent sets on each tested graph. For sufficiency discard vertices with $b_S\le0$. A vertex requiring both names is isolated. The remaining vertices needing one name induce a bipartite graph, since any odd cycle on them violates (2). Give both names to the isolated demands of two and use a bipartition on the others.

A contraction retaining the prescribed occurrences exists **if and only if some simultaneous choice of the maximal extensions passes (2)**. In one direction we have constructed it. In the other, start with any successful allocation. For each protected name add to its bare support all bare extensions of all rows using it. These sets together are still intersecting. Complete to a maximal family. The original rows using that name all pass (1), so the two remaining names suffice. In width two the choices on the bare layer are simply one end of each complementary pair for each name, respecting the prescriptions.

For fixed extensions (2) consists entirely of linear inequalities on a redistributed marking, including before clipping the negative residuals. Integrality remains necessary. This test permits the complete replacement of two supports. It differs from [choosing one member from each paired lift](Stahl-After-Five-Appendix.md) even when both operations finish with Boolean tests. A failure for one choice of extensions is local to that choice.

## Paying for displacements by changing a different name

Here is a sufficient criterion which makes no search over maximal extensions. Give every point name $a$ a center $i(a)\in M$, realizing $e'$ by the numbers assigned. Its old protected bare family is $\mathcal F_a$. Start it as a star on the two layers. Retain all of $\mathcal F_a$, deleting from the new star every site disjoint from some **exception** $T\in\mathcal F_a$ with $i(a)\notin T$. This is intersecting. Put
$$
                    B(a,T)=\{S:i(a)\in S,\ S\cap T=\varnothing\}
$$
on the two layers. The losses at $S$ count distinct names $a$ with $S\in B(a,T)$ for some $T$.

Start auxiliary names $j$ on intersecting families $\mathcal Q_j$ supplying at least one per site. Include any protected old auxiliary occurrences $\mathcal H_j$ as well, requiring $\mathcal Q_j\cup\mathcal H_j$ intersecting. Assign each exception $(a,T)$ to an auxiliary name $j$ satisfying the following conditions.

* Every $Q\in\mathcal Q_j$ meets $T$.
* For every $Q\in\mathcal Q_j\cup\mathcal H_j$, $|Q\setminus T|\ge h$.
* Two exceptions $(a,T),(a',T')$ assigned to the same $j$ have $|T\cap T'|>h$. If $a\ne a'$, also require $B(a,T)\cap B(a',T')=\varnothing$.

Then add $j$ on **all** of $B(a,T)$. The first condition makes each payment additional to the starting auxiliary choice. The second ensures each new site meets all earlier occurrences, since $|M\setminus T|=r+h-1$. The third ensures that two payments in this name cannot be disjoint, since their union avoids more than $h$ points. At a site losing several point names the payments are distinct. These assertions include old auxiliary occurrences which already paid for a particular loss. We obtain the claimed demands on both layers. To check the last disjointness of sets of sites it suffices that $|T'\setminus T|\ge h$ or that one required center lies in the other exception.

This construction pays a union of losses at once, using a single actual auxiliary name throughout each assigned class. The hypothesis that the initial auxiliary families cover every site can be weakened as follows. Start on any subcollection, apply the payments, and leave two names free throughout. Apply (2) to the resulting residual demands. The proof of (2) for fixed columns needs only their properness.

## Application to every deleted pair

Use $R,B,P,U,V_U,u,v,c,d$ as in [the construction](All-Pair-Contraction.md#making-all-shortages-at-once). In particular $|P|=h$, $u,v$ are the majority colors, and $c,d$ are distinct colors indexed by $P$. Each chosen $U$ has size $k+1$ and $V_U=N\setminus U$. Recall the separation conditions
$$
 \left||U\cap R|-k/2\right|\ge6h+10,\qquad
 |U\cap U'|\ge2h+1,\quad |U\setminus U'|\ge2h
$$
for distinct choices. Throughout take $k$ sufficiently large for fixed $h$.

Assign the old point names from retained points to their original centers and the names from $x,y$ according to the desired redistribution. The only possible exceptions are bare facets $T=U-i$ carrying the first copy of name $i$. This includes $i=x$ or $y$ if the facet is bare and misses the new center. If $U$ contains a deleted point only the facet dropping that point can be bare. Thus when two exceptions come from the same $U$ their centers are still the original $i,i'$ and the two sets of sites needing payment cannot intersect. Their facets meet in $k-1$ points. For different $U,U'$ the facets meet in at least $2h-1>h$ points and differ in at least $2h-1$ places on each side. These are exactly the last conditions of the payment rule. We will use just $c$ for all payments.

Choose $P'\subset M$ of size $h$ containing $P\cap M$. Identify its positions with the old $P$ labels, keeping every retained position. Partition the rest into odd blocks $R',B'$ of total size $2r$ with $|R'|=r$ or $r+1$ as parity requires. We can have $|R\mathbin\triangle R'|,|B\mathbin\triangle B'|\le4$. Indeed two points of the original blocks are unavailable, and moving at most two more between them suffices.

On both layers choose $u$ or $v$ for a strict majority of its new block, resolving double majorities arbitrarily. If there is no majority, choose the first position present in $P'$ in a fixed order. Such a position exists since the two lower halves total $r-1$. This is the only step requiring a complete ordinary coloring with $h+2$ auxiliaries. It gives the starting $\mathcal Q_j$. Protect all old bare occurrences of the $P$ labels and leave $u,v$ unprotected.

Any new starting site $Q$ of a $P$ label has $||Q\cap R|-k/2|\le h+5$, by the two half bounds and the four changes of block membership. This also holds on the original ordinary $P$ sites. The remaining old $P$ sites miss at most $h$ points of a $U$ or $V_U$, so their absolute deviation is at least $5h+9$. Any site of size $k$ with this deviation meets every new starting $P$ site. In fact disjoint sets of sizes at least $k$ and $k-1$ in $N$ leave at most $h+1$ points unused, so their two $R$ counts sum to within $h+1$ of $k$. For the old ordinary $P$ sites, the old and new occurrences of one name meet at the retained position. No bare ordinary occurrence through a deleted position survives the restriction to $M$. This proves compatibility for all $P$ names.

In particular each new starting site of $c$ meets every exceptional facet $T$. Such a site also has at least $h$ points outside $T$, by the difference of the $R$ counts and the size difference at most one. The same outside bound holds for old ordinary sites of $c$. The old exceptional sites of $c$ all miss at most $h$ points of some $V_{U'}$, because the moves on the $U'$ side use $d$ instead. But $|V_U\cap V_{U'}|\ge2h+1$ by separation, also for $U'=U$ by size. Hence those sites have at least $h+1$ points outside $T$. This completes the payment test, proving simultaneous retention.

Only $u,v$ can suffer erasures. An ordinary bare majority site keeps its color unless its old majority block count was within a fixed constant of half. Each such layer contains $O_h(4^k/k)$ sites by the product of the two central binomial estimates, using the old block and its complement. The only added old majority sites are the single $T_U^{a_U}$ per choice. The radius-one Johnson balls around the choices are disjoint, each of size $1+(k+1)(k+h-1)$, so their number is $O_h(4^k/k^{5/2})$. This proves the upper bound.

## Even ordinary majority sites must move

Let $h=2$, $k=2t+1$, and delete $P$. Both old majority blocks have size $k$. Consider the $D=\binom kt^2$ rows taking $t$ points from each. Choose independent cyclic orders on the two blocks and take length-$t$ windows starting at the same index in both orders. Reading indices in steps of $t$ gives a $k$-cycle of disjoint consecutive rows. Every point occurs $t$ times. Even after arbitrary redistribution of the total $W$, the demand on that cycle is $k+tW$. Each name supplies at most $t$, so the $W+2$ names other than $u,v$ fall short by one.

Uniformly random orders therefore force at least $D/k$ balanced row occurrences of $u,v$ in the new assignment. Each conflicts with $t+1$ old ordinary bare occurrences of the same color, obtained by dropping one point of the other block from the complement of the row. Every such site has block counts $t,t+1$ and was untouched by the old modifications. One erased occurrence can serve at most $k$ rows. The necessary number of erasures is at least
$$
                       \frac{(t+1)D}{k^2}=\Omega(4^k/k^2).
$$
This uses the same capacity principle as [the fixed-pair obstruction](Bare-Contraction.md#the-simultaneous-count). Here the two names singled out by the lower bound also suffice for the rewrite on the very same coloring, when the redistribution only moves deleted units.

## What remains at one fewer name

For a saving, reserving two names leaves $W+h-1$ other columns. Star copies plus $h-1$ simple point tests need not serve enough rows to pass (2). For example, taking $h-1$ distinct extra stars leaves $2r+1$ points outside them. The length-$r$ windows in that ground give an odd cycle needing one name everywhere. More generally, if the $W$ assigned columns give no extra occurrences away from their new centers, a successful contraction itself gives an ordinary $(h+1)$-coloring of the rows by the remaining columns. Thus the **positive use** of displaced occurrences matters at the saving price. Merely finding auxiliary names to pay for deleted memberships cannot suffice.
