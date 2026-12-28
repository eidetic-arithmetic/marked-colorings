# The saving budget survives joint observations at four sites

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Sol found the rank-four law, the pullback in rank and the test with one high set. The rank-seven certificate imposes the global pair matrix as well. These constructions address the [first experiment](Stahl-Unrestricted-Appendix.md#1-the-first-experiment-i-would-run) after `913f93849`.

## The distinction

Let $n=2k+h$, $h\ge2$. A site is a $k$-set. Put a nonnegative integer mark $e_i$ at each point, $W=\sum_i e_i$. On every collection of at most four sites require a probability law of **actual lists** of size $1+e(S)$, disjoint at disjoint sites, with identical marginals on every common subcollection. The pair matrix is indexed by pairs $(S,L)$ of a site and a possible list there. Its entries are the probabilities of simultaneous readings of the two specified lists, with a repeated site read only once.

**Theorem.** With exactly $W+h+1$ names such laws exist for every $k\ge4$. For $k\ge7$ they can also have a positive semidefinite pair matrix, in every width $h\ge2$.

All these laws use $W$ deterministic stars and one additional name at each site. They cannot extend to a single random coloring. Such an extension would use the prescribed stars almost surely at all sites and thus color $KG(n,k)$ with $h+1$ additional names, contradicting the ordinary Kneser theorem. In particular this construction gives **no saving for actual lists on all sites**. It shows why the [four-site exchange gap](Four-Site-Gap.md#a-gap-independent-of-the-number-of-layers), even combined with all unconditioned pair positivity tests, cannot settle the price. The [linear overlap law](Four-Site-Laws.md#the-exact-pair-kernel) fails the four-site requirement. We change the overlap curve.

Write $q=h+1$. Give $S$ every mark copy at its points and one label from $[q]$. In a local law partition the sites into at most $q$ blocks and assign the blocks uniformly random distinct labels. Denote by $p_{ST}$ the probability that two sites are in the same block, setting $p_{SS}=1$. With $J$ the all-ones matrix on the sites, the pair matrix is positive semidefinite precisely when
$$
                           p-J/q\succeq0 .                         \tag{1}
$$
Indeed the diagonal entries of a label block on $S,T$ are $p_{ST}/q$ and the off-diagonal entries are $(1-p_{ST})/(q(q-1))$. On constant labels we get $J/q$. On each orthogonal direction we get $(p-J/q)/(q-1)$. Adding the deterministic stars just reindexes the rows and adds zero rows.

## Three labels

First take $k=4$ or $7$, $n=2k+2$. The [certificate](saving_laws.py) gives the numerator $P(j)$ of $p_{ST}$ at intersection $j$, with denominator $P(k)$. It also gives the probabilities $u$ that three sites coincide in label. The four digits in each triple key are the three sorted pair overlaps followed by the intersection of all three. A missing key means zero. For example at rank four,
$$
  P=(0,2,3,5,9), \qquad
  9u=\begin{cases}
   1&1131,1231,2231,2232,\\
   2&2332,\\
   3&3332,3333,\\
   0&\text{otherwise}.
  \end{cases}
$$

Here is the construction on four distinct sites. For each pair $e$ let $v_e$ be the sum of the two triple probabilities containing it. Put
$$
   b=1-\sum_e p_e+2\sum_t u_t,\qquad
   x=\max\{0,b/3,\max_e(v_e-p_e)\},\qquad a_e=p_e-v_e+x.
$$
Use mass $x$ on all equal and mass $u_t-x$ on exactly the triple $t$. Opposite pairs $e,f$ can occur as two different blocks with mass $y_{ef}$ between zero and $\min(a_e,a_f)$. Use $a_e-y_{ef}$ on the partition with just one nonsingleton block $e$. The probabilities give precisely the required coincidences. Their sum is one exactly when $\sum y_{ef}=3x-b$, where each matching is counted once. The complete remaining test is
$$
     x\le\min_t u_t,\qquad
     0\le 3x-b\le\sum_{ef}\min(a_e,a_f).
$$
Fill the three intervals successively to this sum. Averaging the answers over orders is optional. A triple marginal is already determined by its three pair coincidences, its triple coincidence and uniform distinct labels on blocks. Thus every choice gives the **same law** on each common triple. Disjoint sites never agree since $P(0)=0$.

The finite check starts with one site. When adding a site, split every existing membership cell into two parts with the total new membership equal to $k$. Skip duplicates, and keep a representative under permutations of the sites. Any quadruple can be reached since every split of a representative is tried. The program checks nonnegativity, the full mass and all six coincidences with integer arithmetic on 210 and 5,257 types, respectively. No optimization software is needed to check the tables.

### The global positivity calculation

Write $P(j)=\sum_i c_i\binom ji$ by finite differences. For $0\le r\le k$ the eigenvalue numerators on the successive inclusion spaces are
$$
                  \lambda_r=\sum_{i\ge r} c_i
                 \binom{k-r}{i-r}\binom{n-i-r}{k-i}.               \tag{2}
$$
For a direct proof let $U$ sum a function over all immediate predecessors and let $D=U^*$ sum over all immediate successors. On level $a$, $DU-UD=(n-2a)I$ by counting exchanges. For $Dz=0$ at level $r$, this gives $DU^t z=t(n-2r-t+1)U^{t-1}z$. At each level the orthogonal complement of the preceding image is the kernel of $D$, so the $U^{k-r}z$ span. The matrix with entries $\binom{|S\cap T|}i$ equals $U^{k-i}D^{k-i}/((k-i)!)^2$. Applying the displayed identity gives (2), with zero when $i<r$.

At rank four the last numerator is $-1$. At rank seven the numerator sequence is
$$
        (1003990988,101547212,3311088,0,0,46560,0,3920).
$$
All are nonnegative and $3\lambda_0\ge262556\binom{16}7$, as required.

### Moving a law to larger rank

The [two-name descent](Stahl-Five.md#one-demand-suffices) on the identity coloring gives a disjointness-preserving map from $KG(2k+2,k)$ to $KG(2k,k-1)$. Iterate to the indicated base rank. On up to four source sites use the law on their **distinct** images, reading the same label for repeated images. This preserves consistency and just repeats rows and columns of the pair matrix. Add the stars on the source itself. This proves the width-two claims.

## At least four labels

There is a direct construction with no rank tables. In any four-site context each ground point defines a mask of the sites using it. Retain each mask of size at least two, with its multiplicity. A time slot can hold several disjoint masks. In a uniformly chosen slot use those masks as blocks and leave every other site a singleton. The event that any particular subset of at least two sites lies in one block has probability equal to its intersection size divided by the number of slots.

For consistency on triples these events suffice. For higher-order common subcollections they need not suffice, since several different nonsingleton blocks can occur together. Here any two distinct quadruples share at most three sites.

One can always use $D=\lfloor 5k/3\rfloor$ time slots, padding with empty slots. Match as many copies of opposite two-site masks as possible, placing each matched pair of masks in one slot. To count the slots, retain for each opposite pair just the more numerous mask with its original multiplicity, and count all larger masks. The retained two-site masks form a star or a triangle, allowing a subfamily. In the triangle case every counted mask touches at least two triangle vertices, giving at most $3k/2$ slots. In the star case let $t$ count the triples missing its center. The other slots number at most $k$ by the center load and at most $3(k-t)$ by the other three loads. Thus the total is at most $t+\min(k,3(k-t))\le 5k/3$.

Now $p$ has off-diagonal entries $|S\cap T|/D$ and unit diagonal. The constant part of the point incidence Gram contributes $k^2/(nD)$ times $J$ and the diagonal correction $(1-k/D)I$ is positive semidefinite. Hence (1) holds if $qk^2\ge nD$. For $h=3$ this holds at $k=7$ and for $k\ge8$ even without the floor. The ratio $(h+1)/(2k+h)$ increases in $h$. For smaller ranks the construction still gives the asserted consistent laws.

## One reading that breaks the construction

At width two, symmetrize the additional labels in the preceding three-label construction over permutations of the **points**, retaining the fixed stars. The pair positivity property, when present, is preserved. Every Johnson edge then has positive probability of disagreement. Otherwise all adjacent images under the descent would be identical, since distinct base sites have coincidence strictly below one. Connectivity and the existence of disjoint sites rule that out.

Even **one fixed high** $(k+1)$-set $X$ cannot be added to these laws if it must have at most $e(X)+1$ names and include each facet list. Each mark copy at a point of $X$ is forced almost surely by a facet containing that point. The common marginal on $X$ contains all these copies at once. In a law on $X$ and two facets the extra labels on the two facets must therefore agree, a contradiction.

This argument uses a prescribed high with its cap. A sample-dependent choice of high side would require additional conditioning. In an actual saving the high side can be fixed first, and the names supplying the marks need not be stars. The remaining question is how to spend the same cap when a name can change the point whose demand it supplies.

## Replay

Run `leancap-run python3 -B saving_laws.py` with Python assertions enabled. It uses only the standard library. The finite data and the proof of (2) suffice for the width-two calculation. The other widths use the mask argument.
