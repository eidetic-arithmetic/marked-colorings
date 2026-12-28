# Repeated displacements of the same name

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models. Sol contributed the overlap counting argument, the width-two bound, the all-center concentration argument and the local exchange test.

## Any ownership, any width

Let $n=2k+h$, $k\ge2$, $h\ge1$, and let the nonnegative integral marks have sum $W$. Suppose that disjoint $k$-sites have disjoint lists, the palette has $W+2u+h-1$ names, and the lists have sizes $e(S)+u$ for an integer $u\ge1$. One can always trim to these sizes. The [unrestricted Stahl problem](Stahl-After-Five.md#the-unrestricted-problem-in-one-normalization) needs just $u=1$.

Designate $e_i$ different names for each point $i$, using no name twice. This is arbitrary. All other names are free. Put
$$
   N_k=\binom nk,\qquad \alpha=\binom{n-1}{k-1},
   \qquad Q=\binom{k+h-1}{h},\qquad D=(h-1-uh/k)\alpha.
$$
Let $p_*$ be the larger of $k/(nQ)$ and the [sorting bound (1)](Sorting-Spheres.md#a-logarithmic-gain-in-all-fixed-widths).

A displacement is a membership of a designated name $c$ on a site missing its owner $i$. Write $H$ for the number of displacements. At each $k$-site $T$ through $i$, count
$$
       a_c(T)=\#\{S:S\cap T=\varnothing,\ c\in P(S)\}.
$$
Only displacements enter this count. Put $L=\sum_{c,T}(a_c(T)-1)_+$, where each $T$ contains the owner of $c$.

**Theorem.** Every designation satisfies
$$
   H\ge N_k p_*,\qquad
   \sum_{c,T} a_c(T)=QH,\qquad
   L\ge(Q-1)H-D.                                                \tag{1}
$$
Consequently for fixed $h\ge2$ and all sufficiently large $k$,
$$
                        L=\Omega_h(\alpha\log k).                \tag{2}
$$
In fact at least half of the displacements each have at least $Q/2$ sites $T$ through their owner disjoint from the displaced site at which $\Omega_h(\log k)$ sites in the complement of $T$ use the same name. The constants do not depend on $u$ or the marks. In width two one has the explicit bound
$$
                L\ \ge\ kN_k/(k+1)^2 \quad\text{at every rank}.     \tag{3}
$$

### Charging the omissions

There are $2u+h-1$ free names. Apply $u-1$ [two-name descents](Rainbow-Transfers.md#keeping-one-unit-of-surplus) to the free lists alone. This gives a partial proper coloring with $h+1$ names, covering every site that had at least $u$ free names. Thus at least $N_k p_*$ sites had fewer, by sorting and by the stable-set test. Each of these needs a displacement.

Every name occurs on at most $\alpha$ sites by Erdős–Ko–Rado. The total deficit from this cap over the entire palette is exactly
$$
                (W+2u+h-1)\alpha-W\alpha-uN_k=D.
$$
Thus the designated names have total deficit at most $D$. Their nominal stars have exactly $\alpha$ sites apiece, so the number of missing owned memberships is at most $H+D$. Each positive $a_c(T)$ requires such an omission at $(c,T)$. Each displacement contributes to exactly $Q$ of these counts. This gives (1).

At fixed $h$, $Q=\Theta_h(k^h)$ while $p_*=\Omega_h(k^{-h}\log k)$. Hence $QH=\Omega_h(\alpha\log k)$, and (2) follows. More precisely let
$$
               t=\frac{QH}{4(H+D)}.
$$
The pairs $(c,T)$ below $t$ account for at most $QH/4$ incidences since there are at most $H+D$ positive pairs. Thus at most half the displacements can have fewer than $Q/2$ pairs at or above $t$. Now $t=\Omega_h(\log k)$ by the same bounds. All these witnesses share their designated name and avoid its owner.

For $h=2$, write $m=k+1$. Then $Q=\binom m2$, $k/(nQ)=1/m^2$ and $D\le (m-3)N_k/(2m)$. Substituting in (1) gives
$$
        (Q-1)N_k/m^2-D\ \ge\ (m-1)N_k/m^2.                              \tag{4}
$$

## Large connected families within one name

Join two displacements of the **same** name when their sites differ by at most $h$ exchanges. These are precisely the pairs counted together at some $(c,T)$. For sites at exchange distance $j\ge1$, their union avoids the owner and has size $k+j$, so the number of such common witnesses is
$$
                  w_j=\binom{k+h-1-j}{k-1},
$$
zero if $j>h$. Write $B_j$ for the number of unordered pairs at distance $j$ inside the same designated name. Thus
$$
   \sum_{j=1}^h w_jB_j=\sum_{c,T}\binom{a_c(T)}2
       \ \ge\ \max\left\{L,\ \frac{(QH)^2}{2(H+D)}-\frac{QH}{2}\right\}. \tag{5}
$$
Use $a-1\le\binom a2$ for positive $a$, and Cauchy–Schwarz on the at most $H+D$ positive counts. The right side is $\Omega_h(\alpha(\log k)^2)$ at fixed width. At width two we have $kB_1+B_2\ge kN_k/(k+1)^2>0$ in every rank.

There is a stronger conclusion about how these overlaps fit together.

**Theorem.** For every fixed $h\ge2$ and sufficiently large $k$, at least half the displacements belong to components of size at least
$$
                         \exp(c_h(\log k)^{1+1/h}).                \tag{6}
$$
This does not bound the number of names in the palette or require the same name in different components. It applies to every designation.

**Proof.** Put $b=k+h-1$. Within one component of a name owned by $i$, take complements in the ground minus $i$. These are $b$-sets. The $(k-1)$-shadow consists precisely of the sets $T-i$ at which the component contributes to $a_c(T)$. Two distinct components of that name have disjoint shadows by the definition of adjacency.

If the component has size $\binom{x}{b}$ with real $x\ge b$, its shadow has size at least $\binom{x}{k-1}$ by the Lovász form of Kruskal–Katona. Hence the ratio of total incidences to shadow size in the component is at most
$$
             Q\frac{\binom{x}b}{\binom{x}{k-1}}
                          =\binom{x-k+1}{h}.                      \tag{7}
$$
Over the components for which this bound is less than $QH/[2(H+D)]$, the total incidence count is at most $QH/2$. Every other component has $x\ge b+c'_h(\log k)^{1/h}$ for large $k$ by (1). Taking $\ell=\lfloor c'_h(\log k)^{1/h}\rfloor$, its size is at least $\binom{b+\ell}{\ell}\ge(b/\ell)^\ell$. This proves (6).

In particular the [separated point-name construction](All-Pair-Contraction.md#point-names) cannot reach a saving in any fixed width at large rank, even if all its free memberships are changed. For a fixed point its exceptional sites are facets $U-i$ for distinct choices containing that point, separated by at least $2h$ exchanges. The width-two statement rules out every such rule with separation at least three, with no lower bound on the rank. This obstruction uses neither a reference partition nor a choice of poles.

## A local exchange at an isolated displacement

Fix the designation and among all exact savings minimize $H$. If a displacement $(c,S)$ is isolated in the graph above, then **every free name absent at $S$ occurs on a site in the complement of $S+i$**, where $i$ owns $c$.

Indeed, suppose all sites disjoint from $S$ carrying such a free name $r$ contain $i$. Exchange $c$ for $r$ at $S$ and $r$ for $c$ at all these sites. The latter sites contain no $c$ initially. The new $r$-class is intersecting. The new $c$-sites meet each other and all old owned $c$-sites at $i$. If another displacement of $c$ missed any new $c$-site, it and $S$ would both be counted at that site, contradicting isolation. This is an exact coloring with one fewer displacement. In particular, if no free name occurs at $S$ then the sites outside $S+i$ exhibit the entire free palette.

## Assigning a center to every name

Return to $u=1$. Give **every** name a center, with unrestricted multiplicities $b_i$. These centers need not have any relation to the preceding designation. Let $\delta_i=b_i-e_i$ and take $J$ to consist of the $h$ largest entries. Since $\sum_i\delta_i=h+1$, their sum is at least $h$. Either all $h$ entries are positive integers, or the omitted entries are nonpositive.

Write $F_c$ for the family of $c$, and put $B=\binom{2k}{k}/2$. Then
$$
   \sum_{c:\,\operatorname{center}(c)\in J}
          |\{S\in F_c:S\cap J=\varnothing\}|
                \ \ge\ (1+\delta(J)-h)B .                         \tag{8}
$$
Indeed each complementary pair of sites outside $J$ needs $2+e(\bar J)$ different names. Those centered outside $J$ number $e(\bar J)+h+1-\delta(J)$ in total. Sum over the $B$ pairs.

In particular with $e_i\le s$, **some one name** centered in $J$ has at least $B/[h(s+1)]$ uses avoiding $J$, since there are at most $hs+\delta(J)$ names centered there. Choosing a maximum-degree center for each name gives the same lower bound for the diversity of one intersecting family, the minimum number of members left after removing those through one point. This argument allows the chosen name to be free in the earlier designation.

There are also many concentrated omissions. With all names centered write $H'$ for their total number of uses away from their centers, at least $B$ by (8). Define $a_c(T)$ using these centers. The counts sum to $QH'$, with at most $H'+D$ positive. At least $QH'/2$ incidences occur where
$$
                      a_c(T)\ge\frac{QB}{2(B+D)}.
$$
Each pair $(c,T)$ accounts for at most $\binom{k+h}{k}$ of them. Thus there are at least $kB/[2(k+h)]$ distinct such pairs. At fixed $h$, each count there is $\Omega_h(k^h)$. This last bound includes all names. The point of (1)–(7) is to force overlap **even after any $h+1$ names are left free**.

## Remaining question

Can a component in (6) be used to move a whole collection of displacements at once? Returning just one name to its owner can leave a site with no substitute. The replacement must work simultaneously on all sites that were using that name and against all its retained occurrences. The isolated exchange gives a local alternative. For larger components one needs simultaneous replacements or a contradiction using the same witnesses on different sides of an exchange.
