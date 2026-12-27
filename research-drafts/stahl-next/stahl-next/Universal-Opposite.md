# A one-way test at opposite sites

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Result

Partially color the five-sets on twelve points with three
colors, different on disjoint sets. Assume at most 89
misses and the [exterior hypothesis](Effective-Links.md#a-list-theorem-without-a-swap-condition)
at each active miss. Join active misses by effective
exchanges. Call a component regular if every effective
exchange in it preserves the exterior classes.

The [opposite-site exclusions](Opposite-Swaps.md#the-finite-test)
hold for any regular component, **without any restriction
on other components**. In particular, outside the eight
regular shapes A through H of
[positive packing](Positive-Packing.md#which-components-need-a-separate-charge),
all regular components admit nonpositive upper charges.

## The one-way implication

At an arbitrary active $D$ take exterior representatives
$T$, one of each color, and $B$ the four-set outside
$D\cup T$. For $y\in D$ and $t\in T$ of color $i$ use
only the implications
$$
     B+y\text{ has color }i
            \quad\Longrightarrow\quad s(D,y,t)
            \quad\Longrightarrow\quad D-y+t\text{ is missed}.
$$
Indeed we may interpret $s(D,y,t)$ as saying the exchange
is effective. The color on $B+y$ replaces that on $B+t$
in the representative triple at $B$, giving the new
active miss with the same opposite four-set. No other
choice of representatives at $D$ needs to witness this
exchange.

## Proof and replay

Use the [product reductions](Effective-Swaps.md#the-reductions-to-the-four-source-components)
at a regular component. The equivalence on the members
of this product holds by regularity. The extra restrictions
on exchanges to its singleton or pair use regularity only
on effective exchanges **from** the product. In the
exceptional pair argument at the five four-classes, a
color on $B'+y$ at a neighboring active site forces a
miss by the one-way implication alone. The
[triple cases](Triple-Exterior-Cases.md#proof) need only
the exterior test at opposite misses.

Thus in the [opposite-site test](Opposite-Swaps.md#the-finite-test)
retain the prescribed colors and misses, the exterior
test, the restrictions on singleton and pair exchanges,
and the symmetry comparisons. At each active forced
opposite miss $D$ replace the equivalences by the one-way
implications. The variable $s(D,y,t)$ is shared by all
compatible choices of $T$. In
[opposite_swaps.py](opposite_swaps.py) the option
`--effective-only` omits precisely the clauses requiring
that a true exchange variable force the color back on
every compatible test.

With CaDiCaL and the independent
[ordered RUP checker](square_rup.cpp) the same seven
cases give contradictions.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B opposite_swaps.py --effective-only --checker /tmp/square_rup
leancap-run python3 -B opposite_swaps.py --effective-only --start 11 --stop 11 --checker /tmp/square_rup
~~~

| Case | Variables | Clauses | Verified inferences |
|---:|---:|---:|---:|
| 1 | 11469 | 233762 | 94700 |
| 2 | 11038 | 229045 | 7059 |
| 3 | 11602 | 204246 | 6108 |
| 4 | 11273 | 247611 | 93064 |
| 5 | 10526 | 247846 | 4303 |
| 6 | 10972 | 233274 | 8109 |
| 11 | 11006 | 153428 | 140092 |

This replaces the relative-position checks of
[mixed links](Mixed-Links.md#regular-components-and-the-opposite-site-test)
at opposite sites. It leaves the separate packing and
payment questions at mixed components.
