# Paying for two more centers with five unpaid marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a minimum-mass first failure at sixteen with five unit marks, **ten
small classes and two surplus assignments are impossible**. Small means
size at most 936. The selection used here is independent of the positions
of the triples describing the small classes.

By the [five-unit bills](Distinct-Leaf-Centers.md#five-units-with-two-ordinary-excesses)
and their [replay](distinct_leaf_centers.py), this case has two ordinary
excess centers. Delete them and their large classes. The fourteen-point
bill has at most 24 extra room. A small class has size at most 558 there,
and a failure to reach 517 costs 42. Hence all ten small classes admit a
[choice at size 517](wide-fourteen.md#theorem). Each is either P, a
triangle whose three vertices are available as centers, or T, a fixed
center with all but at most two exceptions through a triple. All five
marks remain unpaid.

## Deletion using marked supports

Let $D$ be the set of unpaid marks. A point outside $D$ is paid. Record
just the fixed center of a T if it lies in $D$, and record a formal paid
label otherwise. For P record the set of vertices in $D$. The paid
vertices may overlap arbitrarily across the candidates. We need two
additional excesses. Choose a deletion of at most two more points. For
each unpaid point of the deletion choose one more small class to pay for
it. Include all old excess centers and pad with ordinary points. The
[usual payment calculation](Trace-Completion.md#the-order-of-selection)
then leaves a saving on twelve points with at most four positive repair
lists. A surviving P pair and any surviving T triple can be hit together.
If all live prescriptions are pairs and they are disjoint or equal, hit
them together. For up to three positive special lists use the
[uniform matching completion](Trace-Completion.md#a-uniform-completion-lemma).
With four live special lists, simultaneous hits leave at most eight
outliers. Fixed triples alone also work at four positive lists by the
[four-list result](Lower-Four-Lists.md#theorem).

The exact check uses the following sufficient selections.

* Four choices whose unpaid support lies in two marks suffice by the
  [verified four-choice selection](Distinct-Leaf-Centers.md#matching-two-further-excesses).
  Unpaid points outside their recorded supports need not enter the
  deletion.
* Two fixed paid choices work, and a fixed paid choice works with any
  triangle offering a paid vertex. Two triangles offering paid vertices
  work when their unpaid supports are disjoint, or are the same pair.
  If both supports are singletons and distinct, choose distinct paid
  leaves to leave disjoint pairs. Such a choice is possible because each
  triangle offers two paid vertices. If either triangle is entirely paid,
  orient it to avoid the other triangle's opposite pair by using an
  intersection point as center if necessary. If both are entirely paid,
  choose two simultaneously hittable edges and orient opposite them. For
  supports of size two, the opposite pairs are exactly the supports.
* One T fixed at $d\in D$ and two triangles containing $d$, one of which
  offers a paid point, suffice. Center that triangle at its paid point
  and the other at $d$. The paid triangle's opposite pair contains the
  deleted point $d$, so only one pair and one triple can remain. The T
  and the second triangle pay one debt and one excess, and the paid
  triangle supplies the second excess.
* More generally choose $Z\subset D$ with $|Z|\le q$, where $q$ is the
  number of excesses still needed. Take $q+|Z|$ triangles meeting $Z$
  and center them there. A triangle meeting $Z$ twice has no live pair.
  If the $l$ other pairs have pairwise disjoint debt supports except for
  equal two-element supports, every single-point collision is at a paid
  point. Delete that point to destroy at least two pairs and repeat.
  This takes at most $\lfloor l/2\rfloor$ paid points. Thus the selection
  works whenever $\lfloor l/2\rfloor\le q-|Z|$.

There is a further counting rule even with fixed choices. For $Z\subset D$
let $A$ count T choices at $Z$ and P triangles meeting $Z$ twice. Let $B$
count all other fixed paid choices and all other triangles that meet $Z$
and have a paid vertex. If
$$
 A+\min(q-|Z|,B)\ge q+|Z|,
$$
use $A$ choices at $Z$ and at most $q-|Z|$ paid choices from $B$, trimming
to the exact count. Every P triangle assigned at a paid point from $B$
loses its opposite pair to $Z$. The only live traces are fixed triples.

## Exact replay

Run `python3 -B five_unit_selection.py`. This replay uses no optimizer.
Enumerate increasing multisets of the 32 marked-support types, putting
the multiplicities at the five fixed unpaid labels in nonincreasing
order. Permuting the debt labels justifies this restriction. Each of the
preceding small recipes certifies every extension of the selected pattern,
so stop at any prefix containing such a selection. For the counting
rule the equivalent two monotone thresholds are $A\ge2|Z|$ and
$A+B\ge q+|Z|$. The checker packs the counts for each $Z$ into separate
bytes. The initial offsets put the high bit at its threshold. All byte
values are below 256, so integer addition does not carry between tests.

For $q=2$, five debts and ten choices, the numbers of prefixes at
lengths zero through ten are
$$
1,28,309,1739,4941,7401,6449,2962,588,34,0.
$$
This proves the claimed selection and closes the ten-small-class,
two-excess branch.
