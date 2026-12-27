# Five positive weights at order 25

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

A minimum-mass first failure at order 25 requires at least six
marked points. Use the [five-mark weight bound](heavier-five.md#theorem)
and [the five-unit theorem](Rainbow-Joint.md#theorem). It remains
to exclude four units and one double.

Use the [rainbow pair and ordering](Rainbow-Joint.md#proof) with
twelve outside points. The ordering and the two injections into
the sides work with [arbitrary weights](rainbow-exceptions.md#independent-points-and-the-equality-case).
There are ten common names. With three selected points there
are no extra contacts. With four there are at most four extra
contacts. If some three account for at most two extras, the
[36 checks for one double](Rainbow-Joint.md#all-five-mark-first-failures-at-26)
apply to those three points.

Otherwise there are four selected points with one extra contact
each. Use the [same cover by triples](Rainbow-Joint.md#finite-lemma)
as at five units. Except when all four extra contacts hit a single
mark, every configuration contains one of the 21 triples tested
there, up to permuting matched points with their slots, exchanging
sides and permuting marks. In each representative test every
distinct mark touched by an extra contact as the double and also
one untouched mark. These 34 cases all contradict the demands.
The [checker](upper25_double.py) verifies the cover and uses the
ten-name clauses and unit-propagation proof check of
[rainbow_double26.py](rainbow_double26.py).

If all extras hit the same mark $i$, reserve one whole side with
$i$. Its $1+e_i$ names are among the ten. The other side, the four
selected points and the remaining four marks make twelve points.
Use the four matched pairs and pair the marks arbitrarily. Every
five-set using at most one of each pair avoids all the forbidden
pairs, uses at most two marks and misses the reserved site.
Thus $9-e_i$ names would suffice, one below the
[matching price](matching-cube.md#theorem) of $4+(6-e_i)$.

For replay with python-sat 1.9.dev27, run

~~~bash
leancap-run python3 -B rainbow_double26.py
leancap-run python3 -B upper25_double.py
~~~
