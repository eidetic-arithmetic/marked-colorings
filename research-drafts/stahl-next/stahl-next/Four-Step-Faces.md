# A negative excess within four of the three-unit distance

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Five-step faces](Five-Step-Faces.md) ·
[Gain and loss capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)

## Result

In the same [marked setting](Opposite-Slices.md#two-distances)
we have
$$
                          q+r\le n+4.
$$
Relative to [five-step faces](Five-Step-Faces.md#result) we save
two coordinates. We choose the supporting faces by polynomial
scores and remove the need for second moments by using the gain
list at a single center.

Suppose $m=n-q$ and $r-m\ge5$, so $r\ge6$ and $q\ge2r-1$.
Keep all the [band, path and error facts](Five-Step-Faces.md#result).
They use $m<r$, at least two choices in each of the two point
pools and more than two choices in at least one direction.
Here $q\ge11$ and $b=\max(m,2)$, sufficient throughout
$b\le p\le q-b$.

## Central faces from scores

There is an antipodal map from $S^8$ into the internal
hypersimplex using only faces of Johnson diameter at most four
whose vertices have ranks within $5/2$ of $q/2$. In particular
these faces lie in the band.

Order the $2q$ internal points alternately from $I$ and $J$.
Take a polynomial $f(t)=\sum_{i=1}^9 c_i t^i$ with coefficient
vector on $S^8$. Score the points by evaluation at $2q$
distinct increasing real arguments. Any maximizing $q$-set
is obtained by thresholding these scores, resolving ties
arbitrarily. At most nine scores can be equal because the
polynomial is nonconstant, so the maximizing face varies on
at most nine points and has diameter at most four.

The indicator of every maximizing set changes value at most
nine times along the order. To justify arbitrary ties, subtract
the threshold from $f$ and add a sufficiently small polynomial
of degree at most eight taking the desired signs at the tied
arguments. Use interpolation there and preserve all strict
signs. The new polynomial has at most nine roots. Thus the
chosen points have at most five runs, giving
$|2p-q|\le5$ by the alternating order.

For a continuous map maximize, on the hypersimplex, the linear
score minus $\epsilon$ times squared distance to its center.
For positive $\epsilon$ this has a unique continuously varying
maximizer by strict concavity and compactness, and negating
the coefficient vector complements the maximizer. For all
sufficiently small $\epsilon$, only faces as claimed are
needed. Otherwise take $\epsilon$ tending to zero with points
in the relative interior of a fixed offending face and
coefficients tending to a limit on the sphere. At a relative
interior maximizer the gradient is maximized as a linear
functional throughout that face: the derivative towards every
feasible point is nonpositive and vanishes along the face.
In the limit the linear score itself is maximized there,
contrary to the two bounds just proved.

## Eight coordinates

Keep the five clean coordinates in
[the hypersimplex map](Five-Step-Faces.md#a-map-on-the-hypersimplex),
but omit rank and use only three further coordinates at
vertices with an error. Write $t$ for the integer index of
the erroneous name. At such a vertex take the following:

* the indicator of path zero,
* the index $t$ at centers and zero at leaves,
* if the vertex and its opposite are on different paths,
  use $3t+u$ on path zero (with $u=-1,0,1$ in path order)
  and zero on path one. Otherwise use the center indicator.

As before use zero outside each group, extend arbitrarily off
the band, and interpolate via face averages. Apply Borsuk–Ulam
to the composite with the map just constructed. For the two
minimal opposite faces the cross distances are at least
$q-4>n-r$ and all distances inside one face are below $r$.

The [five signs](Five-Step-Faces.md#no-clean-vertices) exclude
clean vertices as before. In case both paths occur on each
side the [cut argument](Five-Step-Faces.md#switching-paths-on-a-face)
puts exact antipodes on opposite paths. Our first and last
error coordinates now give precisely the conditional mean
contradiction there. Thus both faces use a common single path.
In this case we have equal positive masses of centers and
equal conditional mean indices there. The
[one-path argument](Five-Step-Faces.md#staying-on-one-path)
already proves the contradiction unless the path is one and
a center has a list error.

## A gain list at a center

As in that argument such a center $x$ has a surplus on some
absent point $j$ and offset two. Its exact antipode is a leaf.
Every step in the face from $x$ must add $j$, since on a
move avoiding $j$ the gain bound forces the next vertex to be
a center with an omission, impossible. A vertex face is
excluded by equality of center masses. Thus on the free points
the face omits just one, namely $j$, and is a clique.
It has at least one leaf: otherwise the center masses are
unequal.

A step from $x$ to a leaf gains the new leaf name in $H$.
The gain capacity is $s-1$, so to leave room for that gain
the leaf must have its omission on the arriving list of $j$,
which was already missing just one name from its full gain
of $s$ because of the surplus at $x$. Consequently there is
no other center with a list error on this face. Another would
omit a different point and would force the leaf omission on
that different list.

Also there is no center with a static error on this face.
Indeed the step from $x$ to it must gain all $s-1$ remaining
names of the arriving list. Together with the leaf name this
would require at least $s$ distinct gains for the **same
arrival** $j$, impossible.

Thus on each side the center indices are constant, either
by the last argument or by constancy of static errors from
the one-path argument. Their equal conditional means force a
shared error at equal readings. This contradicts positive
cross excess and proves the result.
