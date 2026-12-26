# One plane graph for all small denominators

For every $h\ge0$ there is one graph on $9+56h$ vertices with marks $a,b$ and $10h+1$ optional edges forming a matching disjoint from the marks. In every setting, for some $q$ the exact price for two prescribed lists of size $s$ at distance $d$ is $3s+\lceil d/q\rceil$. The values of $q$ are exactly
$$
                   1,2,\ldots,21\cdot 2^h-19.
$$
The edge $ab$ may itself be switched independently. All graphs are 2-connected, with maximum degree at most five, treewidth at most three, and pathwidth at most four. A single plane straight-line drawing works throughout. Thus one matching realizes the entire family of rounded prices above three and their full marked tests. Both the number of switches and the order are optimal up to a constant factor by counting settings alone.

At maximum degree four there is a [programmable interval starting at six](tight-amplifier-switch.md#a-programmable-interval) with the same width bounds. The [three-contact obstruction](tight-amplifier-switch.md#the-first-two-settings-exclude-every-larger-denominator) shows that the start at one here needs the extra degree.

## Three local instructions

Use the [denominator construction](amplifier.md) on $3s+\delta$ symbols. The assertion at a pair $X,Y$ with allowance $q$ is exact in both directions for arbitrary prescribed lists. Each instruction starts with $X,Y$ and returns $W,C$ in that order.

* **Reset.** Use the ordinary unit triangle $YCD$ with edges $XW,DW$. Make $YW$ optional. Without it the new allowance is $q+1$. With it the allowance is one because $W,C$ have adjacent common neighbors $Y,D$. Conversely choose those two neighbors outside the union of the prescribed lists $W,C$ and take $X=Y$.
* **Double or reset.** Use the short doubling step with its final unit. In that unit make $ZW$ optional, where $Z$ is the second input of the unit as in the earlier note. The two answers are $2q+4$ and one.
* **One or two.** In the unit triangle $YCD$ make $YD$ optional. Add a diamond between $D$ and a new tip $E$ and join $YE$. The other edges are $YC,CD,DW,XW$. When $YD$ is present take $E=D$ to obtain the usual allowance $q+1$. When it is absent the diamond and $YE$ test exactly $|Y\cap D|\le\delta$. Indeed one can replace $Y\cap D$ in $D$ by that many symbols outside $Y\cup D$.

In the last case $Y,D$ each avoid $C$. At most $2\delta$ symbols miss their union together with $C$. Since $W$ avoids $D$ and meets $Y$ in at most $q\delta$, it follows that $d(C,W)\le(q+2)\delta$. Conversely let $t=d(C,W)$ be at most that bound. Choose $D$ outside $C\cup W$. Of the $s+\delta$ symbols outside $C\cup D$ exactly $t$ are in $W$. In building $Y$ we may also use up to $\delta$ symbols of $D$. Thus we can attain $|Y\cap W|=(t-2\delta)_+$, where $x_+=\max(0,x)$. Take $X$ avoiding $W$ and keeping all of $Y\setminus W$. The new allowance is exactly $q+2$.

## Why the intervals meet

Start with a diamond followed by one ordinary unit, giving allowance two on seven vertices. Write $B,R,T$ for the double or reset, reset, and one or two operations respectively. Use the word
$$
                      BTT\; RTT\; RT\; RT.
$$
It costs $11+3\cdot3+6\cdot6=56$ vertices. With no reset its output interval is $[2q+13,2q+19]$ for input $q$. The independent choices in the six $T$ steps attain all seven integers. If the last reset occurs in the fourth, third, second, or first group the four intervals are
$$
                 [2,3],\quad [4,6],\quad [7,11],\quad [10,16].
$$
In particular the last two overlap and the no-reset interval starts at seventeen for $q=2$. These identities give the transition from $[2,M]$ to $[2,2M+19]$. After $h$ copies complete the pair with two new common neighbors $J,K$, making $JK$ optional. When absent it costs nothing since any two lists leave $s$ symbols for a common neighbor. When present it cuts the allowance to one. This proves the stated interval, including $h=0$.

## Geometry

Each input $Y$ is fresh for its switch. A reset can leave $W$ incident to one, but then $W$ plays the role of $X$ in a $T$ step and never carries another switch. The outputs of $T$ are free. The old and new matching edges therefore use distinct vertices. The first input of $T$ gains only one new edge. The second gains three, and the internal vertex $D$ has at most five. The other steps follow the degree count of the short construction, with $ZW$ or $YW$ included. The final two common neighbors and the closing edge add three at each last mark.

For $T$ the diamond can be placed along $YD$ and the input and output edges can still be drawn. In the absence of $YD$, adding just the temporary input edge leaves the cycle $XYCDWX$, the path $YEUD$ and a vertex $V$ adjacent to $D,E,U$, where $U,V$ are the shared neighbors of the diamond. This proves connectivity after any one deletion. With both temporary edges and the switch present, eliminate $C,W,E,U,V,D$ at width three. For a path decomposition keep the incoming pair, then introduce $W,E,U,V,D,C$ in order, dropping past vertices with no later neighbor and retaining both outputs. At most five vertices are needed per bag. For the other steps the additional edge lies in an earlier bag. For the drawing put $D$ inside the triangle $YCW$ with the output edge $WC$ included. The analogous choice is made at $Z$ after doubling. The final four vertices form a subgraph of a single bag of size four.
