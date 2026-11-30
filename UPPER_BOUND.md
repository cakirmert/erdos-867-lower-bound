# An upper bound for consecutive-sum-free sets

**Theorem.** Suppose $A\subseteq\{1,\ldots,N\}$ and the sum of any block of two, three, four or six consecutive entries in its increasing list lies outside $A$. Then

$$
|A|\le\left(\frac23-\frac{13}{3072}\right)N+O(\log N)
=\frac{2035}{3072}N+O(\log N).
$$

This applies to Erdős problem 867, which forbids all block lengths of at least two. Coppersmith and Phillips proved the upper bound with saving $1/512=6/3072$ using block lengths two, three and four. With those three lengths alone, the first part of the argument below gives saving $1/384$. [Coppersmith and Phillips, *On a Question of Erdös on Subsequence Sums* (1996)](https://doi.org/10.1137/S0895480193244139)

The argument follows the dyadic counting idea of Coppersmith and Phillips. Two finite implications locate missing integers at complementary scales. A restriction on the positions of forced holes then strengthens the count. The local implications each reduce to two Boolean cases. A Python program checks the reduction for symbolic positions and exhausts all Boolean choices in the proof. Lean independently checks formal contradiction terms for those four finite cases. The counting argument is proved below. [Symbolic checker](check_upper.py) · [Lean proof terms](UpperLocal.lean)

## Missing integers and two local alternatives

A **forced hole** is the sum of two consecutive entries of $A$. An **unforced hole** is an integer in $[1,N]$ which belongs to neither $A$ nor the set of forced holes. A **center** is a member $s\in A$ whose two integer neighbors $s-1$ and $s+1$ are forced holes.

Take $(a,b)=(3,4)$ or $(4,6)$. For every sufficiently large integer $y$ with $aby+7\le N$, there is a center at $y$ or $y+1$, or an unforced hole in the union of the four intervals

$$
[y-2,y+3],\quad [ay-4,ay+4],\quad [by-3,by+4],\quad [aby-5,aby+7].
$$

For $(3,4)$ the assertion uses block lengths two, three and four. The $(4,6)$ case also uses length six.

To prove these alternatives, suppose all holes in the four windows are forced and both centers are absent. If two forced holes $z,z'$ are distinct, the gap between the summands of the pair giving $z$ is at most $|z-z'|-1$. Indeed the sums of consecutive pairs are strictly increasing. The distance between successive sums $a_i+a_{i+1}$ and $a_{i+1}+a_{i+2}$ is $a_{i+2}-a_i$, which exceeds each of the two gaps between their summands. Taking pair sums farther apart preserves the inequality.

For each ordered pair of distinct positions $z,z'$ in one window, the checker requires a selected position among the two or a possible consecutive pair summing to $z$ with this gap bound. Such a pair has both endpoints selected and all intermediate positions absent. At each of the two proposed centers the pattern “missing, selected, missing” is forbidden, because both missing neighbors would be forced. Finally, whenever the local variables describe a block with one of the allowed lengths and no other chosen entry between its summands, its sum must be absent if the sum has a local variable.

Write $y=2t+\epsilon$ with $\epsilon=0$ or $1$. The checker represents each position by the pair $(c,d)$ for $ct+d$. Pairing divides an even slope by two. Taking a sum adds slopes and offsets. For all sufficiently large $t$, different slopes give disjoint local intervals. The same formula therefore applies simultaneously to every sufficiently large $y$ of its parity. For each of the four cases, the checker confirms that every premise of the corresponding Lean theorem occurs in the symbolic formula and that those premises have no satisfying assignment. The direct search uses unit propagation and branches on both values of a variable whenever necessary. This proves both alternatives.

Run `python3 check_upper.py` to reproduce all four checks with the Python standard library. With Lean 4.33.1 on the path, `lean UpperLocal.lean` checks the four contradiction proofs using only the Lean core library.

## Counting the alternatives over one layer

Let $L=N/64$ and let layer $i$ be $(N/2^{i+1},N/2^i]$. Layer 4 is $J=(2L,4L]$. Apply one local alternative per $y$ as follows, omitting a fixed margin of 100 at each endpoint. Any additional finite lower threshold from the local alternatives is absorbed by taking $N$ sufficiently large.

| Range of $y$ before margins | $(a,b)$ |
| --- | --- |
| $(2L,8L/3)$ | $(4,6)$ |
| $(8L/3,4L)$ | $(3,4)$ |

The ranges contain $2L+O(1)$ integers in total. Assign each $y$ either to an indicated center in layer 4 or to one indicated unforced hole. The latter must lie in layer 0, 2 or 4.

* A center $s$ receives at most two assignments, from $y=s$ and $y=s-1$.
* In layer 4 the window $[y-2,y+3]$ gives at most six assignments to a hole.
* In layer 2 the locations $3y$ from the second range and $6y$ from the first range lie on opposite sides of $12L$. At most three values of $y$ can reach a given hole through these windows. The $4y$ locations from the two ranges lie on opposite sides of $32L/3$. They also give at most three assignments to a hole. Together these account for at most six.
* In layer 0 the locations $12y$ and $24y$ lie on opposite sides of $48L$. A window of thirteen integers around one of these locations can give at most two assignments.

The fixed margins ensure the stated separations even after allowing the integer offsets. If $u$ counts the unforced holes in layers 0, 2 and 4 and $m$ counts the centers in layer 4, we have

$$
2L-O(1)\le 6u+2m. \tag{1}
$$

There are fewer possible centers than there are even integers in $J$. A center $s$ has forced neighbors whose pair sums differ by two, the smallest possible difference. Their underlying pairs must use three consecutive integers. Thus $s$ is even and $s/2-1,s/2,s/2+1$ all lie in $A$. Their sum is $3s/2$, so $3s/2$ lies outside $A$.

For each integer $h$ with $L/2<h\le2L/3$, both $4h$ and $6h$ lie in $J$ and at least one of them is not a center. The former lie in $(2L,8L/3]$, the latter in $(3L,4L]$, so the pairs from distinct $h$ share no positions. Omit a fixed margin at each endpoint and choose one noncenter $y$ in each pair. The integer $y$ is even, so $y+1$ is odd and cannot be a center. Its local alternative therefore gives an unforced hole. There are $L/6+O(1)$ such assignments.

For just these assignments, each unforced hole can receive at most two. In layer 4 a window of width six sees at most two of the anchors $4h$ or one of the anchors $6h$. Their ranges are disjoint. In layer 2 the earlier partition still gives two groups. Within each group the relevant central locations now progress in steps of $16$, $18$ or $24$, greater than the window widths. A hole receives at most one assignment per group. In layer 0 the two ranges are disjoint and the spacing within each exceeds the window width. Consequently

$$
u\ge L/12-O(1). \tag{2}
$$

## Passing to smaller layers

We give the dyadic propagation count explicitly. Take an interval $I=(a,b]$ and write $jI=(ja,jb]$. Let $n$ count the integers in $I$, and let $s,f,w$ count the selected integers, forced holes and unforced holes in $I$. Let $m_I$ count the centers in $I$, and let $h$ count the triples of three consecutive natural numbers in $I$ that are all chosen.

A center in $4I$ is $2t$ with $t\in2I$ and $t-1,t,t+1$ all chosen. Each pair sum $z$ from consecutive chosen integers in $I$ excludes $z-1,z,z+1$ as possible values of $t$. Consecutive pair sums are spaced by at least two. Their three-point neighborhoods overlap in one point exactly when the two pairs use a triple counted by $h$. Nonconsecutive pair sums have disjoint neighborhoods. Allowing one lost site at each endpoint, at least $3s-h-5$ sites in $2I$ are excluded. This also holds if $s<2$. Since $2I$ contains at most $2n+1$ integers,

$$
m_{4I}\le 2n-3s+h+6. \tag{3}
$$

We also have $s+4f+h-m_I\le 2n+2$. Partition $I$ into the prefix before its first forced hole, the pieces from each forced hole to just before the next, and the final piece starting at the last forced hole. In a piece of length $d\ge3$ between holes, at most $d-1$ positions are chosen and at most $d-3$ triples are counted, giving at most $4+(d-1)+(d-3)=2d$. If $d=2$, a chosen intervening point contributes both one selected point and one center, canceling in the expression. The prefix contributes at most twice its length and the final piece at most twice its length plus two. If there are no forced holes, $s+h\le 2n$ suffices.

Substitute $n=s+f+w$ into these inequalities to obtain $m_{4I}\le m_I+4w+8$. Iterating down the even layers below layer 4 gives $m\le 4w_{\mathrm{deep}}+O(\log N)$, where $w_{\mathrm{deep}}$ counts their unforced holes. Thus the number $U$ of unforced holes in all even layers satisfies

$$
U\ge u+\frac m4-O(\log N)
\ge \frac L4+\frac u4-O(\log N)
\ge \frac{13L}{48}-O(\log N)
=\frac{13N}{3072}-O(\log N).
$$

The second inequality uses (1) and the third uses (2). For the claim using only block lengths two, three and four, keep just the $4L/3+O(1)$ integers in the second range. Its assignments give $4L/3-O(1)\le 6u+2m\le8u+2m$, so $U\ge L/6-O(\log N)=N/384-O(\log N)$.

Finally take any even layer $J'$. The consecutive pairs among selected points in $J'/2$ give distinct forced holes in $J'$. Consequently the number of selected points in $J'\cup(J'/2)$ is at most the number of integers in $J'$, plus one, minus its unforced holes. Summing over the even layers gives $2N/3+O(\log N)$ before subtracting those holes. This proves the theorem.

## Explicit error for finite ranges

For every positive integer $N$, put $q=1+\lfloor\log_4 N\rfloor$. The proof gives the numerical bound

$$
|A|\le \frac{2035}{3072}N+76+4q.
$$

Trimming 100 from each end of one open interval loses at most 201 relative to its length as a count of integers. This remains a lower bound when the trimmed interval is empty. The two ranges for $y$ therefore contain at least $2L-402$ anchors. A nonempty range forces $y>500$, more than enough to separate the symbolic local positions, whose offsets have absolute value at most 31. The restricted range for $h$ contains at least $L/6-201$ integers, and both its anchors lie inside the respective trimmed ranges. Thus $2L-402\le6u+2m$ and $u\ge L/12-201/2$.

After at most $q$ steps of the propagation inequality, the remaining layer is empty because $N/4^q<1$. This gives $m\le4w_{\mathrm{deep}}+8q$ and therefore

$$
U\ge\frac{L}{4}+\frac{u}{4}-\frac{201}{4}-2q
\ge\frac{13L}{48}-\frac{603}{8}-2q.
$$

The final two-layer count uses at most $q$ pairs of layers. Each incurs at most one unit for the omitted pair sum and one for integer rounding. Combining $|A|\le 2N/3+2q-U$ with $603/8<76$ gives the stated bound. As an example, at $N=1{,}000{,}000$ the resulting integer upper bound is 662,550. The lower-bound constructor in this repository produces a valid set of 547,018 at that same endpoint.

The comparison is with the published 1996 result. The upper argument and the checkers were developed with OpenAI Codex and Codex subagents. The four finite cases are kernel-checked in Lean. The general upper-bound theorem uses the mathematical counting proof above and is available for independent review.
