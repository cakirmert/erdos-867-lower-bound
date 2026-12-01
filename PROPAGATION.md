# An affine propagation inequality for Erdős problem 867

The four shallow-window certificates used here are derived in the [preceding upper-bound proof](UPPER_BOUND.md). Keeping a smaller endpoint margin improves the constant in (2) from $67$ to $7/3$. [Endpoint calculation](ENDPOINTS.md)

Let $A\subseteq\{1,\ldots,N\}$ be consecutive-sum-free. A *forced hole* is the sum of two consecutive elements of $A$. An *unforced hole* is an integer in the ambient interval which is neither chosen nor forced. A *center* $s$ is a member of $A$ for which $s-1,s+1$ are forced holes. For a real interval $I=(a,b]\subset(0,N]$, write $m_I$ for its number of centers, $u_I$ for its number of unforced holes and $n_I$ for its number of integer sites.

The new finite-state estimate is
$$
           m_{4I}\le m_I+3u_I+\frac{n_I+41}{7}.
\tag{1}
$$
Combined with the four established shallow-window contradictions for the two families $(3,4),(4,6)$, this improves the earlier upper coefficient $2035/3072$ by $31/64512$. In particular, with $q=1+\lfloor\log_4 N\rfloor$, every positive $N$ satisfies
$$
                 |A|\le \frac{2669}{4032}N+67+4q.
\tag{2}
$$

## Consecutive forced holes determine longer forbidden sums

Order the members as $a_1<\cdots<a_t$. The sequence $a_j+a_{j+1}$ is strictly increasing. In particular, all the forced holes between two fixed sites give a consecutive subsequence of this sequence. If $z_j=a_j+a_{j+1}$ after reindexing, then
$$
 z_j+z_{j+2}=\sum_{\ell=0}^3a_{j+\ell},\qquad
 z_j+z_{j+2}+z_{j+4}+z_{j+6}=\sum_{\ell=0}^7a_{j+\ell}.
\tag{3}
$$
Both numbers are absent from $A$. A center $s$ is even and $s/2-1,s/2,s/2+1$ all lie in $A$. Indeed, forced holes separated by two must be successive pair sums of three consecutive integers. These observations use the two-, four- and eight-term conditions.

## The finite word inequality

Label each integer $n$ by $1$ if chosen, $2$ if forced, and $0$ otherwise. Use this same classification outside $[1,N]$ while reading the endpoints of a word. For center positions $i\in I$ the symbol $0$ has exactly the required meaning of an unforced hole.

Consider the word of length 13 on $[i-6,i+6]$ and its parity $i\bmod 2$. Write $C=(c_j)$ for its increasing list of chosen sites and $Z=(z_j)$ for its increasing list of forced sites. Define
$$
 \begin{split}
 E_2 &= \{c_j+c_{j+1}\}\cup\{z_j+z_{j+2}\},\\
 E_4 &= \{c_j+c_{j+1}+c_{j+2}+c_{j+3}\}
 \cup\{z_j+z_{j+2}+z_{j+4}+z_{j+6}\}.
 \end{split}
$$
Each index ranges over the valid entries of its own list. These integer sets are disjoint from $A$. For $t=2i,2i+1$, keep the candidate $2t$ only if $\{t-1,t,t+1\}\cap E_2=\varnothing$ and $2t\notin E_4$. Let $B$ count the retained candidates. Every actual center among $4i,4i+2$ is retained. Let $M$ indicate a center at $i$, detected by the central three symbols $212$, and let $U$ indicate a zero symbol at $i$.

To determine which words to check, discard any word whose listed forced holes cannot be consecutive pair sums of any increasing integer sequence. Here is an exact test. If the list has at least two entries $z_0<z_1$, the first summand gap $g_0$ must satisfy $1\le g_0<z_1-z_0$ and $g_0\equiv z_0\bmod2$. Successive gaps are determined by $g_{j+1}=z_{j+1}-z_j-g_j$. Keep the word whenever one initial gap makes every resulting gap positive. Lists with at most one entry are retained. The test only uses the offsets and the parity of $i$.

The states are the parity and a word of length 12. Each retained word gives a directed edge from its prefix at parity $i\bmod2$ to its suffix at the opposite parity. Give that edge the integer weight
$$
                              7(B-M-3U)-1.
$$
There are exactly 741,440 edges. Integer relaxation constructs a potential $P$ taking values between 0 and 34 such that every edge $x\to y$ has weight at most $P(y)-P(x)$. Both accompanying programs generate the graph and explicitly recheck this inequality for every retained edge. They start all potentials at zero, replace $P(y)$ by $\max(P(y),P(x)+w)$ at each edge, and reach a fixed point on the eleventh sweep. Either implementation suffices to reproduce the certificate. The Python program tests possible summands by solving the consecutive sums for the summands themselves. The C++ program uses the gap recurrence.

Summing the edge inequalities along the consecutive sites of $I$ telescopes, giving
$$
 \sum_{i\in I} B_i\le m_I+3u_I+(n_I+34)/7.
$$
For an even center $s\in4I$, put $i=\lfloor s/4\rfloor$. Then $s=4i$ or $4i+2$. At most one such $s$ has $i\notin I$: its quarter lies strictly above $a$ but its floor is at most $a$, so the only possibility is $s/4=\lfloor a\rfloor+1/2$. All others are counted by the sum of the $B_i$. This proves (1).

## The global count

Write $J_j=(N/(2\cdot4^j),N/4^j]$ and $L=N/64$. Let $m=m_{J_2}$, $u=\sum_{j=0}^2u_{J_j}$, $D=\sum_{j\ge3}u_{J_j}$, and $U=u+D$. Applying (1) to the layers $J_j$ with $3\le j\le q$ telescopes to
$$
       m\le 3D+2L/21+6q.
$$
Indeed $J_q$ contains no integer, there are at most $q$ intervals, and $\sum_{j\ge3}|J_j|=2L/3$, where the absolute value in this equality denotes real length. Counting their lattice sites costs at most one extra per interval. For $q<3$ the left side vanishes directly.

The two previously checked shallow families give $2L-402\le6u+2m$. Briefly, for $(a,b)=(3,4)$ and integer $N/24+100<y<N/16-100$, or $(a,b)=(4,6)$ and $N/32+100<y<N/24-100$, at least one of $y,y+1$ is a center or an unforced hole occurs in
$$
 y+[-2,3],\quad ay+[-4,4],\quad by+[-3,4],\quad aby+[-5,7].
$$
There are at least $2L-402$ admissible $y$. A center can serve at most two of them. A hole in $J_2$ can serve at most six. For a hole in $J_1$, the two families' $3y$ and $6y$ windows have disjoint ranges and contribute at most three in total. The two $4y$ windows also have disjoint ranges and contribute at most three in total. The top-layer windows have disjoint ranges and contribute at most two. The four local certificates and their arithmetic interpretation are supplied in the earlier upper-bound proof. The previous restricted-anchor matching is unnecessary for (2).

Combining the two inequalities gives $U\ge19L/63-67-2q$. In each pair of layers $J_j,J_j/2$, the consecutive pairs of elements chosen in $J_j/2$ yield distinct forced holes in $J_j$. Consequently the total number chosen in these two layers is at most $n_{J_j}+1-u_{J_j}$. Summing over $0\le j<q$ gives $|A|\le2N/3+2q-U$, proving (2).

## Reproduction and comparison

~~~sh
python3 check_propagation.py
c++ -O3 -std=c++17 propagation.cpp -o propagation
./propagation 13 7
~~~

Both programs use integer arithmetic throughout. The finite propagation proof is independently checked in Python and C++. The existing four shallow Boolean obstructions have separate Lean proof terms. The derivation from these results to (2) is in prose.

Coppersmith and Phillips published the upper coefficient $2/3-1/512$ in 1996. The current Formal Conjectures entry attributes its recorded bounds to that paper. A November 2026 preprint of Hegyvári, Pál Pach and Tang treats distinct consecutive sums and related reconstruction questions. Its stated results concern a different extremal function. A search on December 1, 2026 found no independent source reporting the coefficient in (2). [Coppersmith and Phillips](https://doi.org/10.1137/S0895480193244139), [Formal Conjectures #867](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB867%C2%BB/), [Hegyvári, Pál Pach and Tang](https://arxiv.org/abs/2611.30462)
