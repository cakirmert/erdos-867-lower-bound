# The limiting density for finite consecutive-sum-free sets

Let $a(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ in which no block of two or more consecutive entries in increasing order sums to a member of the set. For example, the block $3,7$ in a list is consecutive if the list has no entry strictly between 3 and 7.

**Theorem.** There is a computable real number $\lambda$ such that

$$
a(N)=\lambda N+o(N).
$$

Moreover, $\lambda$ is the supremum of the densities of the rational interval-and-residue tables described in Section 6. These are the same kind of certificates used in this repository's constructions.

In particular, the best possible percentage of selected integers tends to a single value as the endpoint grows. For every rational error tolerance the proof gives a finite procedure producing rational upper and lower bounds for that value. The size of the procedure makes it unsuitable for estimating the percentage in practice.

Freud disproved the original conjecture that $a(N)\le N/2+O(1)$. Coppersmith and Phillips gave explicit lower and upper estimates with different leading coefficients. Here the question is whether $a(N)/N$ itself converges. The bounded partitions used below are related to the study of finite graphs admitting decompositions into small pieces after few cuts. We give their construction and the convergence argument directly. [Erdős's original finite and infinite questions, p. 185](https://www.renyi.hu/~p_erdos/1989-33.pdf) · [Formal Conjectures, problem 867 and references](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB867%C2%BB/) · [Coppersmith and Phillips (1996)](https://doi.org/10.1137/S0895480193244139) · [Schramm, *Hyperfinite graph limits*](https://arxiv.org/abs/0711.3808)

## 1. Repairing a set with a few violations

Fix a rational $0<\alpha<1/2$ and let $V_N=(\alpha N,N]\cap\mathbb Z$. Removing the entries at most $\alpha N$ from an admissible set leaves an admissible suffix and costs at most $\alpha N$ entries. Put

$$
K=\lceil1/\alpha\rceil,\qquad
B=\sum_{k=2}^K(k-1),\qquad C=\sum_{j=0}^K B^j .
$$

For $S\subseteq V_N$, let $b(S)$ count the blocks of at least two consecutive entries of $S$ whose sum belongs to $S$. Every such block has length at most $K$.

**Repair lemma.** There is an admissible $S'\subseteq S$ with $|S'|\ge |S|-C\,b(S)$.

In each round delete simultaneously all current members that are sums of violating blocks. There are at most $b(S)$ first-round deletions. If $z$ is deleted in any later round, choose a witnessing block in the list at the start of that round. A point $d$ deleted in the immediately preceding round lies strictly between its first and last entries. Otherwise the same block would already have caused $z$ to be deleted in the preceding round.

Assign $z$ to one such $d$. In the list just after $d$ was removed there are at most $k-1$ length-$k$ blocks straddling its former position, one for each possible number of entries to its left. A block has only one sum, so $d$ has at most $B$ children. A child exceeds $d+\alpha N$, because one summand exceeds $d$ and at least one other exceeds $\alpha N$. All these points are in $(\alpha N,N]$, so after $K$ rounds the remaining set is admissible. Counting the finite forest proves the lemma.

## 2. A finite list of local conditions

The span of a block is its last entry minus its first. For fixed $k$, the sum of the spans over all length-$k$ blocks of any $S\subseteq V_N$ is at most $(k-1)N$. Each gap between successive members of $S$ contributes to at most $k-1$ spans. Thus at most $BN/D$ blocks of lengths $2,\ldots,K$ have span greater than a positive integer $D$.

Write $b_D(S)$ for the number of violating blocks of span at most $D$, and put

$$
M_N=\max_{S\subseteq V_N}\bigl(|S|-C\,b_D(S)\bigr).
$$

Truncating an extremal admissible set gives the upper inequality below. Applying the repair lemma to a maximizing $S$ and counting its long blocks gives the lower inequality:

$$
M_N-CBN/D\ \le\ a(N)\ \le\ M_N+\alpha N. \tag{1}
$$

For fixed $K,D$ the penalty has an exact finite description. Take each tuple $0=e_1<\cdots<e_k=d\le D$ with $2\le k\le K$. At each $x\in V_N$ include this template when $x,\ldots,x+d$ and $kx+\sum_i e_i$ all lie in $V_N$. It incurs a unit violation if the selected offsets among $0,\ldots,d$ are exactly $e_1,\ldots,e_k$ and the sum is selected. Every block counted by $b_D$ occurs once, at its first entry. The positions in a template have the form $h(x)$ for a fixed finite collection of maps $h(t)=jt+c$, with $1\le j\le K$ and $c\ge0$ integral. Let $J$ be the sum, over all templates at one root, of the number of positions other than the root, counting repetitions if necessary. This bounds the number of root-to-position comparisons per root.

## 3. Splitting the optimization into bounded pieces

Fix a rational $\eta>0$. We first choose a nonempty finite set $F$ of affine maps of $\mathbb Q$ such that, for every map $h$ just listed,

$$
|F\mathbin{\triangle}Fh|\le\eta |F|,
\qquad Fh=\{f\circ h:f\in F\}. \tag{2}
$$

Use the maps $t\mapsto at+b$, where $a=\prod_{p\le K}p^{u_p}$ for primes $p$, $0\le u_p<H$, and $b$ ranges from $0$ to $W-1$. Right composition by $h(t)=jt+c$ changes $(a,b)$ to $(aj,b+ac)$. At most a fraction $\sum_{p\mid j}v_p(j)/H$ of slopes overflow their exponent ranges. For the other slopes at most a fraction $a_{\max}c/W$ of intercepts overflow. Choose $H$ and then $W$ so that the sum of the two bounds is at most $\eta/2$ for every $h$. Composition is injective, so the two one-sided differences have the same size, proving (2).

Form the finite family $G=F\cup\bigcup_h Fh$, discarding duplicate maps. Take a prime $P$ so large that distinct maps of $G$ have distinct coefficient pairs modulo $P$, and $\binom{|G|}{2}/P<\eta$. Each pair of distinct maps has equal values modulo $P$ on at most one residue class of $x$. Consequently, except on fewer than $\eta P$ residue classes, evaluation of $G$ at $x$ modulo $P$ is injective.

Give the $P$ residue classes a uniform random ordering. The anchor of $x\in V_N$ is the actual integer in $Fx=\{f(x):f\in F\}$ whose residue ranks first. Break ties by choosing the smallest integer. Points with the same anchor form a cell. A cell at anchor $w$ contains at most $|F|$ integers, since its members have the form $f^{-1}(w)$.

On a nonexceptional residue class, the first-ranked point of $Fx\cup Fh(x)$ is uniform on the union. If it lies in the intersection then $x$ and $h(x)$ choose the same anchor, whenever both are in $V_N$. By (2) the probability of different anchors is at most $\eta$. There are at most $\eta N+O_G(1)$ exceptional roots in $V_N$ in total.

Discard every template with positions in more than one cell, and call the maximum of the resulting score $T_N$. For any fixed selection the score increases by at most $C$ times the number of discarded templates, an upper bound which also holds for the change in the maximum. A union bound over the positions of each template gives

$$
0\le \mathbb E[T_N]/N-M_N/N\le 2 C J\eta+O(1/N). \tag{3}
$$

## 4. Computing the limit of the separated maximum

For fixed $F,P,\alpha,K,D$, the normalized expectation $\mathbb E[T_N]/N$ converges to an effectively computable rational $r$. We also describe a maximizing selection in the separated problem.

The separated maximum is the sum of the optima in the individual cells. Give each member of a cell the cell optimum divided by its size. This share belongs to $[0,1]$ since selecting nothing has score zero and a cell's score is at most its size. The sum of the shares is $T_N$.

Fix a permutation of the residues and $x\in V_N$. Every possible member of its cell has the form $g(x)$ for $g\in F^{-1}F=\{f^{-1}\circ f':f,f'\in F\}$. Discard the candidates outside $V_N$ or outside $\mathbb Z$, then compute all remaining candidates' anchors from the priorities on $(FF^{-1}F)x$. Retain precisely those candidates whose anchor equals that of $x$. To list the internal templates, try each retained point as a root, retaining a template precisely when all its positions are in this same cell. Find a maximizing binary selection by enumerating the choices in increasing order of the cell members, using the lexicographically first optimal bit string. This rule is identical for every member of that cell and determines both the share and the bit at $x$.

This computation involves only a fixed finite list of rational affine functions of $x$: candidate coordinates, potential anchor coordinates, and template coordinates at candidate roots. Deduplicate identical functions symbolically. The relative numerical order of the remaining functions is fixed for all sufficiently large $x$, since two affine functions can cross at most once.

For a map $g(x)=ux+v$ on this list, $u>0$ and $u,v$ are rational. Choose a common denominator $q$ of all coefficients and take $Q=Pq$. Whether $g(x)$ is integral, and its residue modulo $P$ whenever it is integral, depend only on $x\bmod Q$. The inequalities $\alpha N<g(x)\le N$ change at $x=(\alpha N-v)/u$ and $x=(N-v)/u$. Divide $[\alpha,1]$ at the finitely many rational points $\alpha/u,1/u$ in that interval. Except for $O(1)$ integers within bounded distance of the resulting boundaries times $N$, interval membership is constant on each piece for all sufficiently large $N$. The offsets $v$ only affect the size of that bounded margin.

Thus, up to $O(1)$ boundary integers, both the share and the bit are fixed on each piece for each residue modulo $Q$. In a piece $(s,t)$ there are $(t-s)N/Q+O(1)$ integers in each residue. Multiplying the shares by these limiting frequencies, summing, and averaging over the $P!$ permutations gives $r$. This is a terminating rational computation. It also shows that for each fixed permutation its maximizing selection agrees, except at $O(1)$ points, with a fixed table of rational intervals and periodic masks.

## 5. Removing the approximations

Combining (1) and (3) gives

$$
r-2CJ\eta-CB/D
\ \le\ \liminf_{N\to\infty}a(N)/N
\ \le\ \limsup_{N\to\infty}a(N)/N
\ \le\ r+\alpha .
$$

For any rational $\epsilon>0$, first choose rational $\alpha<\min(1/2,\epsilon/3)$. This fixes $K,B,C$. Take integer $D>3CB/\epsilon$, which fixes $J$, and then choose rational $\eta$ with $2CJ\eta<\epsilon/3$. The displayed interval has width less than $\epsilon$, so the liminf and limsup coincide. Its endpoints are computable rationals, proving the computability assertion as well.

## 6. Which constructions suffice to approach the limit?

A table consists of finitely many disjoint rational intervals $(u,v]\subseteq(0,1]$ with $u>0$, each equipped with a period $p$ and a set of allowed residues. At endpoint $N$ a row supplies the allowed integers of $(uN,vN]$. For a source row consider its increasing, doubly infinite periodic sequence. The sums of its length-$k$ consecutive blocks occupy a set of residue classes modulo $kp$: translating a block by $p$ adds $kp$ to the sum. A **certificate** requires those classes to avoid every destination mask wherever $(ku,kv]$ and the destination interval overlap in positive width. This is the finite test implemented in the repository. [Residue checker](verify.py)

Every certificate of density $d=\sum (v-u)|R|/p$ supplies $dN-O(1)$ admissible points. Indeed a violating block must cross between two rows. With $\alpha$ below or equal to the smallest left endpoint, each cut is crossed by at most $B$ blocks of lengths $2,\ldots,K$. Section 1 repairs the resulting $O(1)$ violations. In particular $d\le\lambda$.

Conversely, we construct certificates of density arbitrarily close to $\lambda$. Let $S_N$ be the separated maximizing selection from Section 4 for a random permutation. Restoring the discarded penalties lowers its score by at most $C$ times the number of cuts counted with multiplicity over templates. Since $T_N\ge M_N$, the same union bound as in (3) gives

$$
\mathbb E\bigl[|S_N|-C b_D(S_N)\bigr]\ge M_N-2CJ\eta N-O(1).
$$

For each $N$ some permutation attains at least this expectation. There are finitely many permutations, so one works along an unbounded subsequence. Fix it. Section 4 gives a single table that differs from $S_N$ in at most $O(1)$ entries for all large $N$. The following operation repairs that table while preserving its finite description.

In one round, for every source and every $2\le k\le K$, mark the currently selected target positions in $(ku,kv]$ with any of the cyclic sum residues modulo $kp$. Delete the union of all marks simultaneously. Subdivide at the scaled endpoints, combine residues using a common multiple of the periods, and omit empty masks. This produces another finite table.

For a fixed table and $N$, its marked entries differ by $O(1)$ from the actual targets that would be deleted in a simultaneous repair round. One direction follows by counting the blocks that cross row boundaries. In the other direction, a marked integer in a cyclic sum class is a translate of a particular block sum by a multiple of $kp$. Translating the summands by the corresponding multiple of $p$ puts them within $kp$ of their average. At distance greater than $k^2p$ from both ends of $(kuN,kvN]$, the translated sum therefore has every summand in the source row. There are finitely many rows and lengths.

Changing one member of a set in $V_N$ changes the set of actual bad targets by $O_K(1)$ points. Besides the edited integer itself, only sums of blocks that contain the edited position, or straddle it after removal, can change. For each length $k$ there are at most $k$ of the former and $k-1$ of the latter. Insertion gives the same estimate by reversing the edit. Consequently, after any fixed number of rounds the repaired table still differs at $O(1)$ entries from the true simultaneous repair of $S_N$. After $K$ rounds the latter is admissible by Section 1.

The final table passes the certificate test. If a positive-width overlap admitted a collision, the Chinese remainder theorem would give a full arithmetic progression of selected targets in that overlap sharing one cyclic sum class. Except for $O(1)$ endpoints these are all genuine violations with distinct targets, so there would be a positive multiple of $N$ bad targets. The edit estimate rules this out for a table within $O(1)$ changes of an admissible set.

Along the chosen subsequence, Section 1 gives the cleaned set size at least $|S_N|-C b_D(S_N)-CBN/D$. Its table has the same size up to $O(1)$. Since $M_N\ge a(N)-\alpha N$, the final table has density at least $\lambda-\alpha-2CJ\eta-CB/D$. The parameters from Section 5 make this loss less than $\epsilon$. Thus improving the period and the number of rows can in principle approach the actual limiting density as closely as desired.

This argument concerns the maximum over a separately chosen finite set at each endpoint. The question about lower density along a **single** infinite sequence is a further problem. [Erdős problem 839](https://www.erdosproblems.com/839)

Developed and internally reviewed with OpenAI Codex and Codex subagents. This mathematical proof draft is available for independent review. The convergence and completeness theorems have not been formalized in Lean.
