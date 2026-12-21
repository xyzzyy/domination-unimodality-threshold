# Minimum degree for unimodal domination and total domination polynomials

Andrew MacKenzie

**Abstract.** For both ordinary and total domination, the least minimum degree that forces unimodality on all graphs of order $n$ is $\tfrac12\log_2 n+\log_2\log_2 n+O(1)$. This leading coefficient is half that of the central-mode threshold $\log_2 n+\log_2\log_2 n+O(1)$ for total domination. The upper bound applies to the hitting-set polynomial counting subsets that meet each of at most $n$ prescribed subsets of an $n$-element ground set. For every sufficiently large order, connected split and connected bipartite graphs give matching lower bounds up to an additive constant. At every sufficiently large even order, a connected bipartite prism at this degree scale has two strict valleys in its total domination polynomial. Exact coefficient bounds also certify finite counterexamples at minimum degrees $3,5,10$, and $12$, starting at orders 167,280 (split) and 167,284 (bipartite) for total domination and 169,740 (split) and 196,804 (bipartite) for ordinary domination. The main threshold theorems, graph constructions, and finite certificates are formalized in Lean 4 with Mathlib.

## Introduction

Let $G$ be a simple graph of order $n$. An *ordinary dominating set* of $G$ is a vertex subset that meets every closed neighborhood $N[v]$, and a *total dominating set* is a vertex subset that meets every open neighborhood $N(v)$. The ordinary domination polynomial $D(G,x)$ and the total domination polynomial $D_t(G,x)$ count these sets by size: if $d_k$ (respectively $d_{t,k}$) is the number of ordinary (respectively total) dominating sets of cardinality $k$, then $D(G,x)=\sum_{k=0}^n d_k x^k$ and $D_t(G,x)=\sum_{k=0}^n d_{t,k} x^k$.

A finite sequence $(a_k)_{k=0}^n$ is *unimodal* if there is a *mode* $m$ such that $a_0\le a_1\le\cdots\le a_m\ge a_{m+1}\ge\cdots\ge a_n$. A *strict valley* consists of indices $i<j<k$ with $a_j<\min(a_i,a_k)$. A sequence is unimodal if and only if it has no strict valley.

Let $U_o(n)$ and $U_t(n)$ be the least nonnegative integers $d$ such that every graph of order $n$ and minimum degree at least $d$ has a unimodal ordinary or total domination polynomial, respectively. Earlier minimum-degree guarantees forced not only unimodality but also a central mode at $\lceil n/2\rceil$. For total domination, requiring a central mode raises the sharp threshold to $\log_2 n+\log_2\log_2 n+O(1)$ (Theorem C of MacKenzie 2026). Dropping the central-mode requirement cuts the leading coefficient in half.

**Theorem 1 (Degree thresholds).** As $n$ tends to infinity, both thresholds equal
$$
 \tfrac12\log_2 n+\log_2\log_2 n+O(1).
$$
For all sufficiently large $n$, the upper bound for $U_t(n)$ is $\lceil\tfrac12\log_2 n+\log_2\log_2 n+12\rceil$, and the bound for $U_o(n)$ uses $11$ in place of $12$ because every closed neighborhood contains its center. The upper bound is deduced from a general result for hitting-set polynomials (Theorem 4), which holds explicitly for all $n\ge 2^{65536}$ in our Lean formalization. Matching lower bounds are given by connected split and connected bipartite graphs at every sufficiently large order (Theorem 2).

### Related work

Alikhani and Peng (2014) conjectured that the coefficient sequence of the domination polynomial is unimodal. Alikhani and Jafari stated the corresponding unimodality conjecture for total domination polynomials (2016, Conjecture 2.9) and studied their roots (2016; 2019). Alikhani and Jahari (2017) proved unimodality for several graph families. Burcroff and O’Brien (2023) proved it for spiders with at most 400 legs and for lollipop graphs. Other cases include large graphs with a universal vertex (Zhang 2021), powers of paths and cycles (Galvin and Zhang 2024), and nearly well-dominated trees (Beaton and Schoonhoven 2024). Du, Heilman and Panova (2026) constructed trees whose domination sequences fail log-concavity. Such a failure alone does not imply a strict valley.

On the minimum-degree side, Beaton and Brown (2022, Theorem 3.2) proved that $\delta(G)\ge 2\log_2 n$ forces unimodality of the ordinary domination polynomial with a mode at $\lceil n/2\rceil$. Omar (2026, Proposition 13) strengthened their coefficient-ratio method for $n\ge 4$ to $\delta(G)\ge\log_2(n(n+2))-2$, with the same central mode. For total domination, Alikhani and Jafari (2025, Theorem 3.11) proved that $\delta(G)\ge 2\log_2 n+1$ forces unimodality with a mode at $\lceil n/2\rceil$.

Counterexamples now exist for both polynomials. Ordinary domination counterexamples appear in Silverman (2026) and in the anonymous Evidence Press preprint (2026). Examples with many peaks appear in the Evidence Press preprint (2026), in Schubr (2026; for total domination at fixed minimum degree $2$), and in the anonymous bounded-degree preprint (2026; for ordinary domination at bounded maximum degree). For total domination, MacKenzie (2026) gives connected bipartite counterexamples and, in Theorem C, the sharp central-mode threshold $\log_2 n+\log_2\log_2 n+O(1)$. The anonymous Evidence Press preprint (2026) also establishes the central-mode degree scale for ordinary domination (Theorem 1.4(ii)–(iii) and Sections 8–9) and constructs counterexamples with $\delta(G)/\log_2 n\to 1/2$ (Theorem 1.4(i) and Section 7).

The prism identity $D_t(K_2\square H,x)=D(H,x)^2$ for bipartite $H$ is due to Latheeshkumar (2017, Theorem 5.2.1). Section 8 of MacKenzie (2026) combines that identity with other results to produce many valleys.

The present paper proves the sharp plain-unimodality threshold $\tfrac12\log_2 n+\log_2\log_2 n+O(1)$ for both ordinary and total domination. The leading coefficient is half the central-mode coefficient. The counterexamples in Theorem 2 match both thresholds up to an additive constant at every sufficiently large order. Theorem 8 gives two strict valleys at the same degree scale for every sufficiently large even order. Our block constraints adapt the two-family mechanism of Bhattacharyya and Kahn (2013, Section 2 and Lemma 2; see also the remark in Section 3). The new ingredients here are the unequal bundle widths, the balancing argument on a block graph whose sides can be interchanged, and the bound on the second moment of essential elements. The general proofs and exact finite certificates are formalized in Lean.

### Proof strategy and organization

For the lower bound in total domination (Section 2), we build a symmetric bipartite expander block graph $J$ with unequal bundle widths $a=\lfloor d/3\rfloor$ and $b=d-a$. Valid variable selections correspond to independent sets of bad blocks in $J$. Adjusting the right-side bundle counts balances two asymmetric families whose conditional size means differ by $\Delta=\Theta(md)$, while conditional variances stay $O(n)$, creating a strict valley across three equal-width windows. Section 3 extends this construction to ordinary domination by replicating each clause $t=48$ times so that adjacent bad blocks incur an exponential penalty $2^{-tu_v u_w}$ and can be coupled back to an independent-set law.

For the upper bound (Section 4), we prove that every hitting-set polynomial with at most $n$ tests of size at least $\lceil\tfrac12\log_2 n+\log_2\log_2 n+12\rceil$ is unimodal. Product-measure thinning identities and Harris's inequality control the mean and second-order interactions of essential elements; exponential tilting and integration by parts transfer a second-moment bound $E_k B^2\le n/8$ to fixed sizes in $[\lceil n/2\rceil,\lceil 3n/4\rceil]$, yielding $b_{k+1}-b_k<1$ and excluding strict valleys. Section 5 presents finite cyclic witnesses at minimum degrees $3,5,10$, and $12$, with technical enclosure bounds collected in Appendix A. Section 6 analyzes independent blow-ups, clique blow-ups, prisms (establishing Theorem 8), and complete bipartite graphs. Section 7 summarizes the Lean 4 formalization and exact reproduction steps, and Section 8 records open problems.

## Lower bound for every sufficiently large order

**Theorem 2 (Connected counterexamples).** For each of the two polynomials and every sufficiently large $n$, there are a connected split graph and a connected bipartite graph of order $n$ whose polynomial is nonunimodal. Each graph has minimum degree at least $\tfrac12\log_2 n+\log_2\log_2 n-C$ for an absolute constant $C$.

We first prove the total domination case. Use a bipartite block graph $J$ with $m$ indices on each side. An edge in $J$ will impose a constraint between the two blocks. Fix $\epsilon=1/256$ and $D=262144$. For each positive $m$, there is a $J$ with the following properties.

- Its adjacency matrix is symmetric, so interchange of the two sides is an automorphism.
- It contains the diagonal matching and has at most $(2D+1)m$ edges.
- Every pair of subsets, one on each side and each of size at least $\epsilon m$, has an edge between them.

For each left index, make $D$ independent uniform choices of a right index. Keep these edges, their transposes, and all diagonal edges. For subsets of sizes $s,t\ge\epsilon m$, the choices from the left subset all miss the right subset with probability $(1-t/m)^{Ds}\le e^{-D\epsilon^2m}$. There are at most $4^m$ pairs, and $D\epsilon^2=4$. The union bound gives positive probability that every pair has an edge. To construct $J$ by finite search, take the first successful table of choices in lexicographic order.

Fix a large integer $d$. Put $a=\lfloor d/3\rfloor$ and $b=d-a$. A left block contains $q_A$ disjoint bundles of $a$ variable vertices. Right block $j$ contains $q_j$ bundles of $b$ variable vertices. For each edge $ij$ of $J$ and each pair of bundles in the two blocks, add one clause vertex. Give it exactly the union of that pair as its neighborhood. A block is *good* if every bundle in it has a selected vertex. Otherwise the block is *bad*. A choice of variable vertices meets all clauses if and only if the bad blocks form an independent set of $J$.

Two graph versions realize this condition.

- **Split graph.** Put all variable vertices in one clique. Keep the clauses independent. The diagonal matching of $J$ supplies two disjoint clause neighborhoods when $m\ge2$. Thus any variable selection that meets all clauses contains at least two vertices. These vertices dominate the clique, and the clause choices are free. Extra clique vertices with no clause neighbors are also free.
- **Bipartite graph.** On the clause side, add $d$ vertices adjacent to every variable vertex. Call them anchors. On the variable side, add a dummy vertex adjacent to the anchors. A total dominating set must meet the anchors to dominate the dummy. A variable selection that meets the clauses is nonempty and dominates every anchor. The clause and dummy choices are free. Additional dummies with the same neighborhood are free too.

Each version is connected and has minimum degree exactly $d$. The clauses have degree $d$. In the split version the clique has at least $d+1$ vertices. In the bipartite version every variable or dummy is adjacent to the $d$ anchors, and each anchor has at least $d$ neighbors. Further, the clause choices, the extra free choices and the nonempty anchor choice contribute the same factor to the count for each status of the blocks.

### Balance the two families

For a bundle width $s$, set $r_s=2^{-s}$ and $h_s=-\ln(1-r_s)$. For a block with $q$ bundles, the fraction of good choices is $\beta=(1-r_s)^q$, and the ratio of bad to good choices is $\lambda=\beta^{-1}-1$. Normalize the count by the number of choices with all blocks good, including the common factor of free and anchor choices. The weight of a status is then the product of $\lambda$ over its bad blocks.

Set $P=1024\ln 2$ and $q_A=\lceil P/h_a\rceil$. On the right, use either $\lfloor q_Ah_a/h_b\rfloor$ or $\lceil q_Ah_a/h_b\rceil$ bundles per block. Thus $q_A\sim P2^a$ and $q_j\sim P2^b$, uniformly in $j$. Also all $\beta$ tend to $2^{-1024}$. Define the left family by at least $(1-2\epsilon)m$ bad blocks on the left. Define the right family with the sides interchanged. A status in either family has fewer than $\epsilon m$ bad blocks on the opposite side, by the edge property of $J$.

When all right counts are rounded down, the left family has at least the weight of the right family. To see this, pair each status with its image under the side interchange. It has more bad blocks on the left and the left weight per bad block is at least the right weight. When all right counts are rounded up, the reverse inequality holds. Now increase the bundle counts one block at a time between these two assignments. An increase multiplies any normalized status weight by a factor between $1$ and $1+O(2^{-b})$. Indeed the only changed factor can be $\lambda_j$, which changes from $\beta_j^{-1}-1$ to $(\beta_j(1-r_b))^{-1}-1$. At the first crossing, the ratio of the family weights is $1+O(2^{-b})$. If the two roundings agree, the initial assignment already has equal weights. These steps use exact comparisons if desired. Compare the rational good fractions to select the bundle counts, and sum rational status weights to find the crossing.

Outside both families, there are fewer than $(1-\epsilon)m$ bad blocks in total. One side has fewer than $\epsilon m$, and the other has fewer than $(1-2\epsilon)m$. The normalized residual weight is at most $4^m\lambda_{\max}^{(1-\epsilon)m}$. The left family contains the status with all left blocks bad and all right blocks good, of weight $\lambda_A^m$. As $d\to\infty$, both $\lambda_{\max}$ and $\lambda_A$ tend to $2^{1024}-1$, and $4(2^{1024}-1)^{-\epsilon}<1$. The residual fraction therefore tends to zero exponentially in $m$, while each family has fraction $1/2+o(1)$ of all total dominating sets.

### Separate the set sizes

For a block of width $s$ and $q$ bundles, the mean size conditional on being good is $sq/[2(1-r_s)]$. The unconditional mean is $sq/2$. Thus the difference between the good and bad means is

$$
 g(s,q)=\frac{sq r_s}{2(1-r_s)(1-\beta)}.
$$

In this construction, $g(a,q_A)/a$ and $g(b,q_j)/b$ tend uniformly to $c=P/[2(1-2^{-1024})]$. Let $\mu_L$ and $\mu_R$ be the means for the statuses with all left blocks bad and all right blocks good, and all right blocks bad and all left blocks good, respectively. Their difference is

$$
 \Delta=\mu_L-\mu_R=\sum_j g(b,q_j)-m g(a,q_A)\sim c m d/3.
$$

For a status in the left family, at most $2\epsilon m$ left blocks and $\epsilon m$ right blocks differ from the status that defines $\mu_L$. The analogous statement holds on the right. It follows that every conditional mean of each family is within $(5\epsilon+o(1))\Delta<\Delta/32$ of its reference mean. The bound comes from $g(a,q_A)\sim c d/3$ and $g(b,q_j)\sim 2cd/3$.

Given all statuses, the block choices are independent. For a good block, the size is a sum of independent binomial sizes conditioned bundle by bundle on nonemptiness. The variance of each size is at most $s/4$, as follows from the formula in the finite certificate below. For a bad block, the variance is at most $sq/[4(1-\beta)]$. For that bound, take the second moment about the unconditional mean, divide by the probability of being bad, and use that the variance minimizes the second moment about a constant. The free choices are independent Bernoulli variables. In the bipartite version the nonempty anchor choice also has variance at most $d/4$. Consequently the conditional variance is $O(n)$, with a common absolute constant. This variance bound includes all padding vertices.

There is a fixed $C_0>0$ such that, for every sufficiently large $d$, each unpadded graph has at most $C_0 m2^d$ vertices. In fact its order is $\Theta(m2^d)$. It has between $m$ and $(2D+1)m$ edges in $J$, and each edge gives $\Theta(2^a2^b)$ clauses. The number of variable vertices is $O(m(a2^a+b2^b))=o(m2^d)$.

For a sufficiently large target order $n$, write $L=\log_2 n$ and take

$$
 d=\left\lfloor\tfrac12 L+\log_2 L-C_1\right\rfloor,
 \qquad m=\left\lfloor\frac{n}{C_0 2^d}\right\rfloor.
$$

Pad the graph with free vertices to reach order $n$. Here $m\to\infty$. Also $\Delta^2/n$ is at least a fixed positive constant times $nd^2/4^d$, which is at least a fixed positive constant times $4^{C_1}$ for large $n$. Choose the fixed constant $C_1$ sufficiently large. Use three integer windows of equal width with radius $\lfloor\Delta/8\rfloor$. Center them at the nearest integers to $\mu_R$, $(\mu_R+\mu_L)/2$, and $\mu_L$. The windows are disjoint. Chebyshev's inequality gives a bound of $1/16$ on the probability of missing the corresponding outer window, for every conditional status in either family. The same bound applies to the probability of reaching the middle window from either family. Each outer window thus contains more total dominating sets than the middle window, for all sufficiently large $n$. Since the windows have equal size, the maximum coefficient in each outer window exceeds the minimum coefficient in the middle window. This gives the strict valley.

**Theorem 3 (Unpadded witnesses).** For total domination, take $m=K(\lfloor 2^d/d^2\rfloor+1)$ with $K=3\times 10^{11}$. For every $d\ge42$, both unpadded graphs have minimum degree $d$, a nonunimodal total domination polynomial, and order $n$ satisfying
$$
 K4^d\le nd^2\le 2K^2 4^d.
$$

For $d\ge 42$, we have $a=\lfloor d/3\rfloor\ge 14$, $b=d-a\ge 28\ge 14$, and $m\ge K\ge 80$. Choosing the bundle counts to satisfy $|q_v h_{s_v}-P|\le 1/50$ with $P=1024\ln 2$ ensures $2^s\le q_v\le 710\cdot 2^s$ for every block of width $s\ge 14$ (the lower bound uses $h_s\le 2r_s$ and $P-1/50\ge 1$). By the diagonal matching of $J$, the clause count gives $n\ge m2^d$. In the other direction, using $a\le 2^b$, $b\le 2^a$, the edge bound $|E|\le (2D+1)m$ with $D=262144$, and $d+1\le 2^d$, the total order (including variables, clauses, $d$ anchors, and one dummy) is at most $mc2^d$ where $c=2\cdot 710+(2D+1)710^2+1$. Since $c+1\le K$, we have $m2^d\le n\le Km2^d$. Because $d^2\le 2^d$ for $d\ge 4$, the choice of $m$ satisfies $K2^d\le md^2\le 2K2^d$, which yields both $K4^d\le nd^2\le 2K^2 4^d$ and $n\le m(md^2)=(md)^2$.

For the strict valley, the rounded bundle counts place at least $2/5$ of all valid variable selections into each of the left and right families. Every block of width $s\ge 14$ satisfies $350s\le g(s,q_v)\le 360s$, so $\Delta=\mu_L-\mu_R\ge 100md\ge 64$ and each family's conditional mean lies within $\Delta/32$ of its reference mean. The conditional variance of the variable selection plus the free clause, dummy, and nonempty-anchor choices is at most $n/2$. From $n\le (md)^2$ we obtain $8192n\le (100md)^2\le \Delta^2$, or equivalently $n/2\le (\Delta/32)^2/16$. Use the three pairwise disjoint windows $I_c=[\lfloor c-\Delta/8\rfloor,\lfloor c-\Delta/8\rfloor+\lfloor\Delta/4\rfloor)$ of equal cardinality $\lfloor\Delta/4\rfloor\ge 16$, centered at $c\in\{\mu_R,(\mu_R+\mu_L)/2,\mu_L\}$. Each integer within $3\Delta/32$ of $c$ lies in $I_c$ when $\Delta\ge 64$. By Chebyshev's inequality, at most $1/16$ (hence at most $1/8$) of each conditional fiber deviates from its mean by $\Delta/32$ or more. Together with the drift bound $\Delta/32$, at least $7/8$ of each family lands in its outer window. Each outer window therefore captures at least $(2/5)(7/8)=7/20$ of all valid selections, leaving at most $1-14/20=3/10<7/20$ for the disjoint middle window. Since the windows have equal cardinality, this produces a strict valley.

## Lower bound for ordinary domination

We now prove the ordinary domination case of Theorem 2. The total domination construction does not transfer directly: in ordinary domination, a clause vertex with no selected variable neighbor is *forced* into the dominating set rather than forbidden, so bad blocks need not form an independent set of $J$. Replicating each clause $t$ times (with $t=48$) restores an effective hard-core structure: a clause group between two bad blocks with $u_v$ and $u_w$ empty bundles loses $t u_v u_w$ free choices, imposing a penalty factor $2^{-t u_v u_w}$ on every edge inside the subgraph induced by the bad blocks. This keeps non-independent bad blocks confined to a rare defect set $B$ whose size perturbation can be coupled back to an independent-set law on $I=X\setminus B$.

Use the same block graph $J$, bundle widths $a,b$, and constant $P$ as above. Replace each clause by $t$ independent copies with the same neighbors, where $t$ is a fixed positive integer specified below. The two graph realizations still have minimum degree $d$ and are connected. In the bipartite graph keep all $d$ anchors and at least one dummy. Use extra clique vertices or dummies to reach the target order.

Given a selection of the original variable vertices, every clause copy with no selected neighbor is forced. Every other copy is free. First count selections subject to this rule alone. Include free choices of the padding or dummies, and in the bipartite graph include a nonempty anchor choice. Call this the reference count. The graph conditions that differ from this count are treated below.

### Count the two families

For a block $v$ with width $s_v$ and $q_v$ bundles, put $z_v=(2^{s_v}-1)^{-1}$ and $\lambda_v=(1+z_v)^{q_v}-1$. Write $u_v$ for the number of empty bundles in block $v$, $X=\{v:u_v>0\}$, $B$ for the vertices of positive degree in $J[X]$, and $I=X\setminus B$. Thus $I$ is independent. Normalize the reference count by its value for all bundles nonempty. The weight of a count vector $(u_v)_v$ is

$$
 \prod_v \binom{q_v}{u_v}z_v^{u_v}
 \prod_{vw\in E(J[X])} 2^{-t u_v u_w}.
$$

The factor $2^{-t u_v u_w}$ accounts for the clause copies forced on edge $vw$. Let $W(X)$ be the sum for a fixed $X$. For positive integers $u_v,u_w$, we have $u_v u_w\ge(u_v+u_w)/2$. Every vertex of $B$ belongs to at least one edge of $J[X]$. It follows that

$$
 W(X)\le\prod_{v\in I}\lambda_v\prod_{v\in B}\bigl((1+z_v2^{-t/2})^{q_v}-1\bigr)
 \le\prod_{v\in I}\lambda_v\,\rho^{|B|}.
$$

Here take $\gamma=1/100$, $\eta=\epsilon/4$, and $\rho=\eta/(8e)$. Keep $q_A=\lceil P/h_a\rceil$ on the left, and let each right count range from $q_-=\lfloor (P-\gamma)/h_b\rfloor$ to $q_+=\lfloor (P+\gamma)/h_b\rfloor$. Uniformly in this range, $q_v z_v\le P+2\gamma$ for large $d$. Choose $t$ so that

$$
 e^{(P+2\gamma)2^{-t/2}}-1\le\rho,
 \qquad (P+2\gamma)2^{-t}\le\tfrac14.
$$

For example, $t=48$ satisfies both bounds. For an independent $X$, its weight is exactly $\prod_{v\in X}\lambda_v$. For a collection $\mathcal F$ of independent sets, let $H_{\mathcal F}$ sum this product over $I\in\mathcal F$. Let $W_{\mathcal F}$ sum $W(X)$ over statuses with $X\setminus B\in\mathcal F$. Since $X$ is determined by $(I,B)$, summing the bound over all possible $B$ gives

$$
 H_{\mathcal F}\le W_{\mathcal F}\le H_{\mathcal F}(1+\rho)^{2m}.
$$

Define the left family by $|I_L|\ge(1-2\epsilon)m$ and the right family by $|I_R|\ge(1-2\epsilon)m$. By the edge property of $J$, the opposite side of $I$ has fewer than $\epsilon m$ blocks. If $I$ is outside both families, it has fewer than $(1-\epsilon)m$ blocks. Let $Z$ be the total normalized reference count and $H$ the total weight of independent sets. Since $Z\ge H\ge\lambda_A^m$, the reference probability of being outside both families is at most

$$
 \left[\frac{4(1+\rho)^2\lambda_{\max}^{1-\epsilon}}{\lambda_A}\right]^m.
$$

The base is less than $1/2$ for large $d$. In fact $\lambda_A\ge e^P-1$, $\lambda_{\max}\le e^{P+2\gamma}$, and $4e^{-\epsilon P}=1/4$. The probability of $|B|\ge\eta m$ is at most

$$
 \frac{H}{Z}\sum_{r\ge\lceil\eta m\rceil}\binom{2m}{r}\rho^r
 \le \tfrac43\,4^{-\lceil\eta m\rceil}.
$$

For the last inequality, use $\binom{2m}{r}\le(2em/r)^r$ for $r\le 2m$. Both estimates hold throughout the range of right counts.

When all right counts are $q_-$, the ratio $\lambda_A/\lambda_R$ is at least $e^{\gamma/2}$ for large $d$, where $\lambda_R$ is the common weight per right block. When they are all $q_+$, the ratio $\lambda_R/\lambda_A$ is at least $e^{\gamma/2}$. These follow from $\lambda_A\to e^P-1$ and $\lambda_R\to e^{P\pm\gamma}-1$ at the two endpoints. Pair the independent sets by side interchange. For each independent set in the left family, $|I_L|-|I_R|\ge(1-3\epsilon)m$. The favored independent family therefore exceeds the other by a factor of at least $e^{(1-3\epsilon)m\gamma/2}$. This exceeds $(1+\rho)^{2m}$ because $(1-3\epsilon)\gamma/2>2\rho$. Thus the reference family weights are ordered left first at $q_-$ and right first at $q_+$.

Increase right counts one bundle at a time between the endpoints. In the normalized count, sum over the specific empty bundles in each block. A new nonempty bundle leaves each old weight and its family unchanged. A new empty bundle introduces a factor $z_v=(2^b-1)^{-1}$ and possibly additional factors of $2^{-t u_w}$ for adjacent blocks. Its total contribution is at most $z_v Z$ before the increase, even if the new empty bundle changes $I$. Thus each family weight is nondecreasing and its increment is at most $z_v Z$. At the first step where the right weight is at least the left weight, the difference is at most $z_v Z$ using the total before the step. The outside probability is exponentially small in $m$. Each family therefore has reference probability $1/2+O(2^{-b})+O(2^{-m})$.

### Bound the size change due to the blocks in $B$

Fix $X$ and a block $v\in B$. Conditional on all other counts, the law of $u_v$ on $1,\ldots,q_v$ has weights $\binom{q_v}{k}y^k$, with

$$
 y=z_v2^{-t\sum_{w\in N_J(v)}u_w}.
$$

Here $N_J(v)$ is the open neighborhood in $J$. At least one neighbor has a positive count, so $q_v y\le1/4$. The term with $k=1$ bounds the normalization from below by $q_v y$. Therefore

$$
 \Pr(u_v=k\mid X,(u_w)_{w\ne v})\le\frac{(q_v y)^{k-1}}{k!},
 \qquad
 \Pr(u_v\ge k\mid X)\le \tfrac43\,4^{-(k-1)}.
$$

The same point bound gives $\mathbb E[u_v\mid X,(u_w)_{w\ne v}]\le e^{1/4}<2$. On an edge of $J[X]$, first condition on the count at the other endpoint to get $\mathbb E[u_v u_w\mid X]\le4$.

Let $S$ be the size of a random reference selection given $X$. Couple $S$ to a size $Y$ with bad blocks exactly $I$, all clause copies free, and the same anchor and dummy or padding choices. In each block of $B$, fill its empty bundles with independent uniform nonempty subsets. Elsewhere keep the bundle choices. The nonempty bundle choices are uniform and independent conditional on the emptiness pattern. The block counts and patterns for $I$ are independent of those for $B$, because the penalty involves only edges of $J[X]$. Thus $Y$ has the independent block laws for status $I$ from the total domination proof. For $Y$, keep each free clause choice and replace each forced clause choice by an independent fair choice. Conditional on all bundle choices, the resulting clause choices for $Y$ are independent and fair.

Filling one empty bundle changes the size by at most $d$. The expected size change from a forced copy is $1/2$. The number of edges of $J[X]$ is at most $(2D+1)m$. Hence

$$
 \mathbb E[|S-Y|\mid X]\le 2d|B|+2t(2D+1)m.
$$

This gives a probability bound for the size change. Take $d$ large enough that $2t(2D+1)\le d\eta$. For $|B|<\eta m$, the expectation is then at most $3d\eta m$. The two reference means $\mu_L$ and $\mu_R$ are the means of $Y$ for the independent statuses with all blocks bad on the left or all blocks bad on the right, respectively. Use $g(s,q)$ from the total domination proof. Uniformly in our count range, $350\le g(s,q)/s\le360$ for large $d$. This follows from $qh_s\in[P-2\gamma,P+2\gamma]$ and $r_s/h_s\to1$. Therefore

$$
 \Delta=\mu_L-\mu_R\ge m(350b-360a)>100md.
$$

In either family, $I$ differs from its reference status in at most $2\epsilon m$ blocks on the family's side and fewer than $\epsilon m$ on the opposite side. The drift in the conditional mean of $Y$ is at most $360\epsilon m(a+2b)<\Delta/32$ for large $d$. If also $|B|<\eta m$, Markov's inequality gives

$$
 \Pr(|S-Y|>\Delta/32\mid X)\le\frac{96d\eta m}{\Delta}<\tfrac1{100}.
$$

### Count dominating sets in the two graphs

In the split graph, a nonempty selection of the original variable vertices dominates the clique. The reference clause rule then characterizes dominating sets. If the original variable selection is empty, the status has $X=B=V(J)$ and $I=\varnothing$. Any selections to discard from the reference count are thus outside both families.

In the bipartite graph, write $V$ for the original variable vertices, $C$ for the number of clause copies, and $p\ge1$ for the number of dummies including padding. Let $U(T)$ be the set of clause copies with no neighbor in $T\subseteq V$ and put $h(T)=|U(T)|$. The reference polynomial is

$$
 ((1+x)^d-1)(1+x)^p\sum_{T\subseteq V} x^{|T|+h(T)}(1+x)^{C-h(T)}.
$$

With at least one selected anchor, the variables and dummies are dominated. The unselected anchors need a selected variable or dummy. The reference selections to discard have no selected variable or dummy and use a proper nonempty subset of the anchors. All clause copies are forced in this case. Subtract $x^C((1+x)^d-1-x^d)$ to get the exact nonempty-anchor contribution. These discarded selections have $I=\varnothing$.

With no selected anchor, every dummy is forced, and these dummies dominate all anchors. Each unselected variable needs a selected clause neighbor. The exact contribution to add is

$$
 x^p\sum_{T\subseteq V}x^{|T|}
 \sum_{\substack{F\subseteq\{\text{clause copies}\},\ U(T)\subseteq F\\
                   \forall v\in V\setminus T:\ N_G(v)\cap F\ne\varnothing}} x^{|F|}.
$$

For the asymptotic count, add any nonempty anchor subset to an anchor-free dominating set. Each result is a dominating set, and deletion of its selected anchors recovers the original set. Thus the number of anchor-free sets is at most the number with an anchor divided by $2^d-1$. Their fraction of all dominating sets is at most $2^{-d}$. The exact polynomial contributions above apply also at finite $d$.

### Find a strict valley

The unpadded graph in either realization has order $\Theta(m2^d)$ since $t$ is fixed. Choose $C_0$ as in the total domination proof, large enough to leave room for at least one dummy in the bipartite graph. Use the same $d,m$ for a target order $n$ and the same padding. Then $\Delta^2/n$ can be made arbitrarily large by increasing the fixed constant $C_1$. The conditional variance of $Y$ is $O(n)$ by the independent-block variance bound, including the padding and anchors. Choose $C_1$ so that $\Delta^2\ge409600n$. The variance bound used in Lean is $4n$. Chebyshev's inequality bounds the probability that $Y$ differs from its conditional mean by more than $\Delta/32$ by $1/100$.

Call a status light if $|B|<m/1024$. Each family restricted to light statuses has at least $12/25$ of the reference count for large $n$. Indeed, the fraction outside both families and the difference of the two family fractions are each at most $1/100$. Discarding the heavy statuses costs at most another $1/100$, so each fraction is at least $(1-1/100-1/100)/2-1/100=12/25$.

For a light status in either family, the two probability bounds and the drift estimate put $S$ within $3\Delta/32$ of the corresponding reference mean with probability at least $49/50$. Both graph realizations keep these selections. The split graph has at most the reference count of dominating sets. The bipartite graph has at most $32/31$ times that count for $d\ge5$. Thus each outer window contains a fraction at least
$$
 \frac{12}{25}\cdot\frac{49}{50}\cdot\frac{31}{32}>\frac9{20}
$$
of all dominating sets. The disjoint middle window contains less than $1/10$. The three equal-width windows give a strict valley of $D(G,x)$ at every sufficiently large order.

## Upper bound for unimodality

**Theorem 4 (Hitting sets).** Let $n\ge 2^{65536}$ and consider at most $n$ subsets of an $n$-element set. Suppose each subset has size at least

$$
 \ell=\left\lceil\tfrac12\log_2 n+\log_2\log_2 n+12\right\rceil.
$$

Let $a_k$ count the $k$-element sets that meet every member of this family. Then the sequence of counts is unimodal.

Open and closed neighborhoods give the two upper bounds in Theorem 1. Theorem 2 supplies the lower bounds. The argument below works for all sufficiently large $n$. The Lean proof gives the explicit cutoff above.

Call a set *valid* if it meets every member of the family. For a valid set $S$, let $B(S)$ count the selected elements whose individual deletion makes $S$ invalid. Let $C(S)$ count unordered pairs of individually deletable elements whose simultaneous deletion makes $S$ invalid. Each element counted in $B$ has a witness with exactly one selected element. Each pair counted in $C$ has a witness with exactly two selected elements. A witness cannot certify two different elements or pairs of the same type.

### Bound essential elements under product sampling

Select each element independently with probability $p$, and put $H(p)=\Pr_p(S\text{ is valid})$. Let $E_p$ denote conditional expectation given validity. For valid $S$, independently delete each selected element with probability $t$. The probability of success is

$$
 1-t B(S)+t^2\left(\binom{B(S)}2-C(S)\right)+O(t^3).
$$

An essential deletion makes $S$ invalid. With no essential deletion, failure to second order is precisely an individually deletable pair counted by $C$. Thinning any invalid set leaves it invalid. Thus differentiation of $H(p(1-t))$ gives the exact identities

$$
 pH'(p)=H(p)E_p B,
 \qquad p^2 H''(p)=H(p)E_p[B(B-1)-2C].
$$

Product-measure association gives $\Pr_p(|S\cap e|\le r\mid S\text{ valid})\le \Pr_p(|S\cap e|\le r)$ for each list member $e$. This is the increasing-decreasing form of Harris's inequality (Harris 1960). It follows by induction on the independent coordinates. In the induction step, the conditional means of an increasing and a decreasing function vary in opposite directions with the last coordinate, so their covariance is nonpositive.

For $p\ge 1/2-2/\sqrt n$ and large $n$, adding Bernoulli trials can only decrease the probability of at most $r$ successes. For $r=1,2$ it therefore suffices to bound the lower tails of $\operatorname{Bin}(\ell,p)$. Since $(1+4/\sqrt n)^\ell\le2$, the bounds $8\ell 2^{-\ell}$ and $16\ell^2 2^{-\ell}$ follow by summing the first two or three binomial terms. In particular let

$$
 U=8n\ell 2^{-\ell}\le 8\cdot2^{-12}\sqrt n,
 \qquad V=16n\ell^2 2^{-\ell}=o(n).
$$

Here $\ell\le\log_2 n$ for large $n$. Then $E_p B\le U$, $E_p C\le V$, and $0\le H'(p)/H(p)\le3U$. These inequalities hold uniformly in the range of $p$ used below. On an interval of length at most $5/\sqrt n$ in that range, the largest $H$ is at most twice the smallest.

### Pass the bound to fixed sizes

For $k$ between $\lceil n/2\rceil$ and $\lceil3n/4\rceil$, let $F_k$ be the fraction of valid $k$-sets and $E_k$ be expectation on uniform valid $k$-sets. The sequence $F_k$ is nondecreasing, by exposing elements in a random order. Write $p_0=k/n$ and $p_-=p_0-2/\sqrt n$. We first show $F_k\ge H(p_-)/2$.

Under product sampling, weighting by $e^{\theta |S|}$ changes the sampling probability to $p_\theta=pe^\theta/(1-p+pe^\theta)$. The increase is at most $\theta/4$ for positive $\theta$. Thus the conditional moment generating function of $|S|-np$ is the ordinary binomial moment generating function times $H(p_\theta)/H(p)$. At $p=p_-$ and $\theta=1/\sqrt n$, the latter ratio is at most $2$, and the binomial factor is at most $e^{1/8}$. The binomial bound follows because the second derivative of the log moment generating function of each Bernoulli variable is at most $1/4$. Hence $\Pr_{p_-}(|S|>k\mid\text{valid})\le2e^{-2+1/8}<1/2$. Summing over sizes at most $k$ and using $F_j\le F_k$ proves $F_k\ge H(p_-)/2$. In particular $H(p)\le4F_k$ for $p\in[p_0,p_0+2/\sqrt n]$.

Let $B_s(S)$ count the essential elements that have a witness of size at most $M=\lceil10\log_2 n\rceil$. Grow a uniform $k$-set to a uniform $r$-set by adding random unused elements, where $k\le r\le k+3\sqrt n$. If the $k$-set is valid it stays valid. For any ordered pair counted by $B_s(S)^2$, including a repeated element, choose their witnesses. The pair remains essential if none of the new elements is in the union of those witnesses. The union has at most $2M$ elements. The probability of hitting it is at most $2M(r-k)/(n-k)=o(1)$, hence at most $1/2$ for large $n$. Averaging over pairs gives

$$
 \mathbb E[\mathbf 1_{\mathrm{valid}}B^2\mid |S|=r]\ge\tfrac12F_k E_k[B_s^2].
$$

For each $p\in[p_1,p_2]=[p_0+1/\sqrt n,p_0+2/\sqrt n]$, the binomial rank lies in $[k,k+3\sqrt n]$ with probability at least $3/4$ by Chebyshev's inequality. Thus $H(p)E_p[B^2]\ge3F_k E_k[B_s^2]/8$ throughout this interval. In the other direction use the exact identity for $H''$ and integrate. Integration by parts and $H'\ge0$ give

$$
\begin{aligned}
 \int_{p_1}^{p_2}H(p)E_p[B^2]\,dp
 &=\int_{p_1}^{p_2}\left(p^2H''(p)+H(p)E_p[B+2C]\right)\,dp\\
 &\le H'(p_2)+\frac{H(p_2)(U+2V)}{\sqrt n}.
\end{aligned}
$$

Combine the inequalities, $H(p_2)\le4F_k$, and $H'(p_2)\le3U H(p_2)$. They give $E_k B_s^2\le32\sqrt n U+(32/3)(U+2V)\le n/16+o(n)$.

The long witnesses give $o(n)$ in the second moment. In product sampling with $p=p_0\ge1/2$, Harris's inequality (Harris 1960) and the union bound give conditional probability at most $n(M+1)2^{-M}$ that any member of size greater than $M$ has at most one selected element. The unconditioned probability of size exactly $k$ is $\Omega(n^{-1/2})$. For this last fact, $k$ is a binomial mode, and Chebyshev's inequality puts at least $3/4$ of the mass on $O(\sqrt n)$ consecutive ranks. Dividing by the rank probability and using $H(p_0)/F_k\le4$ bounds the corresponding event probability on the valid $k$-sets by $O(\sqrt n\,n(M+1)2^{-M})$. If this event fails, $B=B_s$. Otherwise $B^2\le n^2$. It follows uniformly for the ranks considered that $E_k B^2\le n/16+o(n)\le n/8$ for sufficiently large $n$.

### Rule out a strict valley

Write $b_k=E_k B$. If we grow a uniform valid $k$-set by one uniform unused element, its $B$ cannot increase. Under this coupling, each valid $(k+1)$-set $T$ is reached with probability proportional to $k+1-B(T)$, its count of valid $k$-element predecessors. Writing $B(k+1-B)=b_{k+1}(k+1-B)+(B-b_{k+1})(k+1-b_{k+1})-(B-b_{k+1})^2$ and taking expectation under $E_{k+1}$ yields

$$
 \frac{\mathbb E_{k+1}[B(k+1-B)]}{\mathbb E_{k+1}[k+1-B]}
 = b_{k+1} - \frac{\operatorname{Var}_{k+1}(B)}{k+1-b_{k+1}}.
$$

Since the coupling cannot increase $B$, the left-hand side is at most $b_k$, and hence

$$
 b_{k+1}-b_k\le\frac{\operatorname{Var}_{k+1}(B)}{k+1-b_{k+1}}<1
$$

for consecutive ranks in the range above. Indeed, for $k+1$ in this range we have $E_{k+1}B^2\le n/8$, so $\operatorname{Var}_{k+1}(B)\le n/8$ and $b_{k+1}\le\sqrt{n/8}$, giving $k+1-b_{k+1}\ge n/2-\sqrt{n/8}>n/8\ge\operatorname{Var}_{k+1}(B)$ for all $n\ge 1024$. Counting the same additions gives $a_{k+1}(k+1-b_{k+1})=(n-k)a_k$. Thus the sign of $a_{k+1}-a_k$ is the sign of $b_{k+1}-(2k+1-n)$. In the middle range the latter quantity strictly decreases with $k$, since the subtracted term increases by $2$. The sign cannot go from negative to positive there.

Below $\lceil n/2\rceil$, upward closure gives $a_{k+1}\ge a_k$. From $k\ge\lceil3n/4\rceil$ the sequence is nonincreasing. For the last claim, a uniform $k$-set misses a tested set of size $s$ with probability at most $4^{-s}$. A missed set permits at most $s$ one-element repairs. The union bound for misses and repairs gives $a_k\ge\binom nk(1-\sum_e4^{-|e|})$ and at most $\binom nk\sum_e|e|4^{-|e|}$ one-element repairs in all. Since $\sum_e(|e|+1)4^{-|e|}\le n(\ell+1)4^{-\ell}=o(1)$, the repair count is at most $a_k$. Counting all valid additions gives $(k+1)a_{k+1}\le(n-k+1)a_k\le(k+1)a_k$. This finishes the upper bound. For total domination, graphs with an isolated vertex have the zero polynomial.

### Explicit cutoff in Theorem 4

The quantitative proof in `LogarithmicUpper.lean` verifies all numerical requirements of the argument above whenever $n\ge 2^{65536}$. Write $L=\log_2 n$, $s=\sqrt n$, $\ell=\lceil\tfrac12 L+\log_2 L+12\rceil$, and $M=\lceil 10L\rceil$. The cutoff gives $L\ge 65536$, $s\ge 2^{26}=67{,}108{,}864$, $\sqrt L\ge 256$, and $\sqrt s\ge 8192$. Using $\log_2 x\le 4\sqrt x$ for $x\ge 0$ (from $\ln x\le 2\sqrt x$ and $\ln 2>1/2$), we obtain $\ell\ge 2$, $\ell\le\tfrac23 L$, $8\ell+1\le s$, and $M\le s/96$. From these basic estimates, each required budget follows directly:

- **Tail factor.** Since $4\ell/s\le 1/2$, $(1/2+2/s)^\ell=2^{-\ell}(1+4/s)^\ell\le 2^{-\ell}e^{4\ell/s}\le 2^{-\ell}e^{1/2}\le 2\cdot 2^{-\ell}$.
- **First moment.** Because $2^\ell\ge 2^{\frac12 L+\log_2 L+12}=4096sL$ and $\ell\le\tfrac23 L$, $U=8n\ell 2^{-\ell}\le 8s^2(\tfrac23 L)/(4096sL)=s/768$.
- **Short-witness budget.** Using $V=2\ell U$ and $1+4\ell\le s$, we get $32sU+\tfrac{32}{3}(U+2V)=32sU+\tfrac{32}{3}(1+4\ell)U\le n/24+\tfrac{32}{3}(n/768)=n/18\le n/16$.
- **Long-witness budget.** Since $2^{M+1}\ge 2^{10L}=n^{10}$ and $8(M+1)\le n$, the long-witness cap satisfies $W=8n(M+1)2^{-(M+1)}\le n^{-8}$. Together with the binomial mode bound $T\ge (3/4)/(2\lceil s\rceil+1)\ge (3/4)/n$, this yields $4n^2 W\le 4n^{-6}\le 3/64=(n/16)((3/4)/n)\le (n/16)T$.
- **Upper-tail repair budget.** From $U\le s/768\le 8s$ we get $s\ell\le 2^\ell$, hence $n\ell^2\le 4^\ell$. Because $\ell\ge 2$, $n(\ell+1)\le 2n\ell\le n\ell^2\le 4^\ell$.

These five bounds feed directly into the proof above for any family of at most $n$ sets of size at least $\ell$, proving Theorem 4.

## Exact finite witnesses

**Theorem 5 (Finite counterexamples).** For each minimum degree in $\{3,5,10,12\}$ and each of the two polynomials, there are connected split and connected bipartite graphs of that minimum degree with a strict valley.

A simpler cyclic block graph gives smaller finite certificates. Use $m$ blocks on each side, $p$ singleton bundles in every left block, and $q$ bundles of width $b$ in every right block. Join right block $i$ to left blocks $i$ and $i+1$ modulo $m$. Use the split and bipartite realizations above, with $d=b+1$ and no extra padding. There are $C=2mpq$ clauses. The split order is $C+m(p+bq)$, and the bipartite order is larger by $b+2$. The first table gives indices for total domination.

| Graph | Minimum degree | Order | $(m,p,q,b)$ | Strict valley indices |
| --- | ---: | ---: | --- | --- |
| Split | 3 | 196,800 | $(80,22,53,2)$ | $(99280,99547,99813)$ |
| Bipartite | 3 | 196,804 | $(80,22,53,2)$ | $(99282,99549,99816)$ |
| Split | 5 | 301,895 | $(55,15,161,4)$ | $(151360,151744,152128)$ |
| Bipartite | 5 | 301,901 | $(55,15,161,4)$ | $(151363,151747,152131)$ |
| Split | 10 | 59,071,430 | $(170,20,7091,9)$ | $(29537415,29541873,29546331)$ |
| Bipartite | 10 | 59,071,441 | $(170,20,7091,9)$ | $(29537421,29541878,29546336)$ |
| Split | 12 | 768,434,821 | $(413,23,32642,11)$ | $(384222160,384237896,384253632)$ |
| Bipartite | 12 | 768,434,834 | $(413,23,32642,11)$ | $(384222167,384237903,384253639)$ |

*Table 1: Original cyclic witnesses for total domination. All eight graphs also witness nonunimodality for ordinary domination (see Section 5.1).*

These parameters are compressed graph descriptions. The search does not certify minimal order. It uses floating-point estimates to select candidates. The verification uses directed rational bounds. In degree 3, a separate FLINT integer computation verifies the split valley by exact pure counts and an exact residual mass.

For the transfer formula, put $A=(1+x)^p$, $F=x^p$, $B=(1+x)^{bq}$ and $H=((1+x)^b-1)^q$. Track whether each left block is full. The polynomial on the variables is

$$
 \operatorname{tr}\left(\begin{pmatrix}(A-F)H&(A-F)H\\FH&FB\end{pmatrix}^{\!m}\right).
$$

A right block can have an empty bundle only if both adjacent left blocks are full. This gives the matrix entries with current block as row and next block as column. Multiply by $(1+x)^C$ in the split version. In the bipartite version multiply by $(1+x)^{C+1}((1+x)^d-1)$. Direct subset enumeration checks both polynomials on small graphs.

The pure families require all singleton vertices, or all right bundles to be nonempty, respectively. Their variable polynomials are $(FB)^m$ and $(AH)^m$, with intersection $(FH)^m$. At $x=1$ divide each entry of the matrix by $FB$. With $e=(1-2^{-b})^q$ and $v=2^p e$, the result is

$$
 \begin{pmatrix}v-e&v-e\\e&1\end{pmatrix}.
$$

Divide this by $\max(1,v)$. Its $m$-th power has trace equal to the total mass divided by the larger pure mass. The two relative pure masses are $(1/\max(1,v))^m$ and $(v/\max(1,v))^m$. The relative intersection mass is $(e/\max(1,v))^m$. The verifier [local_bounds.py](../verification/local_bounds.py) encloses these masses with directed rational arithmetic, bounds the point probabilities of the pure families and the error terms via a grouped Fourier local-limit inequality, and compares the resulting lower bounds at the outer indices against the upper bound at the middle index. Larger examples are also checked by comparing three equal-width window masses using Bernstein's inequality (Boucheron, Lugosi and Massart 2013, Corollary 2.11, p. 38) and a geometric bound on mixed-status residual words. Appendix A gives the explicit error bounds, rounding intervals, and Lean complex-ball parameters for all verification methods.

The full integer polynomial is computed only on the small graphs used to check the formulas. The larger graph checks compare directed rational bounds on selected coefficients or window masses. The optional integer check in `verify.py` compares explicit FLINT integer bounds at the three split indices for minimum degree 3. From `verification/` in the supplement (Section 7), run:

```sh
set -o pipefail
uv run --with python-flint==0.9.0 python -B verify.py --integer-check \
  | diff - certificates.txt
```

The script `scan.py` performs the floating-point parameter search; its safety factor yields larger parameters than the certified tables. The recorded replay is in [certificates.txt](../verification/certificates.txt).

### Smaller finite witnesses

The table gives smaller examples in the same cyclic family. For ordinary domination, the verifier also certifies all eight graphs in the first table. Five use the same indices. The degree-three split and bipartite graphs use $(99300,99493,99790)$ and $(99302,99495,99792)$, respectively. The degree-ten bipartite graph uses $(29537421,29541879,29546337)$.

A floating-point search suggested the smaller graph parameters and indices near the two local maxima and the minimum between them. The coefficient bounds below give strict inequalities at the listed indices. The smaller search covered both graph types for total domination and only split graphs for ordinary domination.

| Polynomial and graph | Minimum degree | Order | $(m,p,q,b)$ | Strict valley indices |
| --- | ---: | ---: | --- | --- |
| Total, split | 3 | 167,280 | $(68,22,53,2)$ | $(84508,84518,84792)$ |
| Total, bipartite | 3 | 167,284 | $(68,22,53,2)$ | $(84510,84520,84794)$ |
| Ordinary, split | 3 | 169,740 | $(69,22,53,2)$ | $(85733,85776,86042)$ |
| Total, split | 5 | 214,071 | $(39,15,161,4)$ | $(107445,107474,107834)$ |
| Total, bipartite | 5 | 214,077 | $(39,15,161,4)$ | $(107448,107477,107838)$ |
| Ordinary, split | 5 | 230,538 | $(42,15,161,4)$ | $(115707,115729,116137)$ |
| Total, split | 10 | 43,368,408 | $(151,18,6382,9)$ | $(21686967,21690112,21690440)$ |
| Total, bipartite | 10 | 43,368,419 | $(151,18,6382,9)$ | $(21686973,21690118,21690446)$ |
| Ordinary, split | 10 | 39,634,704 | $(138,18,6382,9)$ | $(19820928,19822078,19822550)$ |
| Total, split | 12 | 568,160,720 | $(430,19,26965,11)$ | $(284094063,284094741,284104808)$ |
| Total, bipartite | 12 | 568,160,733 | $(430,19,26965,11)$ | $(284094069,284094748,284104814)$ |
| Ordinary, split | 12 | 592,362,375 | $(375,21,29804,11)$ | $(296190643,296201980,296202343)$ |

*Table 2: Smaller cyclic witnesses for total and ordinary domination. The search covered both graph types for total domination and split graphs for ordinary domination.*

For the ordinary split polynomial, let $u$ and $w$ be the numbers of unselected singletons in two consecutive left blocks. A right bundle between those blocks has $2p$ clauses. All are free if the bundle is nonempty. If it is empty, $u+w$ clauses are forced. The ordinary polynomial is $\operatorname{tr}(M^m)$, where

$$
 M_{uw}=\binom{p}{u}x^{p-u}
 \left[\bigl((1+x)^b-1\bigr)(1+x)^{2p}
 +x^{u+w}(1+x)^{2p-u-w}\right]^q,
 \qquad 0\le u,w\le p.
$$

A nonempty variable selection dominates the clique. When the variable selection is empty, the forced clauses dominate it because every variable vertex has a clause neighbor.

Write $D_s(x)$ for the ordinary split polynomial. For the ordinary bipartite graph use the relaxed polynomial $R(x)=((1+x)^{d+1}-1)D_s(x)$. The extra factor counts a nonempty anchor choice with a free dummy, or a selected dummy with no anchor. The ordinary bipartite polynomial is

$$
 R(x)-x^C((1+x)^d-1-x^d)-E(x),
$$

where the explicit subtraction removes the cases with a proper nonempty anchor choice and no selected variable or dummy. The polynomial $E(x)$ counts the anchor-free selections that leave an unselected variable undominated. Fix the variable selection and one unselected variable. If any adjacent clause is forced, the variable is dominated. Otherwise all its adjacent clauses are free, and the fraction that omit all of them is $2^{-2q}$ for a singleton and $2^{-2p}$ for a vertex of a right bundle. The union bound gives

$$
 0\le [x^k]E(x)\le E(1)\le \bigl(mp\,2^{-2q}+mbq\,2^{-2p}\bigr)D_s(1).
$$

For the coefficient calculation, normalize the polynomial by the count of the pure family with all singletons selected and apply a roots-of-unity Fourier filter with outward-rounded Arb and Acb balls, bounding alias tails and omitted frequencies analytically (see Appendix A for the exact formulas and parameters of both the primary calculation and the second grid calculation, as well as the Lean complex-ball evaluation). The upper endpoint at the middle index must lie below both outer lower endpoints. To reproduce the original ordinary and smaller certificates, and the second grid calculation for all 28 examples, run from `verification/`:

```sh
set -o pipefail
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --certify --smaller
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --grid-check | diff - grid-certificates.txt
```

## Graph operations

### Independent blow-ups Put $Y_t=(1+x)^t-1$. Replacing every vertex by $t$ independent twins gives

$$
 D_t(G[E_t],x)=D_t(G,Y_t),\qquad \delta(G[E_t])=t\,\delta(G).
$$

A vertex in a fiber has a selected neighbor exactly when the projection of the selection meets the open neighborhood of that fiber's base vertex. Each occupied fiber gives the factor $Y_t$. This proves the identity, including graphs with isolated vertices.

**Theorem 6 (Finite central mode criterion).** Suppose $M$ tests on an $n$-element set each have size at least $\ell$, and $M(\ell+1)\le 2^\ell$. Then the hitting-set polynomial has a mode at $\lceil n/2\rceil$.

At each rank $k\ge\lceil n/2\rceil$, a uniform $k$-set misses a test of size $s$ with probability at most $2^{-s}$. Each additional excluded element reduces the number of choices by at least half. Charge one miss and at most $s$ repairs to each missed test. Since $(s+1)2^{-s}$ is nonincreasing, the number of invalid sets plus the number of repairs is at most
$$
 \binom nk M(\ell+1)2^{-\ell}\le \binom nk.
$$
Thus the number of repairs is at most $a_k$. The addition count from the upper bound gives $a_{k+1}\le a_k$. Upward closure gives the reverse inequality below the center. Hence $\lceil n/2\rceil$ is a mode.

A strict valley need not survive a blow-up. The split witness of order $196800$ has a strict valley. Its tenfold independent blow-up has order $1968000$ and minimum degree $30$. For its open neighborhoods, $1968000\cdot31=61008000<2^{30}$. The finite criterion gives a unimodal total domination polynomial with a mode at $984000$. In general, a nonunimodal blow-up of order $N$ must satisfy $t\delta(G)\le\tfrac12\log_2 N+\log_2\log_2 N+O(1)$ by the upper bound above.

**Theorem 7 (Growing independent blow-ups).** For every $t\ge 14$, there is a connected bipartite $t$-fold independent blow-up of minimum degree $3t$ with a nonunimodal total domination polynomial and order $\Theta(4^{3t})$.

Choose $a=t$, $b=2t$, and form the bipartite graph from the block construction as a $t$-fold blow-up. Before blowing up, use respective bundle widths $1$ and $2$, one vertex per clause, three anchors, and one dummy. After blowing up, the block weights are exactly those in the proof with $a=t$ and $b=2t$, and the free clause and dummy count is multiplied by $t$. The anchor choice is nonempty among $3t$ vertices. All the count and mean comparisons still hold. The order is $\Theta(t m2^{3t})$ and the mean separation is $\Theta(mt)$. For $t\ge 14$, put $d=3t\ge 42$ and take $m=K(\lfloor 2^{3t}/(9t)\rfloor+1)=K(\lfloor t\cdot 2^{3t}/(3t)^2\rfloor+1)$ with $K=3\times 10^{11}$ as in Theorem 3. Then $a=t\ge 14$, $b=2t\ge 28\ge 14$, and $m\ge K\ge 80$. The base graph before blowing up has minimum degree $3$ and is connected and bipartite; after blowing up by $t$, the graph has minimum degree $3t$ and is isomorphic to the unpadded bipartite construction with $t$ copies per clause and $t$ dummies. Using the same bundle-count bounds $2^s\le q_v\le 710\cdot 2^s$, the edge bound $|E|\le (2D+1)m$, $d+1\le 2^d$, and $t\le mt2^d$, its order $n$ satisfies $mt2^{3t}\le n\le m(c(t)+t)2^{3t}\le Kmt2^{3t}$, where $c(t)=2\cdot 710+t(2D+1)710^2+1$ satisfies $c(t)+t\le Kt$. Because $(3t)^2\le 2^{3t}\le t\cdot 2^{3t}$, we have $Kt2^{3t}\le m(3t)^2\le 2Kt2^{3t}$. Combining these estimates gives $Kt^2 4^{3t}\le n(3t)^2\le 2K^2 t^2 4^{3t}$—which cancels $t^2$ to yield $K4^{3t}\le 9n\le 2K^2 4^{3t}$—and also $n\le m(m(3t)^2)=(3mt)^2$. Hence $8192n\le (100m(3t))^2\le\Delta^2$, so the exact same $2/5$ family mass, $7/8$ Chebyshev window bound, and $7/20$ versus $3/10$ comparison from Theorem 3 yield a strict valley. In particular $t$ can grow proportionally to the logarithm of the final order.

### Clique blow-ups Write $I(P)$ for the isolated vertices of $G[P]$. A projection $P$ must ordinarily dominate $G$. A selected fiber whose vertex lies in $I(P)$ must have at least two chosen vertices. All other selected fibers need only be nonempty. Hence

$$
 D_t(G[K_t],x)=\sum_{P\text{ ordinarily dominates }G}
      Y_t^{|P|-|I(P)|}(Y_t-tx)^{|I(P)|},
 \qquad \delta(G[K_t])=t\delta(G)+t-1.
$$

The isolate factor explains why the independent composition formula does not give the clique polynomial. For example, take $G=K_2$, $t=2$. The independent blow-up has polynomial $4x^2+4x^3+x^4$, and the clique blow-up has $6x^2+4x^3+x^4$. A related clique calculation for a complete base graph $K_m[K_n]$ is in Alikhani and Jafari (2019, Theorem 2.8). That result does not give a general clique blow-up formula.

### Prisms and multiple valleys If $H$ is bipartite, the two sides of $K_2\square H$ each project bijectively onto $V(H)$. Under these projections the neighbors of a prism vertex map to its base vertex and the base neighbors. Thus selections on each side must ordinarily dominate $H$, independently, and

$$
 D_t(K_2\square H,x)=D(H,x)^2,\qquad \delta(K_2\square H)=\delta(H)+1.
$$

This identity is due to Latheeshkumar (2017, Theorem 5.2.1).

Here is a finite sufficient condition for two strict valleys. Suppose each of $[x,x+w]$ and $[y,y+w]$ contains at least $9/20$ of the ordinary dominating sets by size, where $x,y,w$ are nonnegative integers and $x+4w+1<y$. In the square, the three intervals of length $2w+1$ starting at $2x,x+y,2y$ receive fractions at least $81/400,162/400,81/400$, respectively, by pairing sets from the two original intervals. Pairs with at least one set outside the original intervals have fraction at most $1-(9/10)^2=76/400$. Between each two consecutive sum intervals there is room for another interval of the same length. Only those outside pairs can contribute to either intervening interval. Thus the three maxima and two intervening minima give two strict valleys with a common central peak.

**Theorem 8 (Two valleys in a prism).** For every sufficiently large even $N$, there is a connected bipartite prism of order $N$ and minimum degree $\tfrac12\log_2 N+\log_2\log_2 N+O(1)$ whose total domination polynomial has two strict valleys.

Take the bipartite ordinary witness $H$ of order $n$ above. Set $x=\lfloor\mu_R-\Delta/10\rfloor_+$, $y=\lfloor\mu_L-\Delta/10\rfloor_+$ and $w=\lfloor\Delta/5\rfloor+1$, where the subscript truncates negative values to zero. Each interval contains the integer sizes within $3\Delta/32$ of its mean. For $\Delta\ge64$, we have $x\le\mu_R$, $y>\mu_L-\Delta/10-1$ and $4w+1\le4\Delta/5+5$, so $x+4w+1<y$. The ordinary lower bound gives the required fraction $9/20$ in both intervals.

The prism is connected and bipartite. It has order $N=2n$ and minimum degree $d+1$. Changing $n$ to $2n$ changes the logarithmic expression by at most $3/2$ for $n\ge2$. Together with the upper bound this gives
$$
 \delta(K_2\square H)=\tfrac12\log_2 N+\log_2\log_2 N+O(1)
$$
with two strict valleys. Section 8 of MacKenzie (2026) combines Latheeshkumar's identity (Latheeshkumar 2017, Theorem 5.2.1) with other results to give many valleys. A related ordinary-domination construction appears in the anonymous Evidence Press preprint (2026, Theorem 1.4(i) and Section 7).

### Complete bipartite graphs A total dominating set meets both sides, so the polynomial for $K_{r,s}$ is $Y_r Y_s$. Both factors have log-concave coefficients and contiguous support. The convolution of such sequences is log-concave, so this family gives no strict valleys.

## Formalization and reproducibility

The PDF attachment `supplement.zip` contains the Lean proofs, verification scripts, certificates, and manuscript sources. Save the attachment, extract it, and follow the instructions in [README.md](../README.md). The same files are stored at [https://github.com/xyzzyy/domination-unimodality-threshold](https://github.com/xyzzyy/domination-unimodality-threshold) (currently private, to be made public upon publication; use the attached `supplement.zip` until then).

The [Lean project](../mathlib/) (pinned to Lean `v4.36.0` and Mathlib revision `fc4f59e`) proves both thresholds, the graph classifications, the unpadded order bounds, the finite central-mode criterion, the blow-up results, and the two-valley prism theorem using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). The audit script `Audit.lean` confirms that the entry point imports all 132 proof files and checks 2,871 theorem declarations across 133 modules: 2,820 depend only on the standard axioms, and the remaining 51 depend on the 30 distinct `native_decide` comparisons below.

The 28 finite coefficient comparisons are split by method: six use exact integer bounds (the four original degree-three cases and the original total degree-five pair), while the other 22 use the complex grid method in Lean. Two additional total split examples use grid interval comparisons for the window masses. Each of these 30 concrete comparisons reduces to one integer inequality checked with Lean's native evaluator, while all surrounding error bounds and graph reductions are proved in Lean; these finite proofs therefore also rely on Lean's compiler and runtime for those evaluations. The tenfold blow-up example reuses the original degree-three split certificate and adds no new native comparison of its own.

The general local estimates also have Lean proofs using only standard axioms: `LocalLimit.lean` and its dependencies prove the grouped local error bound and the rounded density interval stated in Appendix A; `Bernstein.lean` proves the one-sided and rational Bernstein bounds; and `CyclicResidual.lean` proves the mixed-status residual bound $m^2e/(1-m^2e)$. These prove the general estimate statements and do not replay the Python evaluations for the concrete witnesses.

The Python scripts are independent checks rather than inputs to the Lean proofs: `local_bounds.py` and `verify.py` use directed rational arithmetic, `ordinary.py` uses Arb and Acb balls with different grid parameters from the Lean grid proof, and `scan.py` performs the floating-point parameter searches. To replay all saved certificates from `verification/` with `uv` (`python-flint==0.9.0` and NumPy), run:

```sh
set -o pipefail
uv run --with python-flint==0.9.0 python -B verify.py --integer-check \
  | diff - certificates.txt
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --certify --smaller
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --grid-check | diff - grid-certificates.txt
```

See the [coverage notes](../mathlib/README.md#results) and [mathlib/README.md](../mathlib/README.md#verification-scope) for the full theorem inventory, proof dependencies, and scope of each method.

## Open problems

Several natural questions remain open:

1. **Additive constants.** Determine the optimal additive bounds in $U_o(n)=\tfrac12\log_2 n+\log_2\log_2 n+O(1)$ and $U_t(n)=\tfrac12\log_2 n+\log_2\log_2 n+O(1)$. The gap between our upper-bound constants ($+11$ and $+12$) and the negative constant $-C$ from the expander construction is currently large.
2. **Comparison between the two thresholds.** How close are $U_o(n)$ and $U_t(n)$? In particular, is $U_o(n)-U_t(n)$ bounded, eventually constant, or even equal to $0$ or $-1$ for all sufficiently large $n$?
3. **Arbitrarily many strict valleys at the threshold scale.** For every fixed integer $r\ge 2$, does there exist a connected bipartite (or split) graph of every sufficiently large order $n$ with minimum degree $\tfrac12\log_2 n+\log_2\log_2 n-O_r(1)$ whose ordinary or total domination polynomial has at least $r$ strict valleys? Theorem 8 handles $r=2$ for total domination at even orders.
4. **Minimum witness orders and small $n$.** Determine the least minimum degree forcing unimodality at small orders $n$, and the smallest orders of nonunimodal graphs at prescribed minimum degrees (including smaller ordinary bipartite examples, which were not searched in Section 5.1).
5. **General hitting-set threshold.** Theorem 4 assumes at most $n$ tests on an $n$-element ground set and establishes the explicit cutoff $n\ge 2^{65536}$. Determining the sharp dependence on the number of tests $M$ when $M$ differs significantly from $n$, and reducing the explicit cutoff on $n$, remain open.

## Appendix A. Verification bounds for finite certificates

This appendix collects the explicit enclosure bounds and parameters used by `local_bounds.py`, `ordinary.py`, and the Lean grid formalization for the finite witnesses in Section 5.

### A.1 Directed rational bounds and grouped local limit

In [local_bounds.py](../verification/local_bounds.py), matrix powers and scalar powers are enclosed with directed rounding on a dyadic grid with denominator $2^{96}$. Subtract the lower bounds on the two pure masses and add the upper bound on their intersection to get a residual upper bound.

Conditional on either pure family, the size is a sum of independent terms and fixed contributions. An unconstrained vertex contributes a fair Bernoulli variable. A nonempty bundle of width $s$ has mean $s/(2(1-r_s))$ and variance

$$
 \frac{s}{4(1-r_s)}-\frac{s^2r_s}{4(1-r_s)^2}\le s/4.
$$

A nonempty anchor selection obeys the same formula. Every intersection or residual configuration has at least $C$ fair choices (or $C+1$ in the bipartite version). Thus its largest relative point probability is bounded by the maximum probability of the corresponding fair binomial distribution.

Here is the rational point-probability bound used in [local_bounds.py](../verification/local_bounds.py), in the grouped form stated in Lean. Consider independent integer random variables $Y_j$ with finite supports, nonnegative normalized probability weights $p_j$, means $\mu_j$, and variances $v_j$, centered at their means. Let $F_0$ denote both a set of at least nine fair indices (where every centered value has absolute value $1/2$) and its cardinality. Group the remaining indices by a label $\gamma(j)$: for each group $g$, let $V_g$ be the sum of the variances of the nonfair indices in group $g$, and suppose every centered value in group $g$ lies in an interval of length $w_g$. Reusing $v$ locally for the total variance, each fair index contributes $1/4$ to $v$, so $v\ge 9/4$.

Set $c_0=(F_0-1)/8\ge 1$, and write $R=\sum_j\mathbb E|Y_j-\mu_j|^3/6$ and $T=\sum_j v_j^2/8$. The grouped bounds are

$$
a=\frac{F_0/8+\sum_g V_gw_g}{6},
\qquad
b=\frac{F_0/4+\sum_g V_gw_g^2}{32}.
$$

Here $R\le a$ and $T\le b$: a fair index contributes $1/8$ to the numerator of $a$ and $1/4$ to that of $b$, while a nonfair index in group $g$ contributes at most $w_gv_j/6$ to $R$ and at most $w_g^2v_j/32$ to $T$ (since $v_j\le w_g^2/4$). For $|t|\le\pi$, the third-order Taylor remainder for a centered characteristic function and the second-order remainder for $e^{-v_j t^2/2}$ bound the difference of these two factors by $R_j|t|^3+T_j t^4$. Telescoping the product over the terms leaves all but at most one fair factor in each term; since every retained fair characteristic factor and corresponding Gaussian factor has modulus at most $e^{-t^2/8}$, the difference of the products is at most $e^{-c_0t^2}(R|t|^3+Tt^4)$.

Fourier inversion shows that the point probability multiplied by $\sqrt{2\pi}$ differs from $e^{-(k-\sum_j\mu_j)^2/(2v)}/\sqrt v$ by at most

$$
\frac{a}{2c_0^2}+\frac{3b}{4c_0^2\lfloor\sqrt{c_0}\rfloor}
+\frac{1}{3v(1+9v/2)}.
$$

The first two terms come from the Gaussian integral bound for $c_0\ge 1$, with $R$ and $T$ nonnegative. The last term bounds the Gaussian tail outside $[-\pi,\pi]$ after division by $\sqrt{2\pi}$, for $v>0$, using the half-line tail estimate $e^{-v\pi^2/2}/(v\pi)$.

The rounded form is the interval returned by `density_bounds`. Put $z=(k-\sum_j\mu_j)^2/(2v)$ and $\sigma=\lfloor\sqrt v\,2^{48}\rfloor$, and let $E_{19}(-z)$ and $E_{18}(-z)$ be the degree-$19$ and degree-$18$ Taylor polynomials of $e^{-z}$. Then $\sqrt{2\pi}$ times the point probability lies between $\max(0,E_{19}(-z))\cdot 2^{48}/(\sigma+1)$ minus the grouped error (truncated below at $0$) and $E_{18}(-z)\cdot 2^{48}/\sigma$ plus the grouped error. In [local_bounds.py](../verification/local_bounds.py), these steps use exact `Fraction` arithmetic and integer square roots.

For the valley comparison, sum the two pure lower bounds at each outer index and subtract an upper bound on their intersection coefficient. At the middle index, sum the two pure upper bounds and the upper bound on the residual coefficient.

### A.2 Mixed-status residual and Bernstein window bounds

The larger examples verified by `verify.py` compare the masses of three equal-width windows by Bernstein's inequality (Boucheron, Lugosi and Massart 2013, Corollary 2.11, p. 38). For these, the mixed status bound uses $2\binom{m}{2j}$ arrangements with $j$ transitions of each type. Each such status contributes at most $e^j$ relative to the larger pure mass. Thus the residual is at most $m^2e/(1-m^2e)$ when $m^2e<1$. Every residual status is nonconstant. Some nonconstant statuses are already in a pure family, which only enlarges this upper bound.

In Lean, `CyclicResidual.lean` proves the mixed-status bound for the normalized entries. The numbers of upward and downward transitions on a cycle are equal. A mixed word has at least one downward transition. A word with $j$ transitions of each type is determined by its transition set and its value at position $0$. Hence there are at most $2\binom{m}{2j}$ such words. For $j\ge 1$, $2\binom{m}{2j}e^j\le(m^2e)^j$. In the normalized matrix, each downward entry is at most $e$ and each other entry is at most $1$. So each word with $j$ downward transitions has weight at most $e^j$. Summing over $j\ge 1$ gives the geometric bound $m^2e/(1-m^2e)$ when $m^2e<1$.

The window certificate uses the one-sided Bernstein bound (Boucheron, Lugosi and Massart 2013, Corollary 2.11, p. 38) $e^{-u^2/[2(V+wu/3)]}$ for distance $u$, variance sum $V$, and centered term magnitudes at most $w$. The bound follows by expanding the moment generating function of each centered term and using $j!\ge 2\cdot 3^{j-2}$ for $j\ge 2$. Multiply the bounds and apply Markov's inequality at parameter $u/(V+wu/3)$. The program bounds $e^{-z}$ from above by the rational $(1+z/32)^{-32}$.

In Lean, `Bernstein.lean` proves this one-sided bound for independent centered finite variables with nonnegative normalized weights, term magnitudes at most $w$, and $V>0$. It also proves $e^{-z}\le(1+z/32)^{-32}$ for $z\ge 0$. It gives the corresponding two-sided rational bound with a factor of $2$. The factorial step is stated there as $2\cdot 3^n\le(n+2)!$.

### A.3 Roots-of-unity Fourier grids and Lean ball evaluation

For the coefficient calculation in `ordinary.py`, normalize the polynomial by the count of the pure family with all singletons selected. This divisor is $2^{C+mbq}$ for split graphs, with an additional factor $2(2^d-1)$ for the bipartite graphs. For ordinary bipartite graphs, apply the coefficient calculation to $R(x)$ first, then subtract the explicit correction and bound the coefficient of $E(x)$. Denote the normalized polynomial before corrections by $P(x)=\sum_k p_k x^k$. Let $s=\lfloor\sqrt n\rfloor+1$, $N=32s+1$, $\tau=1/s$, and $\zeta=e^{2\pi i/N}$. The roots-of-unity average of $P(\zeta^j)\zeta^{-jk}$ equals the sum of $p_\ell$ over $\ell\equiv k\pmod N$. The coefficients are nonnegative. The excess over $p_k$ is bounded by the tails with $\ell\ge k+N$ and $\ell\le k-N$, evaluated at two positive arguments. This gives the bound

$$
 P(e^\tau)e^{-(k+N)\tau}+P(e^{-\tau})e^{(k-N)\tau}.
$$

Evaluate the root at $1$ and the conjugate pairs with smallest angles. If $\theta_0$ is the smallest absolute angle omitted, the error in the average from all omitted terms is at most

$$
 P(1)e^{-C\theta_0^2/16}+2^{mp-C/2}.
$$

Fixing the variable selection gives a factor $((1+z)/2)^{C-h}$ relative to its weight at $1$, up to factors of unit modulus, where $h$ counts forced clauses. When $h\le C/2$, use $|\cos(\theta/2)|\le e^{-\theta^2/8}$ for $|\theta|\le\pi$. When $h>C/2$, each variable selection permits at most $2^{C/2}$ clause selections. The total number of such selections is thus at most $2^{m(p+bq)+C/2}$. Divide by $2^{C+mbq}$ to get the second term. For total domination every clause is free, so the second term is unnecessary. The additional factors for the bipartite polynomials have modulus at most their values at $1$. For the normalized relaxed polynomial the second term may increase by a factor of at most two.

**Second certificate calculation.** Keep the same $N$ and take $t=1+\lceil 6N/\lfloor\sqrt C\rfloor\rceil$ for the examples in the tables. Keep frequency $j$ for $0\le j<N$ if $j<t$ or $N-j<t$. For every omitted frequency,

$$
 \frac{|1+\zeta^j|}{2}=\left|\cos\frac{\pi j}{N}\right|\le u=1-2(t/N)^2.
$$

Apply $\cos x\le 1-2x^2/\pi^2$ for $0\le x\le\pi$ at $x=\pi\min(j,N-j)/N$. The omitted terms contribute at most $P(1)u^C$ for total domination. For ordinary domination the bound is $P(1)u^{C/2}+2^{mp-C/2}$. Multiply the second term by two for the relaxed bipartite polynomial. For $r=1+1/s$ and $v=1-1/s$ the alias error is at most

$$
 P(r)/r^{k+N}+P(v)/v^{\max(0,k-N)}.
$$

For ordinary bipartite graphs, bound the entire discarded proper-anchor count by $2^d$ and the uncovered count by $m(p+bq)2^{-2\min(p,q)}D_s(1)$ before normalization. The program checks all 28 cases with these bounds. See [the output](../verification/grid-certificates.txt).

**Lean evaluation.** For the 22 coefficient comparisons that use the grid in Lean, take $N=8(\lfloor\sqrt n\rfloor+1)+1$ and keep the same rule for the first omitted index $t$. Put $T=\lfloor\sqrt n/4\rfloor+1$. Use $r=((T+1)/T)^2$ and $v=1/r$. Divide by $2^{mq(2p+b)}$ in all four families, retaining the anchor factors in the numerator. These choices change the error bounds, so Lean checks the final inequalities again.

In the Lean definitions, each complex enclosure has integer center coordinates and an integer radius in units of $2^{-160}$. Starting with a linear approximation to $\exp(i\pi/(N2^{80}))$ with an explicit remainder bound, 80 squarings enclose $\exp(i\pi/N)$. Its even powers give the grid. Lean bounds the rounding errors in the matrix powers, the omitted frequencies, the alias terms and the graph corrections. For the two additional window comparisons, multiply the polynomial by $1+x+\cdots+x^{w-1}$. Its coefficient at $k$ sums the original coefficients from $k+1-w$ through $k$. This verifies the bounds on all six interval masses in [certificates.txt](../verification/certificates.txt). The degree-five example has order $4664621$ and $w=4039$. Relative to the larger pure family, each outer mass is at least $0.379403$ and the middle mass is at most $0.377044$. For degree ten the order is $1008246932$ and $w=61117$. The corresponding bounds are $0.380274$ and $0.380140$.

## References

- Saeid Alikhani and Yee-Hock Peng (2014). “Introduction to Domination Polynomial of a Graph.” *Ars Combinatoria, 114: 257–266*. [https://arxiv.org/abs/0905.2251](https://arxiv.org/abs/0905.2251).
- Saeid Alikhani and Nasrin Jafari (2016). “On the Roots of Total Domination Polynomial of Graphs.” arXiv:1605.02222 [math.CO]. [DOI](https://doi.org/10.48550/arXiv.1605.02222).
- Saeid Alikhani and Somayeh Jahari (2017). “Some Families of Graphs Whose Domination Polynomials Are Unimodal.” *Iranian Journal of Mathematical Sciences and Informatics, 12 (1): 69–80*. [DOI](https://doi.org/10.7508/ijmsi.2017.01.006).
- Saeid Alikhani and Nasrin Jafari (2019). “On the Roots of Total Domination Polynomial of Graphs, II.” *Facta Universitatis, Series: Mathematics and Informatics, 34 (4): 659–669*. [DOI](https://doi.org/10.22190/FUMI1904659A).
- Saeid Alikhani and Nasrin Jafari (2025). “More on Total Domination Polynomial and $D_t$-Equivalence Classes of Some Graphs.” *Journal of Algebraic Systems, 13 (2): 77–94*. [DOI](https://doi.org/10.22044/JAS.2023.13024.1713).
- Anonymous (2026). “How Many Peaks Can a Bounded-Degree Domination Polynomial Have?” Zenodo preprint, version 0.1.0-candidate. [DOI](https://doi.org/10.5281/zenodo.24733204).
- Anonymous (2026). “Domination polynomials with many peaks: counterexamples to the Alikhani–Peng conjecture and the minimum-degree scale for a central mode.” Evidence Press, version 0.1.0-candidate (unrefereed). [DOI](https://doi.org/10.5281/zenodo.24511988).
- Iain Beaton and Jason I. Brown (2022). “On the Unimodality of Domination Polynomials.” *Graphs and Combinatorics, 38 (3): 90*. [DOI](https://doi.org/10.1007/s00373-022-02487-x).
- Iain Beaton and Sam Schoonhoven (2024). “On the Unimodality of Nearly Well-Dominated Trees.” arXiv:2411.02288 [math.CO]. [DOI](https://doi.org/10.48550/arXiv.2411.02288).
- Arnab Bhattacharyya and Jeff Kahn (2013). “A Bipartite Graph with Non-Unimodal Independent Set Sequence.” *The Electronic Journal of Combinatorics, 20 (4): P11*. [DOI](https://doi.org/10.37236/3034).
- Stéphane Boucheron, Gábor Lugosi, and Pascal Massart (2013). *Concentration Inequalities: A Nonasymptotic Theory of Independence*. Oxford University Press. [DOI](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001).
- Amanda Burcroff and Grace O'Brien (2023). “Unimodality and Monotonic Portions of Certain Domination Polynomials.” *Discrete Mathematics, 346 (9): 113508*. [DOI](https://doi.org/10.1016/j.disc.2023.113508).
- Alina Du, Steven Heilman, and Greta Panova (2026). “Trees and Graphs with Non Log-Concave Dominating Set Sequence via AI Tools.” arXiv:2605.02193v1 [math.CO]. [DOI](https://doi.org/10.48550/arXiv.2605.02193).
- David Galvin and Yufei Zhang (2024). “The Domination Polynomial of Powers of Paths and Cycles.” arXiv:2408.12731 [math.CO]. [DOI](https://doi.org/10.48550/arXiv.2408.12731).
- T. E. Harris (1960). “A lower bound for the critical probability in a certain percolation process.” *Proceedings of the Cambridge Philosophical Society, 56 (1): 13–20*. [DOI](https://doi.org/10.1017/S0305004100034241).
- A. R. Latheeshkumar (2017). *Total Domination Polynomials: A New Approach.* PhD thesis, University of Calicut. [https://hdl.handle.net/20.500.12818/1938](https://hdl.handle.net/20.500.12818/1938).
- Andrew MacKenzie (2026). “Counterexamples to the Unimodality of Total Domination Polynomials.” Preprint, version v2. [DOI](https://doi.org/10.5281/zenodo.24880133).
- Mohamed Omar (2026). “New Perspectives on the Unimodality of Domination Polynomials.” arXiv:2601.14494v1 [math.CO]. [DOI](https://doi.org/10.48550/arXiv.2601.14494).
- Scott Schubr (2026). “Arbitrarily Many Peaks in Total and Connected Domination Polynomials.” Luminary Research Archive LO-2026-0279, edition 1. [DOI](https://doi.org/10.5281/zenodo.24669159).
- Steven J. Silverman (2026). “Domination Polynomials Need Not Be Unimodal.” Zenodo preprint, version v1. [DOI](https://doi.org/10.5281/zenodo.21587252).
- Shengtong Zhang (2021). “Domination Polynomial Is Unimodal for Large Graphs with a Universal Vertex.” arXiv:2111.00641v2 [math.CO]. [DOI](https://doi.org/10.48550/arXiv.2111.00641).
