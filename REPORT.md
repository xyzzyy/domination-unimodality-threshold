# Minimum degree for unimodal total domination polynomials

Let $U(n)$ be the least integer $d$ such that every graph of order $n$ and minimum degree at least $d$ has a unimodal total domination polynomial. Then

$$
\boxed{\displaystyle U(n)=\tfrac12\log_2 n+\log_2\log_2 n+O(1).}
$$

For every sufficiently large order, connected bipartite and connected split graphs attain the lower bound up to a constant. The upper bound holds for all graphs. In particular, for all sufficiently large $n$, minimum degree at least

$$
\left\lceil\tfrac12\log_2 n+\log_2\log_2 n+12\right\rceil
$$

suffices for unimodality. See [Theorem C of the v2 paper](https://doi.org/10.5281/zenodo.24519567) for the different requirement that the mode occur at $\lceil n/2\rceil$. For that requirement, the threshold is $\log_2 n+\log_2\log_2 n+O(1)$.

Write $a_k$ for the number of total dominating sets of size $k$. A strict valley consists of indices $i<j<k$ with $a_j<\min(a_i,a_k)$. The proofs below use the fact that total dominating sets are exactly the sets that meet all open neighborhoods.

## Lower bound for every sufficiently large order

Use a bipartite block graph $J$ with $m$ indices on each side. An edge in $J$ will impose a constraint between the two blocks. Fix $\epsilon=1/256$ and a positive integer $D$ with $D\epsilon^2>2\ln 2$. For every sufficiently large $m$, there is a $J$ with the following properties.

- Its adjacency matrix is symmetric, so interchange of the two sides is an automorphism.
- Its degrees lie between $1$ and $2D$, inclusive.
- Every pair of subsets, one on each side and each of size at least $\epsilon m$, has an edge between them.

To get $J$, take the union of $D$ independent uniform perfect matchings and their transposes. For subsets of sizes $s,t\ge\epsilon m$, one matching avoids the pair with probability at most $(1-t/m)^s\le e^{-\epsilon^2m}$. There are at most $4^m$ pairs. The union bound gives positive probability that every pair has an edge. This also specifies a finite construction. For example, choose the first successful tuple of matchings in lexicographic order.

Fix a large integer $d$. Put $a=\lfloor d/3\rfloor$ and $b=d-a$. A left block contains $q_A$ disjoint bundles of $a$ variable vertices. Right block $j$ contains $q_j$ bundles of $b$ variable vertices. For each edge $ij$ of $J$ and each pair of bundles in the two blocks, add one clause vertex. Give it exactly the union of that pair as its neighborhood. A block is *good* if every bundle in it has a selected vertex. Otherwise the block is *bad*. A choice of variable vertices meets all clauses if and only if the bad blocks form an independent set of $J$.

Two graph versions realize this condition.

- **Split graph.** Put all variable vertices in one clique. Keep the clauses independent. A perfect matching of $J$ supplies two disjoint clause neighborhoods when $m\ge2$. Thus any variable selection that meets all clauses contains at least two vertices. These vertices dominate the clique, and the clause choices are free. Extra clique vertices with no clause neighbors are also free.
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

There is a fixed $C_0>0$ such that, for every sufficiently large $d$, each unpadded graph has at most $C_0 m2^d$ vertices. In fact its order is $\Theta(m2^d)$. It has between $m$ and $2Dm$ edges in $J$, and each edge gives $\Theta(2^a2^b)$ clauses. The number of variable vertices is $O(m(a2^a+b2^b))=o(m2^d)$.

For a sufficiently large target order $n$, write $L=\log_2 n$ and take

$$
 d=\left\lfloor\tfrac12 L+\log_2 L-C_1\right\rfloor,
 \qquad m=\left\lfloor\frac{n}{C_0 2^d}\right\rfloor.
$$

Pad the graph with free vertices to reach order $n$. Here $m\to\infty$. Also $\Delta^2/n$ is at least a fixed positive constant times $nd^2/4^d$, which is at least a fixed positive constant times $4^{C_1}$ for large $n$. Choose the fixed constant $C_1$ sufficiently large. Use three integer windows of equal width with radius $\lfloor\Delta/8\rfloor$. Center them at the nearest integers to $\mu_R$, $(\mu_R+\mu_L)/2$, and $\mu_L$. The windows are disjoint. Chebyshev's inequality gives a bound of $1/16$ on the probability of missing the corresponding outer window, for every conditional status in either family. The same bound applies to the probability of reaching the middle window from either family. Each outer window thus contains more total dominating sets than the middle window, for all sufficiently large $n$. Since the windows have equal size, the maximum coefficient in each outer window exceeds the minimum coefficient in the middle window. This gives the strict valley.

For a family without padding, take $m=\lceil K2^d/d^2\rceil$ for a sufficiently large fixed $K$. Its order is $\Theta(4^d/d^2)$, and the same argument applies. The order-dependent lower bound is the result with padding.

## Upper bound for unimodality

The argument applies to sets that meet each member of any list of at most $n$ subsets of an $n$-element ground set. In the graph application the list consists of the open neighborhoods. Suppose all members of the list have size at least

$$
 \ell=\left\lceil\tfrac12\log_2 n+\log_2\log_2 n+12\right\rceil.
$$

Call a set *valid* if it meets the list. For a valid set $S$, let $B(S)$ count the selected elements whose individual deletion makes $S$ invalid. Let $C(S)$ count unordered pairs of individually deletable elements whose simultaneous deletion makes $S$ invalid. Each element counted in $B$ has a witness with exactly one selected element. Each pair counted in $C$ has a witness with exactly two selected elements. A witness cannot certify two different elements or pairs of the same type.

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

Product-measure association gives $\Pr_p(|S\cap e|\le r\mid S\text{ valid})\le \Pr_p(|S\cap e|\le r)$ for each list member $e$. This is the increasing-decreasing form of Harris's inequality. It follows by induction on the independent coordinates. In the induction step, the conditional means of an increasing and a decreasing function vary in opposite directions with the last coordinate, so their covariance is nonpositive.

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
 \mathbb E[\mathbf 1_{\rm valid}B^2\mid |S|=r]\ge\tfrac12F_k E_k[B_s^2].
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

The long witnesses give $o(n)$ in the second moment. In product sampling with $p=p_0\ge1/2$, Harris's inequality and the union bound give conditional probability at most $n(M+1)2^{-M}$ that any member of size greater than $M$ has at most one selected element. The unconditioned probability of size exactly $k$ is $\Omega(n^{-1/2})$. For this last fact, $k$ is a binomial mode, and Chebyshev's inequality puts at least $3/4$ of the mass on $O(\sqrt n)$ consecutive ranks. Dividing by the rank probability and using $H(p_0)/F_k\le4$ bounds the corresponding event probability on the valid $k$-sets by $O(\sqrt n\,n(M+1)2^{-M})$. If this event fails, $B=B_s$. Otherwise $B^2\le n^2$. It follows uniformly for the ranks considered that $E_k B^2\le n/16+o(n)\le n/8$ for sufficiently large $n$.

### Rule out a strict valley

Write $b_k=E_k B$. If we grow a uniform valid $k$-set by one uniform unused element, its $B$ cannot increase. The resulting valid $(k+1)$-sets have probability proportional to $k+1-B$, the count of valid predecessors. Hence

$$
 b_{k+1}-b_k\le\frac{\operatorname{Var}_{k+1}(B)}{k+1-b_{k+1}}<1
$$

for consecutive ranks in the range above, by the second moment bound. Counting the same additions gives $a_{k+1}(k+1-b_{k+1})=(n-k)a_k$. Thus the sign of $a_{k+1}-a_k$ is the sign of $b_{k+1}-(2k+1-n)$. In the middle range the latter quantity strictly decreases with $k$, since the subtracted term increases by $2$. The sign cannot go from negative to positive there.

Below $\lceil n/2\rceil$, upward closure gives $a_{k+1}\ge a_k$. From $k\ge\lceil3n/4\rceil$ the sequence is nonincreasing. For the last claim, a uniform $k$-set misses a tested set of size $s$ with probability at most $4^{-s}$. A missed set permits at most $s$ one-element repairs. The union bound for misses and repairs gives $a_k\ge\binom nk(1-\sum_e4^{-|e|})$ and at most $\binom nk\sum_e|e|4^{-|e|}$ one-element repairs in all. Since $\sum_e(|e|+1)4^{-|e|}\le n(\ell+1)4^{-\ell}=o(1)$, the repair count is at most $a_k$. Counting all valid additions gives $(k+1)a_{k+1}\le(n-k+1)a_k\le(k+1)a_k$. This finishes the upper bound. Graphs with isolated vertices have the zero polynomial and do not affect the result.

## Exact finite witnesses

A simpler cyclic block graph gives smaller finite certificates. Use $m$ blocks on each side, $p$ singleton bundles in every left block, and $q$ bundles of width $b$ in every right block. Join right block $i$ to left blocks $i$ and $i+1$ modulo $m$. Use the split and bipartite realizations above, with $d=b+1$ and no extra padding. There are $C=2mpq$ clauses. The split order is $C+m(p+bq)$, and the bipartite order is larger by $b+2$.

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

Divide this by $\max(1,v)$. Its $m$-th power has trace equal to the total mass divided by the larger pure mass. The two relative pure masses are $(1/\max(1,v))^m$ and $(v/\max(1,v))^m$. The relative intersection mass is $(e/\max(1,v))^m$. Matrix powers and scalar powers are enclosed with directed rounding on a dyadic grid with denominator $2^{96}$. Subtract the lower bounds on the two pure masses and add the upper bound on their intersection to get a residual upper bound.

Conditional on either pure family, the size is a sum of independent terms and fixed contributions. An unconstrained vertex contributes a fair Bernoulli variable. A nonempty bundle of width $s$ has mean $s/(2(1-r_s))$ and variance

$$
 \frac{s}{4(1-r_s)}-\frac{s^2r_s}{4(1-r_s)^2}\le s/4.
$$

A nonempty anchor selection obeys the same formula. Every intersection or residual configuration has at least $C$ fair choices (or $C+1$ in the bipartite version). Thus its largest relative point probability is bounded by the maximum probability of the corresponding fair binomial distribution.

Here is the rational point-probability bound used in [local_bounds.py](local_bounds.py). Suppose the independent integer terms $Y_j$ have means $\mu_j$, variances $v_j$, and range lengths $w_j$. There are at least nine fair Bernoulli terms. Let $F_0$ be their number. Set $v=\sum_j v_j$, $c_0=(F_0-1)/8$, $R=\sum_j\mathbb E|Y_j-\mu_j|^3/6$, and $T=\sum_jv_j^2/8$. Bound $R$ by using $w_j v_j/6$ for a nonfair term and $v_j/12$ for a fair term. Bound $T$ by $\sum_jw_j^2v_j/32$, since $v_j\le w_j^2/4$. For $|t|\le\pi$, the third-order Taylor remainder for a centered characteristic function and the second-order remainder for $e^{-v_j t^2/2}$ bound the difference of these two factors by $R_j|t|^3+T_j t^4$. Telescope the product over the terms. Every product retains at least $F_0-1$ fair Bernoulli or corresponding Gaussian factors, each with modulus at most $e^{-t^2/8}$. The difference of the products is therefore at most $e^{-c_0t^2}(R|t|^3+Tt^4)$.

Fourier inversion shows that the point probability multiplied by $\sqrt{2\pi}$ differs from $e^{-(k-\sum_j\mu_j)^2/(2v)}/\sqrt v$ by at most

$$
 \frac{R}{2c_0^2}+\frac{3T}{4c_0^2\lfloor\sqrt{c_0}\rfloor}
 +\frac{1}{3v(1+9v/2)}.
$$

For the integral error, extend the polynomial times $e^{-c_0t^2}$ to the whole positive axis and use $\sqrt{2\pi}/\pi<1$ and $\sqrt\pi<2$. For the Gaussian tail beyond $\pi$, use $\int_\pi^\infty e^{-vt^2/2}\,dt\le e^{-v\pi^2/2}/(v\pi)$. The program encloses $1/\sqrt v$ by integer square roots of scaled rationals. It encloses $e^{-z}$ by its even and odd Taylor sums. The sign of the Taylor remainder gives the enclosure for every $z\ge0$. These bounds use no floating-point operations.

For the valley comparison, sum the two pure lower bounds at each outer index and subtract an upper bound on their intersection coefficient. At the middle index, sum the two pure upper bounds and the upper bound on the residual coefficient. The table gives the verified indices. The program also verifies larger examples with a separate method that compares the masses of three equal-width windows by Bernstein's inequality. For these, the mixed status bound uses $2\binom{m}{2j}$ arrangements with $j$ transitions of each type. Each such status contributes at most $e^j$ relative to the larger pure mass. Thus the residual is at most $m^2e/(1-m^2e)$ when $m^2e<1$. Every residual status is nonconstant. Some nonconstant statuses are already in a pure family, which only enlarges this upper bound.

The window certificate uses the one-sided Bernstein bound $e^{-u^2/[2(V+wu/3)]}$ for distance $u$, variance sum $V$, and centered term magnitudes at most $w$. The bound follows by expanding the moment generating function of each centered term and using $j!\ge2\cdot3^{j-2}$ for $j\ge2$. Multiply the bounds and apply Markov's inequality at parameter $u/(V+wu/3)$. The program bounds $e^{-z}$ from above by the rational $(1+z/32)^{-32}$.

Run from this directory with Python and `python-flint` 0.9.0.

```sh
python3 -B verify.py --integer-check
python3 -B scan.py
```

The recorded replay is in [certificates.txt](certificates.txt). The full integer polynomial is computed only on the small graphs used to check the formulas. The larger graph checks compare directed rational bounds on selected coefficients or window masses. The optional integer check compares explicit FLINT integer bounds at the three split indices for minimum degree 3.

## Graph operations

**Independent blow-up.** Put $Y_t=(1+x)^t-1$. Replacing every vertex by $t$ independent twins gives

$$
 D_t(G[E_t],x)=D_t(G,Y_t),\qquad \delta(G[E_t])=t\,\delta(G).
$$

A vertex in a fiber has a selected neighbor exactly when the projection of the selection meets the open neighborhood of that fiber's base vertex. Each occupied fiber gives the factor $Y_t$. This proves the identity, including graphs with isolated vertices. A strict valley need not survive. For example, the split graph of order $196800$ has a strict valley. Its $10$-fold independent blow-up has order $1968000$ and minimum degree $30$, so Theorem C makes its polynomial unimodal. In general, a nonunimodal blow-up of order $N$ must satisfy $t\delta(G)\le\tfrac12\log_2 N+\log_2\log_2 N+O(1)$ by the upper bound above.

The lower construction also gives a positive result for independent blow-ups. Choose $a=t$, $b=2t$, and form the bipartite graph from the block construction as a $t$-fold blow-up. Before blowing up, use respective bundle widths $1$ and $2$, one vertex per clause, three anchors, and one dummy. After blowing up, the block weights are exactly those in the proof with $a=t$ and $b=2t$, and the free clause and dummy count is multiplied by $t$. The anchor choice is nonempty among $3t$ vertices. All the count and mean comparisons still hold. The order is $\Theta(t m2^{3t})$ and the mean separation is $\Theta(mt)$. Take $m=\lceil K2^{3t}/t\rceil$ with sufficiently large fixed $K$. The resulting blow-ups are nonunimodal, have minimum degree $3t$, and have order $\Theta(4^{3t})$. In particular $t$ can grow proportionally to the logarithm of the final order.

**Clique blow-up.** Write $I(P)$ for the isolated vertices of $G[P]$. A projection $P$ must ordinarily dominate $G$. A selected fiber whose vertex lies in $I(P)$ must have at least two chosen vertices. All other selected fibers need only be nonempty. Hence

$$
 D_t(G[K_t],x)=\sum_{P\text{ ordinarily dominates }G}
      Y_t^{|P|-|I(P)|}(Y_t-tx)^{|I(P)|},
 \qquad \delta(G[K_t])=t\delta(G)+t-1.
$$

The isolate factor explains why the independent composition formula does not give the clique polynomial. For example, take $G=K_2$, $t=2$. The independent blow-up has polynomial $4x^2+4x^3+x^4$, and the clique blow-up has $6x^2+4x^3+x^4$. A related clique calculation for a complete base is in [Alikhani and Jafari, *On the roots of total domination polynomial of graphs, II*](https://arxiv.org/abs/1910.05776).

**Prism.** If $H$ is bipartite, the two sides of $K_2\square H$ each project bijectively onto $V(H)$. Under these projections the neighbors of a prism vertex map to its base vertex and the base neighbors. Thus selections on each side must ordinarily dominate $H$, independently, and

$$
 D_t(K_2\square H,x)=D(H,x)^2,\qquad \delta(K_2\square H)=\delta(H)+1.
$$

See the attribution to Latheeshkumar and the many-valley application in [Section 8 of the v2 paper](../../alikhani_jafari_disproof/release/paper/main.typ). The ordinary-domination construction of Evidence Press has two asymptotically equal families, negligible residual mass, and variances small compared with the squared gap of the means. On taking the square, the two like-phase sums and the cross-phase sum concentrate around three separated means, with relative masses $1/4,1/2,1/4$. The same window comparison then transfers its logarithmic minimum degree to total domination, with $\delta/\log_2 n\to1/2$. The direct construction in this report gives the additional $\log_2\log_2 n$ term and applies at every sufficiently large order. [Evidence Press, Theorem 1.4 and Section 7](https://raw.githubusercontent.com/ipitchford/domination-polynomial-unimodality-counterexamples/main/manuscript.tex).

**Complete bipartite graphs.** A total dominating set meets both sides, so the polynomial for $K_{r,s}$ is $Y_r Y_s$. Both factors have log-concave coefficients and contiguous support. The convolution of such sequences is log-concave, so this family gives no strict valleys.

The block constraints use the two-family mechanism from [Bhattacharyya and Kahn](https://arxiv.org/abs/1301.1752). The new ingredients here are the different bundle widths, the balancing argument on a block graph whose sides can be interchanged, and the bound on the second moment of essential elements. The asymptotic proofs above are written proofs. The files do not contain a proof-assistant formalization.
