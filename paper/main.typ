#set document(title: "Minimum degree for unimodal domination and total domination polynomials", author: "Andrew MacKenzie")
#set page(paper: "us-letter", margin: (x: 1.0in, top: 0.77in, bottom: 0.77in), numbering: "1")
#set text(font: "New Computer Modern", size: 10.8pt, lang: "en")
#show math.equation: set text(font: "New Computer Modern Math")
#set par(justify: true, leading: 0.65em, spacing: 0.65em, first-line-indent: 1.5em)
#set heading(numbering: (..nums) => numbering("1.1", ..nums))
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 2): set text(size: 11pt)
#show figure.caption: set text(size: 10pt)
#show figure.where(kind: table): set block(below: 1.1em)
#show table: set par(justify: false)
#show raw.where(block: true): set text(size: 8.6pt)
#set table(stroke: none, inset: (x: 4pt, y: 5pt))
#let result(number, title, body) = block(width: 100%, breakable: false, above: 0.95em, below: 0.95em)[
  *Theorem #number (#title).* #emph(body)
]
#let lemma(number, title, body) = block(width: 100%, breakable: false, above: 0.95em, below: 0.95em)[
  #set enum(numbering: "(i)")
  *Lemma #number (#title).* #emph(body)
]
#let qed = [#h(1fr)$square.stroked$]
#let proof(body) = block(width: 100%, above: 0.75em, below: 0.95em)[
  #emph[Proof.] #body #qed
]

#align(center)[
  #text(16pt, weight: "bold")[Minimum Degree for Unimodal Domination\ and Total Domination Polynomials]
  #v(0.5em)
  #text(11pt)[Andrew MacKenzie] \
  #text(9pt)[#link("mailto:andrew@xyzzyy.dev")[andrew\@xyzzyy.dev] #h(1em) #link("https://orcid.org/0009-0001-3913-4693")[ORCID: 0009-0001-3913-4693]] \
  #text(9pt)[December 2026]
]
#v(1.0em)
#block(inset: (x: 2.2em))[
  #align(center)[*Abstract*]
  #v(0.35em)
  #set par(first-line-indent: (amount: 1.5em, all: true))
  For both ordinary and total domination, the least minimum degree that
  forces unimodality on all graphs of order $n$ is
  $1 / 2 log_2 n + log_2 log_2 n + O\(1\)$. This leading coefficient is
  half that of the central-mode threshold
  $log_2 n + log_2 log_2 n + O\(1\)$ for total domination. The upper
  bound applies to the hitting-set polynomial counting subsets that meet
  each of at most $n$ prescribed subsets of an $n$-element ground set.
  For every sufficiently large order, connected split and connected
  bipartite graphs give matching lower bounds up to an additive constant.
  At every sufficiently large even order, a connected bipartite prism at
  this degree scale has two separated strict valleys in its total domination
  polynomial. Exact coefficient bounds also certify finite
  counterexamples at minimum degrees $3, 5, 10$, and $12$; the smallest
  certified examples have orders 167,280 (split) and 167,284 (bipartite)
  for total domination and 169,740 (split) and 196,804 (bipartite) for
  ordinary domination. The main threshold theorems, graph constructions,
  and finite certificates are formalized in Lean 4 with Mathlib.
]

#v(1.5em)
= Introduction
<introduction>
Let $G$ be a simple graph of order $n$. An #emph[ordinary dominating set]
of $G$ is a vertex subset that meets every closed neighborhood $N[v]$,
and a #emph[total dominating set] is a vertex subset that meets every
open neighborhood $N(v)$. The ordinary domination polynomial $D(G, x)$
and the total domination polynomial $D_t\(G, x\)$ count these sets by
size: if $d_k$ (respectively $d_(t,k)$) is the number of ordinary
(respectively total) dominating sets of cardinality $k$, then
$D(G, x) = sum_(k=0)^n d_k x^k$ and
$D_t\(G, x\) = sum_(k=0)^n d_(t,k) x^k$.

A finite sequence $(a_k)_(k=0)^n$ is #emph[unimodal] if there is a
#emph[mode] $m$ such that
$a_0 <= a_1 <= dots.c <= a_m >= a_(m+1) >= dots.c >= a_n$. A
#emph[strict valley] consists of indices $i < j < k$ with
$a_j < min(a_i, a_k)$. More generally, $r$ #emph[separated strict valleys]
consist of indices $i_0 < j_1 < i_1 < dots.c < j_r < i_r$ with
$a_(j_h) < min(a_(i_(h-1)), a_(i_h))$ for every $1 <= h <= r$. A
sequence is unimodal if and only if it has no strict valley.

Let $U_o\(n\)$ and $U_t\(n\)$ be the least nonnegative integers $d$ such
that every graph of order $n$ and minimum degree at least $d$ has a
unimodal ordinary or total domination polynomial, respectively. Earlier
minimum-degree guarantees forced not only unimodality but also a central
mode at $ceil(n\/2)$. For total domination, requiring a central mode
raises the sharp threshold to $log_2 n + log_2 log_2 n + O(1)$ (Theorem C
of @paper1). Dropping the central-mode requirement cuts the leading
coefficient in half.

#result[1][Degree thresholds][As $n$ tends to infinity, both thresholds equal

$ 1 / 2 log_2 n + log_2 log_2 n + O\(1\). $]

For all sufficiently large $n$, the upper bound for $U_t\(n\)$ is
$ceil(1 / 2 log_2 n + log_2 log_2 n + 12)$, and the bound for $U_o\(n\)$
uses $11$ in place of $12$ because every closed neighborhood contains
its center. The upper bound is deduced from a general result for
hitting-set polynomials (Theorem 4), which holds explicitly for all
$n >= 2^(65536)$ in our Lean formalization. Matching lower bounds are
given by connected split and connected bipartite graphs at every
sufficiently large order (Theorem 2).

== Related work
<related-work>
Arocha and Llano @arocha-llano2000 introduced the dominating polynomial
with reversed coefficients. Alikhani and Peng @alikhani-peng2014
introduced the present convention $D(G, x)$ and conjectured that its
coefficient sequence is unimodal. Alikhani and Jafari
stated the corresponding unimodality conjecture for total domination
polynomials @alikhani-jafari2016 (Conjecture 2.9) and studied their
roots @alikhani-jafari2016 @alikhani-jafari. Alikhani and Jahari @alikhani-jahari2017 proved unimodality for several
graph families. Burcroff and O’Brien @burcroff-obrien2023 proved it for
spiders with at most 400 legs and for lollipop graphs. Other cases include
large graphs with a universal vertex @zhang2021universal, powers of paths
and cycles @galvin-zhang2024powers, and nearly well-dominated trees
@beaton-schoonhoven2024. Du, Heilman and
Panova @du-heilman-panova2026 constructed trees whose domination sequences fail log-concavity. Such a failure alone does not imply a strict valley.

On the minimum-degree side, Beaton and Brown @beaton-brown2022 (Theorem
3.2) proved that $delta\(G\) >= 2 log_2 n$ forces unimodality of the
ordinary domination polynomial with a mode at $ceil(n\/2)$. Omar
@omar2026 (Proposition 13) strengthened their coefficient-ratio method
for $n >= 4$ to $delta\(G\) >= log_2\(n\(n + 2\)\) - 2$, with the same
central mode. For total domination, Alikhani and Jafari
@alikhani-jafari2025total (Theorem 3.11) proved that
$delta\(G\) >= 2 log_2 n + 1$ forces unimodality with a mode at
$ceil(n\/2)$.

Counterexamples now exist for both polynomials. Ordinary domination
counterexamples appear in Silverman @silverman2026domination and in the
anonymous Evidence Press preprint @evidence-press. Examples with many
peaks appear in the Evidence Press preprint @evidence-press, in Schubr
@schubr2026manytotal (for total domination at fixed minimum degree $2$),
and in the anonymous bounded-degree preprint @anonymous2026bounded (for
ordinary domination at bounded maximum degree). For total domination,
MacKenzie @paper1 gives connected bipartite counterexamples and, in
Theorem C, the sharp central-mode threshold
$log_2 n + log_2 log_2 n + O\(1\)$. The anonymous Evidence Press
preprint @evidence-press also establishes the central-mode degree scale
for ordinary domination (Theorem 1.4(ii)–(iii) and Sections 8–9) and
constructs counterexamples with $delta\(G\)\/log_2 n arrow.r 1\/2$
(Theorem 1.4(i) and Section 7).

The prism identity
$D_t\(K_2 class("binary", square.stroked.small) H\,x\) = D\(H\,x\)^2$ for bipartite $H$ is
due to Latheeshkumar @latheeshkumar2017 (Theorem 5.2.1). Section 8 of
MacKenzie @paper1 combines that identity with other results to produce
many valleys.

The present paper proves the sharp plain-unimodality threshold
$1 / 2 log_2 n + log_2 log_2 n + O\(1\)$ for both ordinary and total
domination. The leading coefficient is half the central-mode coefficient.
The counterexamples in Theorem 2 match both thresholds up to an additive constant at every sufficiently large order. Theorem 8 gives two separated strict valleys at the same degree scale for every sufficiently large even order. Our block constraints adapt the
two-family mechanism of Bhattacharyya and Kahn @bhattacharyya-kahn
(Section 2 and Lemma 2; see also the remark in Section 3). The new
ingredients here are the unequal bundle widths, the balancing argument on
a block graph whose sides can be interchanged, and the bound on the
second moment of essential elements. The general proofs and exact finite
certificates are formalized in Lean.

== Proof strategy and organization
<proof-strategy-and-organization>
For the lower bound in total domination (Section 2), we build a
symmetric bipartite expander block graph $J$ with unequal bundle widths
$a = floor(d\/3)$ and $b = d - a$. Valid variable selections correspond
to independent sets of bad blocks in $J$. Adjusting the right-side bundle
counts balances two asymmetric families whose conditional size means
differ by $Delta >= 100 m d$, while conditional variances stay at most
$n\/2$, creating a strict valley across three equal-width windows.
Lemmas 2.1--2.5 state every constant explicitly, and Theorem 3 applies
them without padding for every $d >= 42$. Section 3
extends this construction to ordinary domination by replicating each
clause $t = 48$ times so that adjacent bad blocks incur an exponential
penalty $2^(-t u_v u_w)$ and can be coupled back to an independent-set
law.

For the upper bound (Section 4), we prove that for sufficiently large
$n$ every hitting-set polynomial with at most $n$ tests of size at least
$ceil(1\/2 log_2 n + log_2 log_2 n + 12)$ is unimodal. Product-measure
thinning identities and Harris's inequality control the mean and
second-order interactions of essential elements; a likelihood-ratio
comparison and the mean value theorem transfer these estimates to the
fixed-size bound $E_k B^2 <= n\/8$ for $k in [ceil(n\/2), ceil(3n\/4)]$,
yielding $b_(k+1) - b_k < 1$ and excluding strict valleys. Lemma 4.1
collects the explicit numerical budgets for $n >= 2^(65536)$. Section 5 presents finite cyclic witnesses
at minimum degrees $3, 5, 10$, and $12$, with technical enclosure bounds
collected in Appendix A. Section 6 analyzes independent blow-ups, clique
blow-ups, prisms (establishing Theorem 8), and complete bipartite
graphs. Section 7 summarizes the Lean 4 formalization and exact
reproduction steps, and Section 8 records open problems.

= Lower bound for every sufficiently large order
<lower-bound-for-every-sufficiently-large-order>
#result[2][Connected counterexamples][For each of the two polynomials and every sufficiently large $n$, there are a connected split graph and a connected bipartite graph of order $n$ whose polynomial is nonunimodal. Each graph has minimum degree at least $1/2 log_2 n + log_2 log_2 n - C$ for an absolute constant $C$.]

#emph[Notation for Sections 2 and 3.] The block graph $J$ has $m$
indices on each side. A block $v$ has $q_v$ bundles of width
$s_v in {a, b}$, where $a$ is the left width, $b$ the right width, and
$d = a + b$. In Section 6, $t$ is the blow-up multiplicity; in Theorem 7
it is also the number of clause copies.

We first prove the total domination case. Use a bipartite block graph
$J$ with $m$ indices on each side. An edge in $J$ imposes a constraint
between the two blocks. Fix $epsilon.alt = 1\/256$ and $D = 262144$.
For each positive $m$, there is a $J$ with the following properties.

- Its adjacency matrix is symmetric, so interchange of the two sides is
  an automorphism.
- It contains the diagonal matching and has at most $\(2 D + 1\)m$ edges.
- Every pair of subsets, one on each side and each of size at least
  $epsilon.alt m$, has an edge between them.

For each left index, make $D$ independent uniform choices of a right
index. Keep these edges, their transposes, and all diagonal edges. For
subsets of sizes $s\,t gt.eq epsilon.alt m$, the choices from the left
subset all miss the right subset with probability
$\(1 - t\/m\)^(D s) lt.eq e^(-D epsilon.alt^2 m) = e^(-4 m)$. There are
at most $4^m$ pairs, and $4^m e^(-4 m) < 1$. The union bound gives
positive probability that every pair has an edge. To construct $J$ by
finite search, take the first successful table of choices in
lexicographic order.

Fix an integer $d >= 42$. Put $a = floor.l d\/3 floor.r$ and $b = d - a$.
A left block contains $q_A$ disjoint bundles of $a$ variable vertices.
Right block $j$ contains $q_j$ bundles of $b$ variable vertices. For
each edge $i j$ of $J$ and each pair of bundles in the two blocks, add
one clause vertex. Give it exactly the union of that pair as its
neighborhood. A block is #emph[good] if every bundle in it has a
selected vertex. Otherwise the block is #emph[bad]. A choice of variable
vertices meets all clauses if and only if the bad blocks form an
independent set of $J$. We call the set of bad blocks the #emph[status]
of the choice.

Two graph versions realize this condition.

- #strong[Split graph.] Put all variable vertices in one clique. Keep
  the clauses independent. The diagonal matching of $J$ supplies two
  disjoint clause neighborhoods when $m gt.eq 2$. Thus any variable
  selection that meets all clauses contains at least two vertices. These
  vertices dominate the clique, and the clause choices are free. Extra
  clique vertices with no clause neighbors are also free.
- #strong[Bipartite graph.] On the clause side, add $d$ vertices
  adjacent to every variable vertex. Call them anchors. On the variable
  side, add a dummy vertex adjacent to the anchors. A total dominating
  set must meet the anchors to dominate the dummy. A variable selection
  that meets the clauses is nonempty and dominates every anchor. The
  clause and dummy choices are free. Additional dummies with the same
  neighborhood are free too.

Each version is connected and has minimum degree exactly $d$. The
clauses have degree $d$. In the split version the clique has at least
$d + 1$ vertices. In the bipartite version every variable or dummy is
adjacent to the $d$ anchors, and each anchor has at least $d$ neighbors.
Further, the clause choices, the extra free choices and the nonempty
anchor choice contribute the same factor to the count for each status.
So the total domination polynomial is the product of the size polynomial
of the valid variable selections and the polynomial of these
independent extra choices.

== Balance the two families
<balance-the-two-families>
For a bundle width $s$, set $r_s = 2^(- s)$ and $h_s = - ln\(1 - r_s\)$.
For a block with $q$ bundles, the fraction of good choices is
$beta = \(1 - r_s\)^q = e^(-q h_s)$, and the ratio of bad to good choices
is $lambda = beta^(- 1) - 1 = e^(q h_s) - 1$. Normalize the count by the
number of choices with all blocks good, including the common factor of
free and anchor choices. The #emph[weight] of a status is then the
product of $lambda_v$ over its bad blocks $v$, and the number of valid
variable selections with a given status is proportional to its weight.

The mean size of a block conditional on being good is
$s q\/\[2\(1 - r_s\)\]$, and its unconditional mean is $s q\/2$. Since the
unconditional mean is the $beta$-weighted average of the good and bad
means, the good mean exceeds the bad mean by

$ g\(s\,q\)= frac(s q r_s, 2\(1 - r_s\)\(1 - beta\)) . $

Put $P = 1024 ln 2$, so that $709.78 < P < 709.79$. All bundle counts
below satisfy $abs(q_v h_(s_v) - P) <= 1\/50$.

#lemma[2.1][Bundle counts][Let $s >= 14$ and let $q$ be a positive integer with $abs(q h_s - P) <= 1\/50$. Then

+ $2^s <= q <= 710 dot.op 2^s$;
+ $e^709 <= lambda <= e^710$ and $beta <= 1\/710$;
+ $350 s <= g\(s\, q\) <= 360 s$.]

#proof[From $ln\(1 - r\) <= -r$ and $-ln\(1 - r\) = ln\(1 - r\)^(-1) <= \(1 - r\)^(-1) - 1$
we get $r_s <= h_s <= r_s\/\(1 - r_s\)$. Since $r_s <= 2^(-14) < 10^(-4)$,
this gives $h_s <= 2 r_s$ and $h_s <= 1\/1000$. The hypothesis and
$709.78 < P < 709.79$ give $709.76 < q h_s < 709.81$, and in particular
$709 + ln 2 < q h_s <= 710$. For (i),
$q r_s >= q h_s\/2 >= 1$ and $q r_s <= q h_s <= 710$. For (ii),
$lambda = e^(q h_s) - 1 >= 2 e^709 - 1 >= e^709$, $lambda < e^710$, and
$beta = e^(-q h_s) <= 1\/\(1 + q h_s\) <= 1\/710$. For (iii), write
$g\(s\,q\)\/s = q r_s\/\[2\(1 - r_s\)\(1 - beta\)\]$. From
$h_s <= r_s\/\(1 - r_s\)$ we get
$q r_s >= q h_s \(1 - r_s\) >= 709\(1 - r_s\) >= 700\(1 - r_s\)\(1 - beta\)$,
so $g\(s\,q\) >= 350 s$. Also $q r_s <= 710$ and
$\(1 - r_s\)\(1 - beta\) >= \(1 - 10^(-4)\)\(1 - 1\/710\) > 0.9984$, so
$g\(s\,q\)\/s < 710\/1.9968 < 356$.]

Define the #emph[left family] as the independent statuses with at least
$\(1 - 2 epsilon.alt\)m = 254 m\/256$ bad blocks on the left, and the
#emph[right family] with the sides interchanged. A status in either
family has fewer than $epsilon.alt m$ bad blocks on the opposite side,
by the edge property of $J$, so the two families are disjoint.

#lemma[2.2][Two balanced families][Let $m >= 80$ and $a, b >= 14$. There are bundle counts $q_A$ for every left block and $q_j$ for right block $j$, each satisfying the hypothesis of Lemma 2.1, such that each of the left and right families contains at least $2\/5$ of all valid variable selections.]

#proof[#emph[Rounding.] Put $q_A = ceil(P\/h_a)$ and
$q_- = floor(q_A h_a\/h_b)$. Then $P <= q_A h_a < P + h_a$ and
$q_A h_a - h_b < q_- h_b <= q_A h_a <= \(q_- + 1\)h_b <= q_A h_a + h_b$.
As $h_a, h_b <= 1\/1000$, the counts $q_A$, $q_-$, and $q_- + 1$ are all
within $1\/500 < 1\/50$ of the target, so Lemma 2.1 applies to them.

#emph[A path between two orderings.] For $k = 0, dots, m$ let assignment
$k$ give $q_- + 1$ bundles to the first $k$ right blocks and $q_-$ to the
others. Let $L_k$, $R_k$, and $Z_k$ be the weights of the left family,
the right family, and all independent statuses. At $k = 0$, every right
block has ratio $lambda_R <= lambda_A$ because $q_- h_b <= q_A h_a$. The
side interchange maps the right family bijectively onto the left family.
A status in the right family has more bad blocks on the right than on
the left, so its image has at least its weight. Thus $R_0 <= L_0$. In
the same way $q_A h_a <= \(q_- + 1\)h_b$ gives $L_m <= R_m$. Passing from
$k$ to $k + 1$ changes only one ratio, from $lambda = beta^(-1) - 1$ to
$\(beta\(1 - r_b\)\)^(-1) - 1 = lambda + r_b\/\(1 - r_b\) dot.op beta^(-1)$.
Because $lambda >= 1$, we have $beta^(-1) <= 2 lambda$, so the new ratio
lies in $[lambda, \(1 + delta\)lambda]$ with
$delta = 4 dot.op 2^(-b) <= 1\/20$. Every status weight is therefore
multiplied by a factor in $[1, 1 + delta]$. Let $k$ be the first index
with $R_k >= L_k$. If $k = 0$, then $R_0 = L_0$. If $k >= 1$, then
$0 <= R_k - L_k <= \(1 + delta\)R_(k-1) - L_(k-1) < delta R_(k-1) <= delta Z_k$.
In both cases $0 <= R_k - L_k <= Z_k\/20$.

#emph[Residual statuses.] An independent status outside both families
has fewer than $m\/256$ bad blocks on one side and fewer than
$254 m\/256$ on the other, so fewer than $255 m\/256$ in all. There are at
most $4^m$ statuses, and each such status has weight at most
$\(e^710\)^(255 m\/256)$. The status with every left block bad and every
right block good has weight at least $e^(709 m)$. Since $4 <= e^(7\/5)$
and $7\/5 + 710 dot.op 255\/256 = 708.626 dots.h < 709 - 1\/4$, the
residual weight is at most $e^(-m\/4) e^(709 m) <= e^(-20) Z_k <= Z_k\/20$.

#emph[Conclusion.] From $L_k + R_k >= \(19\/20\)Z_k$ and
$0 <= R_k - L_k <= Z_k\/20$ we get
$R_k >= L_k >= \(1 - 1\/20 - 1\/20\)Z_k\/2 = 9 Z_k\/20 >= 2 Z_k\/5$.]

== Separate the set sizes
<separate-the-set-sizes>
Given a status $X$, the block choices are independent. A good block is
a product of independent uniform nonempty subsets of its bundles, and a
bad block is a uniform choice among the bad choices of that block. Let
$mu\(X\)$ be the conditional mean size of the variable selection, and
let $mu_L$ and $mu_R$ be the means for the statuses with all left blocks
bad and all right blocks good, and all right blocks bad and all left
blocks good, respectively. Put $Delta = mu_L - mu_R$.

#lemma[2.3][Conditional means and variances][Assume the bundle counts satisfy Lemma 2.1 and $d >= 42$. For every independent status $X$:

+ $mu\(X\) = mu_0 - sum_(v in X) g\(s_v\,q_v\)$, where $mu_0$ is the mean with all blocks good;
+ the conditional variance of the number of selected variable vertices is at most half the number of variable vertices;
+ $Delta >= 100 m d$; if $X$ is in the left family then $abs(mu\(X\) - mu_L) <= Delta\/32$, and if $X$ is in the right family then $abs(mu\(X\) - mu_R) <= Delta\/32$.]

#proof[Part (i) is the definition of $g$ summed over blocks. For (ii),
the variances of independent blocks add. A uniform nonempty subset of a
bundle of width $s$ has variance at most $s\/4$ by the formula in
Appendix A.1, so a good block has variance at most $q_v s_v\/4$. For a
bad block, the second moment of all $2^(q_v s_v)$ choices about
$q_v s_v\/2$ is $q_v s_v\/4$. The bad choices form a fraction $1 - beta_v$
of all choices, and a variance is the least second moment about a
constant. So a bad block has variance at most
$q_v s_v\/\[4\(1 - beta_v\)\] <= q_v s_v\/2$, using $beta_v <= 1\/710$.

For (iii), Lemma 2.1(iii) and $a <= d\/3$ give
$Delta = sum_j g\(b\,q_j\) - m g\(a\,q_A\) >= m\(350 b - 360 a\) = m\(350 d - 710 a\) >= \(340\/3\)m d >= 100 m d$.
In the left family at most $2 m\/256$ left blocks are good and fewer than
$m\/256$ right blocks are bad, so
$abs(mu\(X\) - mu_L) <= 360 m\(2 a + b\)\/256 = 360 m\(d + a\)\/256 <= 480 m d\/256 < 100 m d\/32$.
In the right family the same count gives
$360 m\(2 b + a\)\/256 = 360 m\(2 d - a\)\/256 <= 720 m d\/256 < 100 m d\/32$.]

For an integer interval we use the windows
$I_c = [floor(c - Delta\/8)_+, floor(c - Delta\/8)_+ + floor(Delta\/4))$,
where $x_+ = max(x, 0)$. All three windows used below have the same
cardinality $floor(Delta\/4)$.

#lemma[2.4][Three windows][Let $Omega$ be a nonempty finite set with a nonnegative integer-valued size function, partitioned into nonempty fibers. Suppose two disjoint subsets $Omega_L$ and $Omega_R$ each contain at least $2\/5$ of $Omega$, and each is a union of fibers. Suppose $Delta = mu_L - mu_R >= 64$ with $mu_R >= 0$, every fiber in $Omega_L$ (respectively $Omega_R$) has mean within $Delta\/32$ of $mu_L$ (respectively $mu_R$), and every fiber has variance at most $\(Delta\/32\)^2\/16$. Then the numbers $a_k$ of elements of size $k$ have a strict valley.]

#proof[Each window has $floor(Delta\/4) >= 16$ integers. If a nonnegative integer
$k$ satisfies $abs(k - c) <= 3 Delta\/32$, then $k in I_c$: the left end
is at most $max(c - Delta\/8, 0) <= k$, and the right end exceeds
$c - Delta\/8 - 1 + Delta\/4 - 1 = c + Delta\/8 - 2 >= c + 3 Delta\/32$,
because $Delta >= 64$. The centers $mu_R$, $\(mu_R + mu_L\)\/2$, and
$mu_L$ are nonnegative and differ by $Delta\/2$, so the three windows are
pairwise disjoint and in increasing order. In a fiber of $Omega_L$,
Chebyshev's inequality shows that at most $1\/16$ of the fiber deviates
from the fiber mean by $Delta\/32$ or more. The rest lies within
$2 Delta\/32$ of $mu_L$, hence in $I_(mu_L)$. Summing over fibers, at
least $15\/16 >= 7\/8$ of $Omega_L$ lies in $I_(mu_L)$, which is at least
$\(2\/5\)\(7\/8\) = 7\/20$ of $Omega$. The same holds for $Omega_R$ and
$I_(mu_R)$. The middle window is disjoint from both outer windows, so it
contains at most $1 - 14\/20 = 3\/10 < 7\/20$ of $Omega$. Since the
windows have equal cardinality, the largest $a_k$ in each outer window
exceeds the smallest $a_k$ in the middle window. These three indices
form a strict valley.]

== Order of the construction and proof for every large order
<order-of-the-construction>
We allow $t >= 1$ copies of each clause, with the same neighborhood. In
the bipartite version, Sections 2 and 3 use one initial dummy, while
Theorem 7 uses $t$ initial dummies. Section 2 uses $t = 1$,
Section 3 uses $t = 48$, and Theorem 7 uses a growing $t$. Put

$ c\(t\) = 2 dot.op 710 + t\(2 D + 1\)710^2 + 1\, #h(2em) K = 3 times 10^(11) . $

#lemma[2.5][Order bounds][Let $d >= 42$, $m >= 1$, and $t >= 1$, and let the bundle counts satisfy Lemma 2.1. The orders $n_s$ of the split graph and $n_b$ of the bipartite graph, without padding, satisfy

$ m t 2^d <= n_s <= n_b <= m\(c\(t\) + t\)2^d <= K m t 2^d . $

With only one dummy, the bipartite order is at most $m c\(t\) 2^d$.]

#proof[For the lower bound, the diagonal matching gives at least $m$
edges of $J$. Each edge gives $q_A q_j t >= 2^a 2^b t = t 2^d$ clause
vertices by Lemma 2.1(i). Also $n_s <= n_b$ because the bipartite graph
has the same variables and clauses plus anchors and dummies. For the
upper bound, $a <= b <= 2 a + 2$ gives $a <= 2^b$ and $b <= 2^a$. So
Lemma 2.1(i) gives $a q_A <= 710 dot.op 2^d$ and
$b q_j <= 710 dot.op 2^d$, and there are at most
$2 dot.op 710 m 2^d$ variable vertices. Each of the at most
$\(2 D + 1\)m$ edges of $J$ carries
$t q_A q_j <= t 710^2 2^d$ clause copies. The $d$ anchors and the first
dummy number $d + 1 <= 2^d <= m 2^d$. These three bounds give the three
terms of $c\(t\)$, proving the one-dummy bound $m c\(t\) 2^d$. The remaining $t - 1 <= t$ dummies are at most
$m t 2^d$, which gives the final term $t$. Finally,
$\(2 D + 1\)710^2 =$ 264,294,084,900, so $c\(t\) + t <= c_* t$ with
$c_* = 1421 + \(2 D + 1\)710^2 + 1 =$ 264,294,086,322 $<= K$.
For $t = 1$ this is the inequality $c\(1\) + 1 <= K$.]

#emph[Proof of Theorem 2 (total domination).] Put $C_0 = c\(1\)$. For a
large target order $n$, write $L = log_2 n$ and take

$ d = floor(1 / 2 L + log_2 L - C_1)\,#h(2em) m = floor(frac(n, C_0 2^d)) , $

where $C_1$ is a constant fixed below. Then $m C_0 2^d <= n$, so by
Lemma 2.5 the unpadded bipartite graph, including its $d$ anchors and
one dummy, has at most $n$ vertices. Pad with extra clique vertices or
dummies to reach order exactly $n$. The padding keeps both graphs
connected with minimum degree $d$, and it only adds free fair choices.
For large $n$ we have $d >= 42$ and $m >= 80$. Lemma 2.2 gives the
bundle counts. Since $2^d <= 2^(-C_1) sqrt(n) L$ and
$m >= n\/\(2 C_0 2^d\)$ for large $n$, we get
$m d >= 2^(C_1) sqrt(n) d\/\(2 C_0 L\) >= 2^(C_1) sqrt(n)\/\(6 C_0\)$, using
$d >= L\/3$. Choose $C_1$ with $2^(C_1) >= 6 C_0$. Then Lemma 2.3(iii)
gives $Delta^2 >= \(100 m d\)^2 >= 10^4 n >= 8192 n$.

Take $Omega$ to be the pairs (valid variable selection, extra choice),
with fibers given by the status. By Lemma 2.3(ii), the variable part of
a fiber has variance at most half the number of variable vertices. The
free clause, dummy, and padding choices are fair Bernoulli variables
with variance $1\/4$ each, and the nonempty anchor choice on $d$ anchors
has variance at most $d\/4$. So every fiber has variance at most
$n\/2 = 4096 n\/8192 <= Delta^2\/16384 = \(Delta\/32\)^2\/16$. Let $nu >= 0$
be the common mean size of the extra choices. Lemma 2.2 and Lemma
2.3(iii) give the remaining hypotheses of Lemma 2.4 with centers
$mu_R + nu$ and $mu_L + nu$, whose difference remains $Delta$. Hence the
total domination polynomial has a strict valley. The minimum degree is
$d > 1\/2 log_2 n + log_2 log_2 n - C_1 - 1$. #qed

== Unpadded witnesses
<unpadded-witnesses>
#result[3][Unpadded witnesses][For total domination, take $m=K(floor(2^d/d^2)+1)$ with
$K = 3 times 10^(11)$. For every $d >= 42$, both unpadded graphs have minimum degree $d$, a nonunimodal total domination polynomial, and order $n$ satisfying

$ K 4^d <= n d^2 <= 2 K^2 4^d. $]

#proof[Use $t = 1$. For $d >= 42$ we have $a = floor(d\/3) >= 14$,
$b = d - a >= 28$, and $m >= K >= 80$, so Lemmas 2.1 and 2.2 apply. By
Lemma 2.5, $m 2^d <= n <= K m 2^d$ for both graphs. Since $d^2 <= 2^d$
for $d >= 4$, the choice of $m$ gives
$K 2^d < m d^2 <= K\(2^d + d^2\) <= 2 K 2^d$. Multiplying the two
estimates gives $K 4^d <= n d^2 <= 2 K^2 4^d$ and
$n <= K m 2^d <= m\(m d^2\) = \(m d\)^2$. By Lemma 2.3(iii),
$Delta >= 100 m d >= 64$ and $Delta^2 >= 10^4 \(m d\)^2 >= 8192 n$.
Lemma 2.3(ii) and the free and anchor choices give fiber variance at
most $n\/2 <= \(Delta\/32\)^2\/16$, and adding the common mean $nu >= 0$
of the extra choices shifts both centers equally, exactly as in the
proof of Theorem 2. Lemma 2.4 now gives a strict valley.]

= Lower bound for ordinary domination
<lower-bound-for-ordinary-domination>
#emph[Notation for Section 3.] Here $t = 48$ is the number of copies of
each clause, $u_v$ is the number of empty bundles in block $v$, $X$ is
the set of bad blocks, $B subset.eq X$ is the set of defect blocks, and
$I = X \\ B$. The letters $B$ and $C$ have other meanings in Sections 4
and 5.

#emph[Proof of Theorem 2 (ordinary domination).] The total
domination construction does not transfer directly: in ordinary
domination, a clause vertex with no selected variable neighbor is
#emph[forced] into the dominating set rather than forbidden, so bad
blocks need not form an independent set of $J$. Replicating each clause
$t$ times (with $t = 48$) restores an effective hard-core structure: a
clause group between two bad blocks with $u_v$ and $u_w$ empty bundles
loses $t u_v u_w$ free choices, imposing a penalty factor
$2^(-t u_v u_w)$ on every edge inside the subgraph induced by the bad
blocks. This keeps non-independent bad blocks confined to a rare defect
set $B$ whose size perturbation can be coupled back to an
independent-set law on $I = X \\ B$.

Use the same block graph $J$, bundle widths $a\,b$, and constant $P$ as
above. Replace each clause by $t = 48$ independent copies with the same
neighbors. The two graph realizations still have minimum degree $d$ and
are connected.
In the bipartite graph keep all $d$ anchors and at least one dummy. Use
extra clique vertices or dummies to reach the target order.

Given a selection of the original variable vertices, every clause copy
with no selected neighbor is forced. Every other copy is free. First
count selections subject to this rule alone. Include free choices of the
padding or dummies, and in the bipartite graph include a nonempty anchor
choice. Call this the reference count. The graph conditions that differ
from this count are treated below.

== Count the two families
<count-the-two-families>
For a block $v$ with width $s_v$ and $q_v$ bundles, put
$z_v =\(2^(s_v) - 1\)^(- 1)$ and $lambda_v =\(1 + z_v\)^(q_v) - 1$.
Write $u_v$ for the number of empty bundles in block $v$,
$X = { v : u_v > 0 }$, $B$ for the vertices of positive degree in
$J\[X\]$, and $I = X\\B$. Thus $I$ is independent. Normalize the
reference count by its value for all bundles nonempty. The weight of a
count vector $\(u_v\)_v$ is

$ product_v binom(q_v, u_v) z_v^(u_v) product_(v w in E\(J\[X\]\)) 2^(- t u_v u_w) . $

The factor $2^(- t u_v u_w)$ accounts for the clause copies forced on
edge $v w$. Let $W\(X\)$ be the sum for a fixed $X$. For positive
integers $u_v\,u_w$, we have $u_v u_w gt.eq\(u_v + u_w\)\/2$. Every
vertex of $B$ belongs to at least one edge of $J\[X\]$. It follows that

$ W\(X\)lt.eq product_(v in I) lambda_v product_(v in B) lr([\(1 + z_v 2^(- t\/2)\)^(q_v) - 1]) lt.eq product_(v in I) lambda_v thin rho^(\|B\|) . $

Here take $gamma = 1\/100$, $eta = epsilon.alt\/4$, and
$rho = eta\/\(8 e\)$. Keep $q_A = ceil.l P\/h_a ceil.r$ on the left, and
let each right count range from
$q_(-) = floor.l\(P - gamma\)\/h_b floor.r$ to
$q_(+) = floor.l\(P + gamma\)\/h_b floor.r$. Uniformly in this range,
$q_v z_v lt.eq P + 2 gamma$ for large $d$. Choose $t$ so that

$ e^(\(P + 2 gamma\)2^(- t\/2)) - 1 lt.eq rho\,#h(2em)\(P + 2 gamma\)2^(- t) lt.eq 1 / 4 . $

For example, $t = 48$ satisfies both bounds. For an independent $X$, its
weight is exactly $product_(v in X) lambda_v$. For a collection $cal(F)$
of independent sets, let $H_(cal(F))$ sum this product over
$I in cal(F)$. Let $W_(cal(F))$ sum $W\(X\)$ over statuses with
$X\\B in cal(F)$. Since $X$ is determined by $\(I\,B\)$, summing the
bound over all possible $B$ gives

$ H_(cal(F)) lt.eq W_(cal(F)) lt.eq H_(cal(F))\(1 + rho\)^(2 m) . $

Define the left family by $\|I_L\|gt.eq\(1 - 2 epsilon.alt\)m$ and the
right family by $\|I_R\|gt.eq\(1 - 2 epsilon.alt\)m$. By the edge
property of $J$, the opposite side of $I$ has fewer than $epsilon.alt m$
blocks. If $I$ is outside both families, it has fewer than
$\(1 - epsilon.alt\)m$ blocks. Let $Z$ be the total normalized reference
count and $H$ the total weight of independent sets. Since
$Z gt.eq H gt.eq lambda_A^m$, the reference probability of being outside
both families is at most

$ [frac(4\(1 + rho\)^2 lambda_max^(1 - epsilon.alt), lambda_A)]^m . $

The base is less than $1\/2$ for large $d$. In fact
$lambda_A gt.eq e^P - 1$, $lambda_max lt.eq e^(P + 2 gamma)$, and
$4 e^(- epsilon.alt P) = 1\/4$. The probability of $\|B\|gt.eq eta m$ is
at most

$ H / Z sum_(r gt.eq ceil.l eta m ceil.r) binom(2 m, r) rho^r lt.eq 4 / 3 thin 4^(- ceil.l eta m ceil.r) . $

For the last inequality, use $binom(2 m, r) lt.eq\(2 e m\/r\)^r$ for
$r lt.eq 2 m$. Both estimates hold throughout the range of right counts.

When all right counts are $q_(-)$, the ratio $lambda_A\/lambda_R$ is at
least $e^(gamma\/2)$ for large $d$, where $lambda_R$ is the common
weight per right block. When they are all $q_(+)$, the ratio
$lambda_R\/lambda_A$ is at least $e^(gamma\/2)$. These follow from
$lambda_A arrow.r e^P - 1$ and
$lambda_R arrow.r e^(P plus.minus gamma) - 1$ at the two endpoints. Pair
the independent sets by side interchange. For each independent set in
the left family, $\|I_L\|-\|I_R\|gt.eq\(1 - 3 epsilon.alt\)m$. The
favored independent family therefore exceeds the other by a factor of at
least $e^(\(1 - 3 epsilon.alt\)m gamma\/2)$. This exceeds
$\(1 + rho\)^(2 m)$ because $\(1 - 3 epsilon.alt\)gamma\/2 > 2 rho$.
Thus the reference family weights are ordered left first at $q_(-)$ and
right first at $q_(+)$.

Increase right counts one bundle at a time between the endpoints. In the
normalized count, sum over the specific empty bundles in each block. A
new nonempty bundle leaves each old weight and its family unchanged. A
new empty bundle introduces a factor $z_v =\(2^b - 1\)^(- 1)$ and
possibly additional factors of $2^(- t u_w)$ for adjacent blocks. Its
total contribution is at most $z_v Z$ before the increase, even if the
new empty bundle changes $I$. Thus each family weight is nondecreasing
and its increment is at most $z_v Z$. At the first step where the right
weight is at least the left weight, the difference is at most $z_v Z$
using the total before the step. The outside probability is
exponentially small in $m$. Each family therefore has reference
probability $1\/2 + O\(2^(- b)\)+ O\(2^(- m)\)$.

== Bound the size change due to the blocks in $B$
<bound-the-size-change-due-to-the-blocks-in-b>
Fix $X$ and a block $v in B$. Conditional on all other counts, the law
of $u_v$ on $1\,dots.h\,q_v$ has weights $binom(q_v, k) y^k$, with

$ y = z_v 2^(- t sum_(w in N_J\(v\)) u_w) . $

Here $N_J\(v\)$ is the open neighborhood in $J$. At least one neighbor
has a positive count, so $q_v y lt.eq 1\/4$. The term with $k = 1$
bounds the normalization from below by $q_v y$. Therefore

$ Pr\(u_v = k divides X\,\(u_w\)_(w eq.not v)\)lt.eq frac(\(q_v y\)^(k - 1), k !)\,#h(2em) Pr\(u_v gt.eq k divides X\)lt.eq 4 / 3 thin 4^(-\(k - 1\)) . $

The same point bound gives
$bb(E)\[u_v divides X\,\(u_w\)_(w eq.not v)\]lt.eq e^(1\/4) < 2$. On an
edge of $J\[X\]$, first condition on the count at the other endpoint to
get $bb(E)\[u_v u_w divides X\]lt.eq 4$.

Let $S$ be the size of a random reference selection given $X$. Couple
$S$ to a size $Y$ with bad blocks exactly $I$, all clause copies free,
and the same anchor and dummy or padding choices. In each block of $B$,
fill its empty bundles with independent uniform nonempty subsets.
Elsewhere keep the bundle choices. The nonempty bundle choices are
uniform and independent conditional on the emptiness pattern. The block
counts and patterns for $I$ are independent of those for $B$, because
the penalty involves only edges of $J\[X\]$. Thus $Y$ has the
independent block laws for status $I$ from the total domination proof.
For $Y$, keep each free clause choice and replace each forced clause
choice by an independent fair choice. Conditional on all bundle choices,
the resulting clause choices for $Y$ are independent and fair.

Filling one empty bundle changes the size by at most $d$. The expected
size change from a forced copy is $1\/2$. There are at most
$\(2 D + 1\)m$ edges in $J\[X\]$. Hence

$ bb(E)\[\|S - Y\|divides X\] lt.eq 2 d\|B\| + 2 t\(2 D + 1\)m. $

This gives a probability bound for the size change. Take $d$ large
enough that $2 t\(2 D + 1\) lt.eq d eta$. For $\|B\| < eta m$, the
expectation is then at most $3 d eta m$. The two reference means $mu_L$ and $mu_R$ are the means
of $Y$ for the independent statuses with all blocks bad on the left or
all blocks bad on the right, respectively. Use $g\(s\,q\)$ from the
total domination proof. Throughout our count range
$q h_s in\[P - 2 gamma\,P + 2 gamma\]$ with $2 gamma = 1\/50$, so Lemma
2.1(iii) gives $350 lt.eq g\(s\,q\)\/s lt.eq 360$. Therefore

$ Delta = mu_L - mu_R gt.eq m\(350 b - 360 a\)> 100 m d . $

In either family, $I$ differs from its reference status in at most
$2 epsilon.alt m$ blocks on the family's side and fewer than
$epsilon.alt m$ on the opposite side. The drift in the conditional mean
of $Y$ is at most $360 epsilon.alt m\(a + 2 b\) <= 720 m d\/256 < Delta\/32$,
as in Lemma 2.3(iii). If also $\|B\|< eta m$, Markov's inequality gives

$ Pr\(\|S - Y\|> Delta\/32 divides X\)lt.eq frac(96 d eta m, Delta) < 1 / 100 . $

== Count dominating sets in the two graphs
<count-dominating-sets-in-the-two-graphs>
In the split graph, a nonempty selection of the original variable
vertices dominates the clique. The reference clause rule then
characterizes dominating sets. If the original variable selection is
empty, the status has $X = B = V\(J\)$ and $I = emptyset$. Any
selections to discard from the reference count are thus outside both
families.

In the bipartite graph, write $V_0$ for the original variable vertices,
$C$ for the number of clause copies, and $p gt.eq 1$ for the number of
dummies including padding. Let $cal(U)\(T\)$ be the set of clause copies
with no neighbor in $T subset.eq V_0$ and put $f\(T\)=\|cal(U)\(T\)\|$.
The reference polynomial is

$ \(\(1 + x\)^d - 1\)\(1 + x\)^p sum_(T subset.eq V_0) x^(\|T\|+ f\(T\))\(1 + x\)^(C - f\(T\)) . $

With at least one selected anchor, the variables and dummies are
dominated. The unselected anchors need a selected variable or dummy. The
reference selections to discard have no selected variable or dummy and
use a proper nonempty subset of the anchors. All clause copies are
forced in this case. Subtract $x^C\(\(1 + x\)^d - 1 - x^d\)$ to get the
exact nonempty-anchor contribution. These discarded selections have
$I = emptyset$.

With no selected anchor, every dummy is forced, and these dummies
dominate all anchors. Each unselected variable needs a selected clause
neighbor. The exact contribution to add is

$ x^p sum_(T subset.eq V_0) x^(\|T\|) sum_(F subset.eq { upright("clause copies") }\,med cal(U)\(T\)subset.eq F\
forall v in V_0\\T : med N_G\(v\)inter F eq.not emptyset) x^(\|F\|) . $

For the asymptotic count, add any nonempty anchor subset to an
anchor-free dominating set. Each result is a dominating set, and
deletion of its selected anchors recovers the original set. Thus the
number of anchor-free sets is at most the number with an anchor divided
by $2^d - 1$. Their fraction of all dominating sets is at most
$2^(- d)$. The exact polynomial contributions above apply also at finite
$d$.

== Find a strict valley
<find-a-strict-valley>
Put $C'_0 = c\(48\) = 2 dot.op 710 + 48\(2 D + 1\)710^2 + 1$. By Lemma
2.5 with $t = 48$, the unpadded bipartite graph, including its $d$
anchors and one dummy, has at most $m C'_0 2^d$ vertices. Choose $d$ and
$m$ as in Section 2.3 with $C'_0$ in place of $C_0$, and pad in the same
way. For large $n$ we also have $d >= 98304\(2 D + 1\)$, which is the
condition $2 t\(2 D + 1\) <= d eta$ used above. As in Section 2.3,
increasing $C_1$ makes $Delta^2\/n$ as large as needed; we choose $C_1$
so that $\(100 m d\)^2 >= 409600 n$, hence $Delta^2 >= 409600 n$.

Conditional on $X$, the coupled variable $Y$ has the independent block
laws of Section 2 for status $I$, together with $C$ independent fair
clause choices, independent fair free/dummy/padding choices, and (in the
bipartite version) a nonempty uniform choice among the $d$ anchors.
Indeed, after filling each empty bundle of a block in $B$ with an
independent uniform nonempty subset, all blocks of $B$ are good and
independent of $I$, because no edge of $J\[X\]$ meets $I$. By Lemma
2.3(ii) and the bounds $1\/4 <= 1\/2$ for each fair vertex and $d\/4 <= d\/2$
for the anchors, the conditional variance of $Y$ given $X$ is at most
$n\/2$ (in particular at most $4 n$, which is the coarser bound proved
by `softY_secondMoment_le` in `SoftVariance.lean`). Since
$Delta^2 >= 409600 n$, Chebyshev's inequality bounds the probability
that $Y$ differs from its conditional mean by more than $Delta\/32$ by
$\(n\/2\)\/\(Delta\/32\)^2 <= 512\/409600 < 1\/100$ (even with $4 n$ it
is at most $4096\/409600 = 1\/100$).

Call a status light if $abs(B) < eta m = m\/1024$. Each family restricted to
light statuses has at least $12\/25$ of the reference count for large
$n$. Indeed, the fraction outside both families and the difference
of the two family fractions are each at most $1\/100$. Discarding the
heavy statuses costs at most another $1\/100$, so each fraction is at
least $(1 - 1\/100 - 1\/100)\/2 - 1\/100 = 12\/25$.

For a light status in either family, the two probability bounds and
the drift estimate put $S$ within $3 Delta\/32$ of the corresponding
reference mean with probability at least $49\/50$. Both graph
realizations keep these selections. The split graph has at most the
reference count of dominating sets, while the bipartite graph has at most
$32\/31$ times that count for $d >= 5$. Use the windows $I_c$ of Section
2.2 with centers $mu_R$, $(mu_R + mu_L)\/2$, and $mu_L$. Each integer
within $3 Delta\/32$ of a center lies in its window, so each outer window
contains a fraction at least

$ 12/25 dot.op 49/50 dot.op 31/32 > 9/20 $

of all dominating sets. The disjoint middle window contains less than
$1\/10$. The three equal-width windows give a strict valley of $D(G,x)$
at every sufficiently large order. This completes the proof of
Theorem 2. #qed

= Upper bound for unimodality
<upper-bound-for-unimodality>
#result[4][Hitting sets][Let $n >= 2^(65536)$ and consider at most $n$ subsets of an $n$-element set. Suppose each subset has size at least

$ ell = ceil(1 / 2 log_2 n + log_2 log_2 n + 12) . $

Let $a_k$ count the $k$-element sets that meet every member of this family. Then the sequence of counts is unimodal.]

#emph[Notation for Section 4.] Write $L = log_2 n$, $s = sqrt(n)$, and
$M = ceil(10 L)$. The members of the family are called #emph[tests], and
$e$ denotes a test. The symbols $B$, $C$, $U$, $V$, $W$, $T$, and the
thinning parameter $t$ are local to this section; $B$ and $C$ are not
the defect blocks and clause counts of Sections 3 and 5.

== Numerical parameters
<numerical-parameters>
Put

$ U = 8 n ell 2^(-ell)\, #h(1.5em) V = 16 n ell^2 2^(-ell)\, #h(1.5em) W = 8 n\(M + 1\)2^(-\(M + 1\))\, #h(1.5em) T_0 = frac(3\/4, 2 ceil(s) + 1) . $

#lemma[4.1][Explicit budgets][If $n >= 2^(65536)$, then

+ $s >= 32$ and $ell >= 2$;
+ $M <= s\/96$;
+ $\(1\/2 + 2\/s\)^ell <= 2 dot.op 2^(-ell)$;
+ $U <= s\/768$;
+ $32 s U + \(32\/3\)\(U + 2 V\) <= n\/16$;
+ $4 n^2 W <= \(n\/16\)T_0$;
+ $n\(ell + 1\) <= 4^ell$.]

#proof[The cutoff gives $L >= 65536$, $s >= 2^(32768) >= 2^(26) =$ 67,108,864,
$sqrt(L) >= 256$, and $sqrt(s) >= 8192$. We use
$log_2 x <= 4 sqrt(x)$ for $x > 0$, which follows from
$ln x <= 2 sqrt(x)$ and $ln 2 > 1\/2$. Thus $L = 2 log_2 s <= 8 sqrt(s)$
and $log_2 L <= 4 sqrt(L)$. Hence $ell >= 2$ and
$ell <= L\/2 + 4 sqrt(L) + 13 <= 2 L\/3$, since
$L\/6 >= 256 sqrt(L)\/6 > 4 sqrt(L) + 13$. Also
$8 ell + 1 <= 16 L\/3 + 1 <= 43 sqrt(s) <= s$. This proves (i). For
(ii), $M <= 10 L + 1 <= 80 sqrt(s) + 1 <= s\/96$. For (iii), $8 ell <= s$
gives $4 ell\/s <= 1\/2$, so
$\(1\/2 + 2\/s\)^ell = 2^(-ell)\(1 + 4\/s\)^ell <= 2^(-ell) e^(4 ell\/s) <= e^(1\/2) 2^(-ell) <= 2 dot.op 2^(-ell)$.
For (iv), $2^ell >= 2^(L\/2 + log_2 L + 12) = 4096 s L$ and
$ell <= 2 L\/3$ give $U <= 8 s^2\(2 L\/3\)\/\(4096 s L\) = s\/768$. For (v),
$V = 2 ell U$ and $1 + 4 ell <= s$ give
$32 s U + \(32\/3\)\(1 + 4 ell\)U <= n\/24 + n\/72 = n\/18 <= n\/16$. For
(vi), $2^(M + 1) >= 2^(10 L) = n^(10)$ and $8\(M + 1\) <= n$ give
$W <= n^(-8)$. Also $2 ceil(s) + 1 <= 2 s + 3 <= n$, so
$T_0 >= \(3\/4\)\/n$. Hence
$4 n^2 W <= 4 n^(-6) <= 3\/64 = \(n\/16\)\(\(3\/4\)\/n\) <= \(n\/16\)T_0$.
For (vii), (iv) gives $U <= 8 s$, that is, $s ell <= 2^ell$. Squaring
gives $n ell^2 <= 4^ell$, and $ell + 1 <= 2 ell <= ell^2$.]

Each of $U$, $V$, and $W$ bounds a sum over the tests of a quantity that
is the same for every test, multiplied by $n$. With fewer than $n$ tests
every estimate below remains true with these values.

== Bound essential elements under product sampling
<bound-essential-elements-under-product-sampling>
Call a set #emph[valid] if it meets every test. For a valid set $S$, let
$B\(S\)$ count the selected elements whose individual deletion makes $S$
invalid. Let $C\(S\)$ count unordered pairs of individually deletable
elements whose simultaneous deletion makes $S$ invalid. Each element
counted in $B$ has a #emph[witness], a test that contains exactly one
selected element. Each pair counted in $C$ has a witness with exactly
two selected elements. A witness cannot certify two different elements
or pairs of the same type.

Select each element independently with probability $p$, and put
$H\(p\)= Pr_p\(S thin upright("is valid")\)$. Let $E_p$ denote conditional
expectation given validity. For valid $S$, independently delete each
selected element with probability $t$. The probability that the result
is valid is

$ 1 - t B\(S\)+ t^2 [binom(B\(S\), 2) - C \( S \)] + O\(t^3\). $

An essential deletion makes $S$ invalid. With no essential deletion,
failure to second order is precisely an individually deletable pair
counted by $C$. Thinning any invalid set leaves it invalid. Thus
differentiation of $H\(p\(1 - t\)\)$ gives the exact identities

$ p H'\(p\)= H\(p\)E_p B\,#h(2em) p^2 H''\(p\)= H\(p\)E_p\[B\(B - 1\)- 2 C\]. $

Product-measure association gives
$Pr_p\(\|S inter e\|lt.eq r divides S thin upright("valid")\)lt.eq Pr_p\(\|S inter e\|lt.eq r\)$
for each test $e$. This is the increasing-decreasing form of Harris's
inequality @harris. It follows by induction on the independent
coordinates. In the induction step, the conditional means of an
increasing and a decreasing function vary in opposite directions with
the last coordinate, so their covariance is nonpositive.

#lemma[4.2][Product-measure moments][Let $n >= 2^(65536)$ and $1\/2 - 2\/s <= p <= 1$. Then $E_p B <= U$, $E_p C <= V$, and $0 <= H'\(p\) <= 3 U H\(p\)$.]

#proof[Put $q_* = 1\/2 + 2\/s >= 1 - p$. Adding Bernoulli trials can only
decrease the probability of at most $r$ successes, so for $|e| >= ell$
it suffices to bound the lower tails of $"Bin"\(ell\,p\)$. By Lemma
4.1(iii), $\(1 - p\)^ell <= q_*^ell <= 2 dot.op 2^(-ell)$. Since
$q_* >= 1\/2$, the binomial term with $j$ successes is at most
$binom(ell, j) q_*^(ell - j) <= \(2 ell\)^j\/j! dot.op 2 dot.op 2^(-ell)$.
Summing the first two or three terms gives
$Pr\("Bin"\(ell, p\) <= 1\) <= \(2 + 4 ell\)2^(-ell) <= 8 ell 2^(-ell)$ and
$Pr\("Bin"\(ell, p\) <= 2\) <= \(2 + 4 ell + 4 ell^2\)2^(-ell) <= 16 ell^2 2^(-ell)$.
Since distinct essential elements have distinct witnesses, Harris's
inequality and the sum over at most $n$ tests give $E_p B <= U$, and
likewise $E_p C <= V$. Finally, $s >= 32$ gives $p >= 7\/16 > 1\/3$, so
$H' = H E_p B\/p >= 0$ and $H'\/H <= U\/p <= 3 U$.]

== Pass the bound to fixed sizes
<pass-the-bound-to-fixed-sizes>
For $k$ with $n <= 2 k$ and $4 k <= 3 n + 3$, that is
$ceil(n\/2) <= k <= ceil(3 n\/4)$, let $F_k$ be the fraction of valid
$k$-sets and $E_k$ be expectation on uniform valid $k$-sets. The
sequence $F_k$ is nondecreasing, by exposing elements in a random order.
Write $p_0 = k\/n$ and $p_j = p_0 + j\/s$ for $j = -2, -1, 1, 2$. As
$s >= 32$, all these rates lie in $[1\/3, 1)$, and $p_(-2) >= 1\/2 - 2\/s$.

#lemma[4.3][Fixed-size second moment][Let $n >= 2^(65536)$ and let $k$ be in the range above. Then $E_k B^2 <= n\/8$.]

#proof[#emph[Step 1: $H <= 4 F_k$ on $[p_(-2), p_2]$.] By Lemma 4.2,
$ln H$ increases by at most $3 U dot.op 4\/s <= 1\/64 <= 1\/2$ across this
interval, using Lemma 4.1(iv). So $H\(p\) <= e^(1\/2) H\(p_(-2)\) <= 2 H\(p_(-2)\)$
there. Next compare the product measures at $p = p_(-2)$ and
$p_* = p_(-1)$. From $p <= p_* e^(\(p - p_*\)\/p_*)$ and
$1 - p <= \(1 - p_*\)e^(\(p_* - p\)\/\(1 - p_*\))$, the probability of each
set $S$ under $p$ is at most its probability under $p_*$ times
$exp(\(p_* - p\)\(n p_* - |S|\)\/\(p_*\(1 - p_*\)\))$. For $|S| > k$ we have
$\(p_* - p\)\(|S| - n p_*\) >= \(1\/s\)\(s + 1\) >= 1$, and
$p_*\(1 - p_*\) <= 1\/4$, so this factor is at most $e^(-4)$. Hence
$Pr_p\(S thin upright("valid")\, |S| > k\) <= e^(-4) H\(p_*\) <= H\(p\)\/2$.
Also $Pr_p\(S thin upright("valid")\, |S| <= k\) <= F_k$, because $F_j <= F_k$
for $j <= k$. Therefore $H\(p_(-2)\) <= 2 F_k$, and $H <= 4 F_k$ on the
whole interval.

#emph[Step 2: short witnesses survive growth.] Let $B_s\(S\)$ count the
essential elements with a witness of size at most $M$, and put
$S_k = F_k E_k\[B_s^2\]$. Let $k <= r <= k + 3 s$. Grow a uniform
$k$-set to a uniform $r$-set by adding random unused elements. A valid
set stays valid. For an ordered pair counted by $B_s^2$, fix witnesses.
The pair stays counted unless a new element lands in the union of the
two witnesses, which has at most $2 M$ elements. As
$r <= 7 n\/8$, each new element lands there with probability at most
$2 M\/\(n - r\) <= \(s\/48\)\/\(n\/8\) = 1\/\(6 s\)$ by Lemma 4.1(ii). So the
pair survives with probability at least $1 - \(r - k\)\/\(6 s\) >= 1\/2$,
and $S_r >= S_k\/2$.

#emph[Step 3: a rate with a controlled second moment.] By the mean value
theorem there is $p in \(p_1, p_2\)$ with
$H''\(p\) = s\(H'\(p_2\) - H'\(p_1\)\) <= s H'\(p_2\)$. By the identities above,
Step 1, and Lemma 4.2,

$ H\(p\)E_p\[B^2\] = p^2 H''\(p\) + H\(p\)E_p\[B + 2 C\] <= s dot.op 3 U dot.op 4 F_k + 4 F_k\(U + 2 V\) . $

#emph[Step 4: the same rate sees size $k$.] At this $p$ we have
$k + s <= n p <= k + 2 s$. By Chebyshev's inequality, the binomial rank
lies in $[k, k + 3 s]$ with probability at least $3\/4$. Since $B >= B_s$
and $S_r >= S_k\/2$ on these ranks, $H\(p\)E_p\[B^2\] >= \(3\/8\)S_k$.
Steps 3 and 4 give
$S_k <= \(32 s U + \(32\/3\)\(U + 2 V\)\)F_k <= \(n\/16\)F_k$ by Lemma 4.1(v).

#emph[Step 5: long witnesses.] Let $G_k$ be the fraction of $k$-sets that
are valid and have a test $e$ with $|e| > M$ and $|S inter e| <= 1$. If
this event fails, every witness has size at most $M$ and $B = B_s$.
Otherwise $B^2 <= n^2$. Hence $F_k E_k\[B^2\] <= S_k + n^2 G_k$. At rate
$p_0 >= 1\/2$, Harris's inequality and the union bound over at most $n$
long tests give
$Pr_(p_0)\(S thin upright("valid and the event")\) <= H\(p_0\)W$,
because $Pr\("Bin"\(j, p_0\) <= 1\) <= \(2 j + 1\)2^(-j) <= 8\(M + 1\)2^(-\(M + 1\))$
for $j > M$. The probability that $"Bin"\(n, p_0\) = k$ is at least $T_0$:
the rank $k$ is a mode, and by Chebyshev's inequality at least $3\/4$ of
the mass lies on the $2 ceil(s) + 1$ ranks within $ceil(s)$ of $k$. So
$T_0 G_k <= H\(p_0\)W <= 4 F_k W$, and Lemma 4.1(vi) gives
$n^2 G_k <= \(n\/16\)F_k$.

Combining Steps 4 and 5, $F_k E_k\[B^2\] <= \(n\/16 + n\/16\)F_k$, which is
the claim.]

== Rule out a strict valley
<rule-out-a-strict-valley>
#emph[Proof of Theorem 4.] Write $b_k = E_k B$. If we grow a uniform
valid $k$-set by one uniform unused element, its $B$ cannot increase.
Under this coupling, each valid $(k + 1)$-set $T$ is reached with
probability proportional to $k + 1 - B(T)$, its count of valid
$k$-element predecessors. Writing
$B(k + 1 - B) = b_(k + 1)(k + 1 - B) + (B - b_(k + 1))(k + 1 - b_(k + 1)) - (B - b_(k + 1))^2$
and taking expectation under $E_(k + 1)$ yields

$ frac(E_(k + 1)\[B\(k + 1 - B\)\], E_(k + 1)\[k + 1 - B\]) = b_(k + 1) - frac("Var"_(k + 1)\(B\), k + 1 - b_(k + 1)) . $

Since the coupling cannot increase $B$, the left-hand side is at most
$b_k$, and hence

$ b_(k + 1) - b_k lt.eq frac("Var"_(k + 1)\(B\), k + 1 - b_(k + 1)) < 1 $

for consecutive ranks in the range of Lemma 4.3. Indeed, for $k + 1$ in
this range Lemma 4.3 gives $E_(k + 1) B^2 <= n\/8$, so
$"Var"_(k + 1)(B) <= n\/8$ and $b_(k + 1) <= sqrt(n\/8)$, giving
$k + 1 - b_(k + 1) >= n\/2 - sqrt(n\/8) > n\/8 >= "Var"_(k + 1)(B)$ for
all $n >= 1024$. Counting the same additions gives
$a_(k + 1)\(k + 1 - b_(k + 1)\)=\(n - k\)a_k$. Thus the sign of
$a_(k + 1) - a_k$ is the sign of $b_(k + 1) -\(2 k + 1 - n\)$. In the
middle range the latter quantity strictly decreases with $k$, since the
subtracted term increases by $2$. The sign cannot go from negative to
positive there.

Below $ceil.l n\/2 ceil.r$, upward closure gives $a_(k + 1) gt.eq a_k$.
From $k gt.eq ceil.l 3 n\/4 ceil.r$ the sequence is nonincreasing. For
the last claim, a uniform $k$-set misses a test $e$ with probability at
most $4^(-|e|)$. A missed test permits at most $|e|$ one-element
repairs. The union bound for misses and repairs gives
$a_k gt.eq binom(n, k)\(1 - sum_e 4^(-\|e\|)\)$ and at most
$binom(n, k) sum_e\|e\|4^(-\|e\|)$ one-element repairs in all. Since
$\(x + 1\)4^(-x)$ decreases for $x >= 1$, Lemma 4.1(vii) gives
$sum_e\(\|e\|+ 1\)4^(-\|e\|) lt.eq n\(ell + 1\)4^(- ell) <= 1$, so the
repair count is at most $a_k$. Counting all valid additions gives
$\(k + 1\)a_(k + 1) lt.eq\(n - k + 1\)a_k lt.eq\(k + 1\)a_k$. This shows
that $(a_k)$ has no strict valley, so it is unimodal. #qed

#emph[Proof of Theorem 1.] Let $G$ have order $n >= 2^(65536)$ and
minimum degree $delta$. The total dominating sets are the sets that hit
the at most $n$ distinct open neighborhoods, of size at least $delta$.
The ordinary dominating sets hit the at most $n$ distinct closed
neighborhoods, of size at least $delta + 1$. Theorem 4 therefore gives
$U_t\(n\) <= ceil(1\/2 log_2 n + log_2 log_2 n + 12)$ and
$U_o\(n\) <= ceil(1\/2 log_2 n + log_2 log_2 n + 11)$. Conversely, for
each polynomial, Theorem 2 supplies a graph of order $n$ and minimum
degree $d$ with a nonunimodal polynomial, so each threshold is at least
$d + 1 > 1\/2 log_2 n + log_2 log_2 n - C$ for all large $n$. #qed

#emph[Remark.] Every inequality of Lemma 4.1 holds for all sufficiently
large $n$, so the proof is asymptotic in nature. The cutoff $2^(65536)$
is a coarse explicit choice that keeps the numerical proof in
`LogarithmicUpper.lean` short; no attempt was made to optimize it.

= Exact finite witnesses
<exact-finite-witnesses>
#result[5][Finite counterexamples][For each minimum degree in $\{3, 5, 10, 12\}$ and each of the two polynomials, there are connected split and connected bipartite graphs of that minimum degree with a strict valley.]

#emph[Notation for Section 5.] In this section $m$, $p$, $q$, $b$, and
$C$ are the parameters and the clause count of the cyclic family. The
symbols $A$, $F$, $B$, $H$, $kappa$, $v$, $R$, $E$, and $M_(u w)$ are local
abbreviations for polynomials and numbers defined below; $B$ and $H$ are
unrelated to Sections 3 and 4.

#emph[Proof of Theorem 5.] A simpler cyclic block graph gives smaller
finite certificates. Use $m >= 2$
blocks on each side, $p$ singleton bundles in every left block, and $q$
bundles of width $b$ in every right block. Join right block $i$ to left
blocks $i$ and $i + 1$ modulo $m$. Use the split and bipartite
realizations above, with $d = b + 1$ and no extra padding. There are
$C = 2 m p q$ clauses. The split order is $C + m\(p + b q\)$, and the
bipartite order is larger by $b + 2$. The first table gives indices for
total domination.

#figure(
  caption: [Original cyclic witnesses for total domination. All eight graphs also witness nonunimodality for ordinary domination (see Section 5.1).],
  text(size: 9.7pt)[#table(
    columns: (0.85fr, 0.8fr, 0.9fr, 1.25fr, 2.1fr),
    align: (left, right, right, center, center),
    table.header([Graph], [Degree], [Order], [$\(m\,p\,q\,b\)$], [Strict valley indices],),
    table.hline(),
    [Split], [3], [196,800], [$\(80\,22\,53\,2\)$], [$\(99280\,99547\,99813\)$],
    [Bipartite], [3], [196,804], [$\(80\,22\,53\,2\)$], [$\(99282\,99549\,99816\)$],
    [Split], [5], [301,895], [$\(55\,15\,161\,4\)$], [$\(151360\,151744\,152128\)$],
    [Bipartite], [5], [301,901], [$\(55\,15\,161\,4\)$], [$\(151363\,151747\,152131\)$],
    [Split], [10], [59,071,430], [$\(170\,20\,7091\,9\)$], [$\(29537415\,29541873\,29546331\)$],
    [Bipartite], [10], [59,071,441], [$\(170\,20\,7091\,9\)$], [$\(29537421\,29541878\,29546336\)$],
    [Split], [12], [768,434,821], [$\(413\,23\,32642\,11\)$], [$\(384222160\,384237896\,384253632\)$],
    [Bipartite], [12], [768,434,834], [$\(413\,23\,32642\,11\)$], [$\(384222167\,384237903\,384253639\)$],
  )],
  kind: table,
)

These parameters are compressed graph descriptions. The search does not
certify minimal order. It uses floating-point estimates to select
candidates. The verification uses directed rational bounds. In degree 3,
a separate FLINT integer computation verifies the split valley by exact
pure counts and an exact residual mass.

For the transfer formula, put $A =\(1 + x\)^p$, $F = x^p$,
$B =\(1 + x\)^(b q)$ and $H =\(\(1 + x\)^b - 1\)^q$. Track whether each
left block is full. The polynomial on the variables is

$ op("tr")(mat(delim: "(", \(A - F\)H, \(A - F\)H; F H, F B)^(#h(-0.167em) m)) . $

A right block can have an empty bundle only if both adjacent left blocks
are full. This gives the matrix entries with current block as row and
next block as column. Multiply by $\(1 + x\)^C$ in the split version. In
the bipartite version multiply by
$\(1 + x\)^(C + 1)\(\(1 + x\)^d - 1\)$. Direct subset enumeration checks
both polynomials on small graphs.

The pure families require all singleton vertices to be selected, or all
right bundles to be nonempty, respectively. Their variable polynomials
are $\(F B\)^m$ and $\(A H\)^m$, with intersection $\(F H\)^m$. At
$x = 1$ divide each entry of the matrix by $F B$. With
$kappa =\(1 - 2^(- b)\)^q$ and $v = 2^p kappa$, the result is

$ mat(delim: "(", v - kappa, v - kappa; kappa, 1) . $

Divide this by $max\(1\,v\)$. Its $m$-th power has trace equal to the
total mass divided by the larger pure mass. The two relative pure masses
are $\(1\/max\(1\,v\)\)^m$ and $\(v\/max\(1\,v\)\)^m$. The relative
intersection mass is $\(kappa\/max\(1\,v\)\)^m$. The verifier `local_bounds.py`
encloses these masses with directed rational arithmetic, bounds the
point probabilities of the pure families and the error terms via a
grouped Fourier local-limit inequality, and compares the resulting
lower bounds at the outer indices against the upper bound at the middle
index. Larger examples are also checked by comparing three equal-width
window masses using Bernstein's inequality @bernstein (Corollary 2.11,
p. 38) and a geometric bound on mixed-status residual words. Appendix A
gives the explicit error bounds, rounding intervals, and Lean
complex-ball parameters for all verification methods.

The full integer polynomial is computed only on the small graphs used
to check the formulas. The larger graph checks compare directed rational
bounds on selected coefficients or window masses. The optional integer
check in `verify.py` compares explicit FLINT integer bounds at the three
split indices for minimum degree 3. From `verification/` in the
supplement (Section 7), run:

```sh
set -o pipefail
uv run --with python-flint==0.9.0 python -B verify.py --integer-check \
  | diff - certificates.txt
```

The script `scan.py` performs the floating-point parameter search; its
safety factor yields larger parameters than the certified tables.

== Smaller finite witnesses
<smaller-finite-witnesses>
The next table gives smaller examples in the same cyclic family. For
ordinary domination, the verifier also certifies all eight graphs
in the first table. Five use the same indices. The degree-three split
and bipartite graphs use $(99300,99493,99790)$ and $(99302,99495,99792)$,
respectively. The degree-ten bipartite graph uses
$(29537421,29541879,29546337)$.

A floating-point search suggested the graph
parameters and indices near the two local maxima and the minimum
between them. The coefficient bounds give strict inequalities at the
listed indices.

#figure(
  caption: [Smaller cyclic witnesses for total and ordinary domination. The search covered both graph types for total domination and split graphs for ordinary domination.],
  text(size: 9.7pt)[#table(
    columns: (1.25fr, 0.58fr, 0.93fr, 1.23fr, 2.04fr),
    align: (left, right, right, center, center),
    table.header([Polynomial, graph], [Degree], [Order], [$\(m\,p\,q\,b\)$], [Strict valley indices]),
    table.hline(),
    [Total, split], [3], [167,280], [$\(68\,22\,53\,2\)$], [$\(84508\,84518\,84792\)$],
    [Total, bipartite], [3], [167,284], [$\(68\,22\,53\,2\)$], [$\(84510\,84520\,84794\)$],
    [Ordinary, split], [3], [169,740], [$\(69\,22\,53\,2\)$], [$\(85733\,85776\,86042\)$],
    [Total, split], [5], [214,071], [$\(39\,15\,161\,4\)$], [$\(107445\,107474\,107834\)$],
    [Total, bipartite], [5], [214,077], [$\(39\,15\,161\,4\)$], [$\(107448\,107477\,107838\)$],
    [Ordinary, split], [5], [230,538], [$\(42\,15\,161\,4\)$], [$\(115707\,115729\,116137\)$],
    [Total, split], [10], [43,368,408], [$\(151\,18\,6382\,9\)$], [$\(21686967\,21690112\,21690440\)$],
    [Total, bipartite], [10], [43,368,419], [$\(151\,18\,6382\,9\)$], [$\(21686973\,21690118\,21690446\)$],
    [Ordinary, split], [10], [39,634,704], [$\(138\,18\,6382\,9\)$], [$\(19820928\,19822078\,19822550\)$],
    [Total, split], [12], [568,160,720], [$\(430\,19\,26965\,11\)$], [$\(284094063\,284094741\,284104808\)$],
    [Total, bipartite], [12], [568,160,733], [$\(430\,19\,26965\,11\)$], [$\(284094069\,284094748\,284104814\)$],
    [Ordinary, split], [12], [592,362,375], [$\(375\,21\,29804\,11\)$], [$\(296190643\,296201980\,296202343\)$],
  )],
  kind: table,
)

For the ordinary split polynomial, let $u$ and $w$ be the numbers of
unselected singletons in two consecutive left blocks. A right bundle
between those blocks has $2p$ clauses. All are free if the bundle is
nonempty. If it is empty, $u + w$ clauses are forced. The polynomial is
$op("tr") (M^m)$ with $0 <= u,w <= p$ and

$ M_(u w) = binom(p, u) x^(p-u)
  [((1+x)^b-1)(1+x)^(2p) + x^(u+w)(1+x)^(2p-u-w)]^q . $

A nonempty variable selection dominates the clique. When the variable
selection is empty, the forced clauses dominate it because every
variable vertex has a clause neighbor.

Write $D_s\(x\)$ for the ordinary split polynomial. For the ordinary
bipartite graph use the relaxed polynomial
$R\(x\) = \(\(1+x\)^(d+1)-1\) D_s\(x\)$. The extra factor counts a nonempty
anchor choice with a free dummy, or a selected dummy with no anchor.
The ordinary bipartite polynomial is

$ R\(x\) - x^C \(\(1+x\)^d-1-x^d\) - E\(x\), $

where the explicit subtraction removes the cases with a proper
nonempty anchor choice and no selected variable or dummy. The
polynomial $E(x)$ counts the anchor-free selections that leave an
unselected variable undominated. Fix the variable selection and one
unselected variable. If any adjacent clause is forced, the variable
is dominated. Otherwise all its adjacent clauses are free. The
fraction that omit all of them is $2^(-2q)$ for a singleton and
$2^(-2p)$ for a vertex of a right bundle. The union bound gives

$ 0 <= [x^k] E(x) <= E(1) <= (m p 2^(-2q) + m b q 2^(-2p)) D_s\(1\) . $

For the coefficient calculation, divide by the constant
$2^(C + m b q)$ for split graphs (times $2\(2^d - 1\)$ for bipartite
graphs) and apply a
roots-of-unity Fourier filter with outward-rounded Arb and Acb balls,
bounding alias tails and omitted frequencies analytically (see
Appendix A for the exact formulas and parameters of both the primary
calculation and the second grid calculation, as well as the Lean
complex-ball evaluation). The upper endpoint at the middle index must
lie below both outer lower endpoints. To reproduce the original ordinary
and smaller certificates, and the second grid calculation for all 28
examples, run from `verification/`:

```sh
set -o pipefail
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --certify --smaller
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --grid-check | diff - grid-certificates.txt
```

== Certified margins
<certified-margins>
Table 3 lists all 28 certified coefficient comparisons and the two
supplementary window comparisons. The method column states how Lean
certifies each strict valley. #emph[Integer] means exact integer bounds
on the three coefficients, #emph[Grid] means the complex-ball Fourier
grid of Appendix A.3, and #emph[Window] means the window-mass comparison
of Appendix A.3. For the 28 coefficient comparisons, the last two columns
copy the bounds printed by the second grid calculation in
`grid-certificates.txt`: the smaller of the two outer lower bounds and
the middle upper bound, after division by the normalization constant of
Appendix A.3, in units of $10^(-12)$. For the two window comparisons they
copy the relative window masses in `certificates.txt`. Lean recomputes
its own margins from the graph and grid parameters and does not read
these files.

#figure(
  placement: auto,
  caption: [All certified comparisons. T = total, O = ordinary, S = split, B = bipartite. Rows marked $dagger$ are the smaller witnesses of Table 2. For the window rows, the index column gives the three windows of length $w$ by their first indices.],
  text(size: 7.9pt)[#table(
    columns: (auto, auto, auto, auto, auto, auto, auto),
    align: (left, right, right, left, left, right, right),
    inset: (x: 3pt, y: 3.2pt),
    column-gutter: 5pt,
    table.header([Case], [Deg.], [Order], [Valley indices], [Method], [Outer $>=$], [Middle $<=$]),
    table.hline(),
    [T S], [3], [196,800], [99280, 99547, 99813], [Integer], [1919343438], [1900139273],
    [T B], [3], [196,804], [99282, 99549, 99816], [Integer], [1919067320], [1899945197],
    [O S], [3], [196,800], [99300, 99493, 99790], [Integer], [1942162883], [1880935472],
    [O B], [3], [196,804], [99302, 99495, 99792], [Integer], [2080770898], [2015295936],
    [T S], [5], [301,895], [151360, 151744, 152128], [Integer], [1553426508], [1437221635],
    [T B], [5], [301,901], [151363, 151747, 152131], [Integer], [1553367820], [1437129195],
    [O S], [5], [301,895], [151360, 151744, 152128], [Grid], [1653112709], [1645091949],
    [O B], [5], [301,901], [151363, 151747, 152131], [Grid], [1678160228], [1671555853],
    [T S], [10], [59,071,430], [29537415, 29541873, 29546331], [Grid], [108854904], [106353198],
    [T B], [10], [59,071,441], [29537421, 29541878, 29546336], [Grid], [108857191], [106353464],
    [O S], [10], [59,071,430], [29537415, 29541873, 29546331], [Grid], [111572060], [108168338],
    [O B], [10], [59,071,441], [29537421, 29541879, 29546337], [Grid], [111614525], [108221112],
    [T S], [12], [768,434,821], [384222160, 384237896, 384253632], [Grid], [31293191], [30798045],
    [T B], [12], [768,434,834], [384222167, 384237903, 384253639], [Grid], [31293379], [30798050],
    [O S], [12], [768,434,821], [384222160, 384237896, 384253632], [Grid], [31375346], [31032601],
    [O B], [12], [768,434,834], [384222167, 384237903, 384253639], [Grid], [31378843], [31036402],
    table.hline(stroke: 0.4pt),
    [T S $dagger$], [3], [167,280], [84508, 84518, 84792], [Grid], [2232293797], [2232270045],
    [T B $dagger$], [3], [167,284], [84510, 84520, 84794], [Grid], [2232293285], [2232270564],
    [T S $dagger$], [5], [214,071], [107445, 107474, 107834], [Grid], [1967358909], [1966964945],
    [T B $dagger$], [5], [214,077], [107448, 107477, 107838], [Grid], [1967356971], [1966966796],
    [T S $dagger$], [10], [43,368,408], [21686967, 21690112, 21690440], [Grid], [139146253], [139138364],
    [T B $dagger$], [10], [43,368,419], [21686973, 21690118, 21690446], [Grid], [139146252], [139138364],
    [T S $dagger$], [12], [568,160,720], [284094063, 284094741, 284104808], [Grid], [45769669], [45769280],
    [T B $dagger$], [12], [568,160,733], [284094069, 284094748, 284104814], [Grid], [45769669], [45769280],
    [O S $dagger$], [3], [169,740], [85733, 85776, 86042], [Grid], [2206371824], [2204645780],
    [O S $dagger$], [5], [230,538], [115707, 115729, 116137], [Grid], [1965060532], [1964903149],
    [O S $dagger$], [10], [39,634,704], [19820928, 19822078, 19822550], [Grid], [159401228], [159388138],
    [O S $dagger$], [12], [592,362,375], [296190643, 296201980, 296202343], [Grid], [38117476], [38117422],
    table.hline(stroke: 0.4pt),
    [T S], [5], [4,664,621], [2334627, 2338667, 2342707; $w = 4039$], [Window], [0.379403], [0.377044],
    [T S], [10], [1,008,246,932], [504116217, 504177337, 504238457; $w = 61117$], [Window], [0.380274], [0.380140],
  )],
  kind: table,
)

The window rows use the parameters $\(m\,p\,q\,b\) = \(377\,23\,247\,4\)$
and $\(1793\,26\,9218\,9\)$, respectively. In every row the outer bound
exceeds the middle bound, so the comparisons certify all graphs of
Tables 1 and 2. This completes the proof of Theorem 5. #qed

#emph[Remark (trust boundary).] Each of the 28 coefficient comparisons
and the two window comparisons reduces in Lean to one decidable
arithmetic check evaluated by `native_decide` (each window check is a
conjunction of four integer inequalities). Lean proves all error bounds and all
implications from these inequalities to the graph statements. So
Theorem 5, and the tenfold blow-up example of Section 6.1 that reuses
one of its certificates, also rely on Lean's compiler and runtime for
these 30 evaluations. The Lean proofs of Theorems 1--4 and 6--8 use only
the standard axioms. The Python checks in
`verification/` are independent and are not inputs to the Lean proofs.

= Graph operations
<graph-operations>
#emph[Notation for Section 6.] Here $t$ is the multiplicity of a
blow-up. The subscript of $D_t$ always means total domination, not the
multiplicity $t$. In Theorem 6, $M$ is a number of
tests. In Theorem 7, the symbols $a$, $b$, $d$, $m$, $K$, $c\(t\)$, and
$Delta$ have their meanings from Section 2.

== Independent blow-ups
<independent-blow-ups>
Put $Y_t =\(1 + x\)^t - 1$. Replacing
every vertex by $t$ independent twins gives

$ D_t\(G\[E_t\]\,x\)= D_t\(G\,Y_t\)\,#h(2em) delta\(G\[E_t\]\)= t thin delta\(G\). $

A vertex in a fiber has a selected neighbor exactly when the projection
of the selection meets the open neighborhood of that fiber's base
vertex. Each occupied fiber gives the factor $Y_t$. This proves the
identity, including graphs with isolated vertices.

#result[6][Finite central mode criterion][Suppose $M$ tests on an $n$-element set each have
size at least $ell$, and $M(ell+1) <= 2^ell$. Then the hitting-set polynomial has a mode at $ceil(n\/2)$.]

#emph[Proof.] At each rank
$k >= ceil(n\/2)$, a uniform $k$-set misses a test of size $s$ with
probability at most $2^(-s)$. Each additional excluded element reduces
the number of choices by at least half. Charge one miss and at most
$s$ repairs to each missed test. Since $(s+1)2^(-s)$ is nonincreasing,
the number of invalid sets plus the number of repairs is at most

$ binom(n,k) M(ell+1)2^(-ell) <= binom(n,k). $

Thus the number of repairs is at most $a_k$. The addition count from
the upper bound gives $a_(k+1) <= a_k$. Upward closure gives the reverse
inequality below the center. Hence $ceil(n\/2)$ is a mode. #qed

A strict valley need not survive a blow-up. The split witness of order
196,800 has a strict valley. Its tenfold independent blow-up has order
1,968,000 and minimum degree $30$. For its open neighborhoods,
$1968000 dot.op 31 = 61008000 < 2^30$. The finite criterion gives a
unimodal total domination polynomial with a mode at 984,000. In general,
a nonunimodal blow-up of order $N$ must satisfy
$t delta\(G\)lt.eq 1 / 2 log_2 N + log_2 log_2 N + O\(1\)$ by the upper
bound above.

#result[7][Growing independent blow-ups][For every $t >= 14$, there is a connected bipartite $t$-fold independent blow-up of minimum degree $3t$ with a nonunimodal total domination polynomial and order $Theta(4^(3t))$.]

#proof[Put $d = 3 t >= 42$, $a = t = floor(d\/3)$, and $b = 2 t = d - a$.
Take the bipartite construction of Section 2 with these widths, $t$
copies of every clause, $d = 3 t$ anchors, $t$ dummies, and

$ m = K(floor(t dot.op 2^(3 t)\/(3 t)^2) + 1) = K(floor(2^(3 t)\/(9 t)) + 1) >= K >= 80 $

blocks. This graph is the $t$-fold independent blow-up of the graph
$G_0$ with bundle widths $1$ and $2$, one vertex per clause, three
anchors, and one dummy, built from the same $J$ and bundle counts. A
width-$1$ or width-$2$ bundle becomes a width-$t$ or width-$2 t$ bundle,
each clause vertex becomes $t$ copies adjacent to the same $3 t$ variable
vertices, and the three anchors and the dummy become $3 t$ anchors and
$t$ dummies. The graph $G_0$ is connected and bipartite with minimum
degree $3$, so the blow-up is connected and bipartite with minimum
degree $3 t$ by the identity above.

Every constant of Theorem 3 carries over. As $a = t >= 14$ and
$b = 2 t >= 28$, Lemma 2.1 applies. As $m >= 80$, Lemma 2.2 gives
bundle counts with at least $2\/5$ of the valid variable selections in
each family. Lemma 2.3 gives $Delta >= 100 m d = 300 m t$ and drift at
most $Delta\/32$. The clause copies and dummies are free fair choices,
and the nonempty anchor choice on $3 t$ anchors has variance at most
$3 t\/4$, so every fiber has variance at most $n\/2$. By Lemma 2.5 with
$t$ copies, $m t 2^(3 t) <= n <= m(c(t) + t)2^(3 t) <= K m t 2^(3 t)$,
where $c(t) + t <= K t$. Because $(3 t)^2 <= 2^(3 t) <= t dot.op 2^(3 t)$,
the choice of $m$ gives $K t 2^(3 t) < m(3 t)^2 <= 2 K t 2^(3 t)$.
Combining these estimates gives
$K t^2 4^(3 t) <= n(3 t)^2 <= 2 K^2 t^2 4^(3 t)$, that is,
$K 4^(3 t) <= 9 n <= 2 K^2 4^(3 t)$, and also
$n <= K m t 2^(3 t) <= m(m(3 t)^2) = (m d)^2$. Hence
$8192 n <= (100 m d)^2 <= Delta^2$, so
$n\/2 <= \(Delta\/32\)^2\/16$. Adding the common mean $nu >= 0$ of the
clause, dummy, and anchor choices shifts both centers equally, and Lemma
2.4 gives a strict valley. The order is $Theta(4^(3 t))$, so $t$ grows
proportionally to the logarithm of the order.]

== Clique blow-ups
<clique-blow-ups>
Write $I\(P\)$ for the isolated vertices of
$G\[P\]$. A projection $P$ must ordinarily dominate $G$. A selected
fiber whose vertex lies in $I\(P\)$ must have at least two chosen
vertices. All other selected fibers need only be nonempty. Hence

$ D_t\(G\[K_t\]\,x\)= sum_(P thin upright("ordinarily dominates") thin G) Y_t^(\|P\|-\|I\(P\)\|)\(Y_t - t x\)^(\|I\(P\)\|)\,#h(2em) delta\(G\[K_t\]\)= t delta\(G\)+ t - 1 . $

The isolate factor explains why the independent composition formula does
not give the clique polynomial. For example, take $G = K_2$, $t = 2$.
The independent blow-up has polynomial $4 x^2 + 4 x^3 + x^4$, and the
clique blow-up has $6 x^2 + 4 x^3 + x^4$. A related clique calculation
for a complete base graph $K_m\[K_n\]$ is in Alikhani and Jafari
@alikhani-jafari (Theorem 2.8). That result does not give a general
clique blow-up formula.

== Prisms and multiple valleys
<prisms-and-multiple-valleys>
If $H$ is bipartite, the two sides of
$K_2 class("binary", square.stroked.small) H$ each project bijectively onto $V\(H\)$.
Under these projections the neighbors of a prism vertex map to its base
vertex and the base neighbors. Thus selections on each side must
ordinarily dominate $H$, independently, and

$ D_t\(K_2 class("binary", square.stroked.small) H\,x\)= D\(H\,x\)^2\,#h(2em) delta\(K_2 class("binary", square.stroked.small) H\)= delta\(H\)+ 1 . $

This identity is due to Latheeshkumar @latheeshkumar2017 (Theorem 5.2.1).

Here is a finite sufficient condition for two separated strict valleys. Suppose
each of $[x,x+w]$ and $[y,y+w]$ contains at least $9\/20$ of the ordinary
dominating sets by size, where $x,y,w$ are nonnegative integers and
$x+4w+1 < y$. In the square, the three intervals of length $2w+1$
starting at $2x,x+y,2y$ receive fractions at least $81\/400,162\/400,81\/400$,
respectively, by pairing sets from the two original intervals.
Pairs with at least one set outside the original intervals have fraction
at most $1-(9\/10)^2=76\/400$. Between each two consecutive sum intervals
there is room for another interval of the same length. Only those
outside pairs can contribute to either intervening interval. Thus the
three maxima and two intervening minima give two separated strict valleys with a
common central peak.

#result[8][Two valleys in a prism][For every sufficiently large even $N$, there is a connected bipartite prism of order $N$ and minimum degree $1/2 log_2 N + log_2 log_2 N + O(1)$ whose total domination polynomial has two separated strict valleys.]

#emph[Proof.] Take the bipartite ordinary witness $H$ of order $n$ from
Section 3.
Set $x=floor(mu_R-Delta\/10)_+$, $y=floor(mu_L-Delta\/10)_+$ and
$w=floor(Delta\/5)+1$, where the subscript truncates negative values
to zero. Each interval contains every nonnegative integer size within $3 Delta\/32$
of its mean: for $c in {mu_R, mu_L}$ the left end is at most
$max(c - 3 Delta\/32, 0)$, and the right end satisfies
$floor(c - Delta\/10)_+ + floor(Delta\/5) + 1 >= floor(c + Delta\/10) >= floor(c + 3 Delta\/32)$
(using $floor(a) + floor(b) + 1 >= floor(a + b)$ when $c > Delta\/10$,
and $c + Delta\/10 <= Delta\/5$ otherwise). For $Delta >= 64$, we have $x <= mu_R$,
$y > mu_L-Delta\/10-1$ and $4w+1 <= 4 Delta\/5+5$, so $x+4w+1 < y$.
The ordinary lower bound gives the required fraction $9\/20$ in both
intervals.

The prism is connected and bipartite. It has order $N=2n$ and minimum
degree $d+1$. Changing $n$ to $2n$ changes the logarithmic expression by
at most $3\/2$ for $n >= 2$. Together with the upper bound this gives

$ delta(K_2 class("binary", square.stroked.small) H)=1/2 log_2 N+log_2 log_2 N+O(1) $

with two separated strict valleys. #qed

Section 8 of MacKenzie @paper1 combines
Latheeshkumar's identity @latheeshkumar2017 with other results to give
many valleys. A related ordinary-domination construction appears in the
anonymous Evidence Press preprint @evidence-press (Theorem 1.4(i) and
Section 7).

== Complete bipartite graphs
<complete-bipartite-graphs>
A total dominating set meets both
sides, so the polynomial for $K_(r\,s)$ is $Y_r Y_s$. Both factors have
log-concave coefficients and contiguous support. The convolution of such
sequences is log-concave, so this family gives no strict valleys.

= Formalization and reproducibility
<formalization-and-reproducibility>
#pdf.attach("supplement.zip")
The PDF attachment `supplement.zip` contains the Lean proofs, verification scripts, certificates, and manuscript sources. Save the attachment, extract it, and follow the instructions in `README.md`. The repository #link("https://github.com/xyzzyy/domination-unimodality-threshold") mirrors the attached `supplement.zip`.

The accompanying Lean project (`mathlib/`, pinned to Lean `v4.36.0` and
Mathlib revision `fc4f59e`) proves both thresholds, the graph
classifications, the unpadded order bounds, the finite central-mode
criterion, the blow-up results, and the two-valley prism theorem using
only standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`). The audit script `Audit.lean` confirms that the entry
point imports all 132 proof files, directly or transitively, and checks 2,871 theorem declarations
across 133 modules: 2,820 depend only on the standard axioms, and the
remaining 51 depend on the 30 distinct `native_decide` comparisons below.

The 28 finite coefficient comparisons are split by method: six use exact
integer bounds (the four original degree-three cases and the original
total degree-five pair), while the other 22 use the complex grid method
in Lean. Two additional total split examples use grid interval
comparisons for the window masses. Table 3 lists all 30. Each of these
concrete comparisons reduces to one decidable arithmetic check
evaluated with Lean's native evaluator (`native_decide`; each window
check is a conjunction of four integer inequalities), while all
surrounding error bounds and graph reductions are proved in Lean. These finite proofs
therefore also rely on Lean's compiler and runtime for those
evaluations; this is the only trusted step outside the Lean kernel. The tenfold blow-up example reuses the
original degree-three split certificate and adds no new native comparison
of its own.

The lemmas of Sections 2 and 4 correspond to the following Lean
statements:

#[
  #set par(justify: false)
  - Lemma 2.1: `NearBundleTarget.lower_count`, `NearBundleTarget.upper_count`, `bundleBadRatio_bounds`, and `bundleMeanGap_perWidth`.
  - Lemma 2.2: `exists_roundedHardPhases` and `exists_hardPhaseMass`.
  - Lemma 2.3: `hardStatus_moments`, `selectedBlock_badVariance_le`, and `statusSizeMean_phase_separation`.
  - Lemma 2.4: `lowerWindow_mass_of_conditional` and `strictValley_of_phase_window_counts`.
  - Lemma 2.5: `Unpadded.clause_min`, `expanderCore_order_bound`, and `Unpadded.order_upper`.
  - Lemma 4.1: `logarithmic_upperBoundParameters`.
  - Lemma 4.2: `weightedEssential_le`, `weightedObstructingPairs_le`, and `bernoulliMass_growth`.
  - Lemma 4.3: `middle_moment_le`.
  - Section 3 variance bound $4 n$: `softY_secondMoment_le` together with the four estimates in `OrdinaryLowerBound.lean`.
]

The general local estimates also have Lean proofs using only standard
axioms: `LocalLimit.lean` and its dependencies prove the grouped local
error bound and the rounded density interval stated in Appendix A;
`Bernstein.lean` proves the one-sided and rational Bernstein bounds; and
`CyclicResidual.lean` proves the mixed-status residual bound
$m^2 kappa\/\(1 - m^2 kappa\)$ (where $kappa = \(1 - 2^(-b)\)^q$). These prove the general estimate statements and
do not replay the Python evaluations for the concrete witnesses.

The Python scripts are independent checks rather than inputs to the Lean
proofs. They are in `verification/`: `local_bounds.py` and `verify.py`
use directed rational arithmetic, `ordinary.py` uses Arb and Acb balls
with different grid parameters from the Lean grid proof, and `scan.py`
performs the floating-point parameter searches. To replay all saved
certificates from `verification/` with `uv` (`python-flint==0.9.0` and
NumPy), run:

```sh
set -o pipefail
uv run --with python-flint==0.9.0 python -B verify.py --integer-check \
  | diff - certificates.txt
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --certify --smaller
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --grid-check | diff - grid-certificates.txt
```

See `mathlib/README.md` in the supplement for the full theorem
inventory, proof dependencies, and scope of each method.

= Open problems
<open-problems>
Several natural questions remain open:

1. #strong[Additive constants.] Determine the optimal additive bounds in
   $U_o\(n\) = 1 / 2 log_2 n + log_2 log_2 n + O(1)$ and
   $U_t\(n\) = 1 / 2 log_2 n + log_2 log_2 n + O(1)$. The gap between our
   upper-bound constants ($+11$ and $+12$) and the negative constant
   $-C$ from the expander construction is currently large.
2. #strong[Comparison between the two thresholds.] How close are
   $U_o\(n\)$ and $U_t\(n\)$? In particular, is $U_o\(n\) - U_t\(n\)$
   eventually constant, or even equal to $0$ or $-1$ for all
   sufficiently large $n$?
3. #strong[Arbitrarily many separated strict valleys at the threshold scale.] For
   every fixed integer $r >= 2$, does there exist a connected bipartite
   (or split) graph of every sufficiently large order $n$ with minimum
   degree $1 / 2 log_2 n + log_2 log_2 n - O_r\(1\)$ whose ordinary or
   total domination polynomial has at least $r$ separated strict valleys?
   Theorem 8 handles $r = 2$ for total domination at even orders.
4. #strong[Minimum witness orders and small $n$.] Determine the least
   minimum degree forcing unimodality at small orders $n$, and the
   smallest orders of nonunimodal graphs at prescribed minimum degrees
   (including smaller ordinary bipartite examples, which were not
   searched in Section 5.1).
5. #strong[General hitting-set threshold.] Theorem 4 assumes at most $n$
   tests on an $n$-element ground set and establishes the explicit cutoff
   $n >= 2^(65536)$. Determining the sharp dependence on the number of
   tests $M$ when $M$ differs significantly from $n$, and reducing the
   explicit cutoff on $n$, remain open.

#set heading(numbering: "A.1")
#counter(heading).update(0)
= Verification bounds for finite certificates
<appendix-verification-bounds>
This appendix collects the explicit enclosure bounds and parameters used
by `local_bounds.py`, `ordinary.py`, and the Lean grid formalization for
the finite witnesses in Section 5. The symbols in this appendix are
local. In particular $V$ is a total variance, $A_3$ and $B_4$ are the
grouped bounds called `a` and `b` in `local_bounds.py`, and $s$, $t_0$,
$r_+$, and $r_-$ are grid parameters.

== Directed rational bounds and grouped local limit
<directed-rational-bounds>
In `local_bounds.py`, matrix powers and scalar powers are enclosed with
directed rounding on a dyadic grid with denominator $2^96$. Subtract the
lower bounds on the two pure masses and add the upper bound on their
intersection to get a residual upper bound.

Conditional on either pure family, the size is a sum of independent
terms and fixed contributions. An unconstrained vertex contributes a
fair Bernoulli variable. A nonempty bundle of width $s$ has mean
$s\/\(2\(1 - r_s\)\)$ and variance

$ frac(s, 4\(1 - r_s\)) - frac(s^2 r_s, 4\(1 - r_s\)^2) lt.eq s\/4 . $

A nonempty anchor selection obeys the same formula. Every intersection
or residual configuration has at least $C$ fair choices (or $C + 1$ in
the bipartite version). Thus its largest relative point probability is
bounded by the maximum probability of the corresponding fair binomial
distribution.

Here is the rational point-probability bound used in `local_bounds.py`,
in the grouped form stated in Lean. Consider independent integer random
variables $Y_j$ with finite supports, nonnegative normalized probability
weights $p_j$, means $mu_j$, and variances $v_j$, centered at their
means. Let $F_0$ denote both a set of at least nine fair indices (where
every centered value has absolute value $1\/2$) and its cardinality.
Group the remaining indices by a label $gamma(j)$: for each group $g$,
let $V_g$ be the sum of the variances of the nonfair indices in group
$g$, and suppose every centered value in group $g$ lies in an interval of
length $w_g$. Write $V = sum_j v_j$ for the total variance. Each fair
index contributes $1\/4$ to $V$, so $V gt.eq 9\/4$.

Set $c_0 =\(F_0 - 1\)\/8 gt.eq 1$, and write
$R = sum_j bb(E)\|Y_j - mu_j\|^3\/6$ and $T = sum_j v_j^2\/8$. The
grouped bounds are

$ A_3 = frac(F_0\/8 + sum_g V_g w_g, 6)\,#h(2em) B_4 = frac(F_0\/4 + sum_g V_g w_g^2, 32) . $

Here $R lt.eq A_3$ and $T lt.eq B_4$: a fair index contributes $1\/8$ to
the numerator of $A_3$ and $1\/4$ to that of $B_4$, while a nonfair index in
group $g$ contributes at most $w_g v_j\/6$ to $R$ and at most
$w_g^2 v_j\/32$ to $T$ (since $v_j lt.eq w_g^2\/4$). For $\|t\|lt.eq pi$,
the third-order Taylor remainder for a centered characteristic function
and the second-order remainder for $e^(- v_j t^2\/2)$ bound the
difference of these two factors by $R_j\|t\|^3 + T_j t^4$. Telescoping
the product over the terms leaves all but at most one fair factor in each
term; since every retained fair characteristic factor and corresponding
Gaussian factor has modulus at most $e^(- t^2\/8)$, the difference of the
products is at most $e^(- c_0 t^2)\(R\|t\|^3 + T t^4\)$.

Fourier inversion shows that the point probability multiplied by
$sqrt(2 pi)$ differs from $e^(-\(k - sum_j mu_j\)^2\/\(2 V\))\/sqrt(V)$
by at most

$ frac(A_3, 2 c_0^2) + frac(3 B_4, 4 c_0^2 floor.l sqrt(c_0) floor.r) + frac(1, 3 V\(1 + 9 V\/2\)) . $

The first two terms come from the Gaussian integral bound for
$c_0 gt.eq 1$, with $R$ and $T$ nonnegative. The last term bounds the
Gaussian tail outside $[-pi\,pi]$ after division by $sqrt(2 pi)$, for
$V > 0$, using the half-line tail estimate $e^(- V pi^2\/2)\/\(V pi\)$.

The rounded form is the interval returned by `density_bounds`. Put
$z =\(k - sum_j mu_j\)^2\/\(2 V\)$ and
$sigma = floor(sqrt(V) dot.op 2^48)$, and let $E_19 (-z)$ and $E_18 (-z)$
be the degree-$19$ and degree-$18$ Taylor polynomials of $e^(-z)$. Then
$sqrt(2 pi)$ times the point probability lies between
$max(0\, E_19 (-z)) dot.op 2^48\/(sigma + 1)$ minus the grouped error
(truncated below at $0$) and $E_18 (-z) dot.op 2^48\/sigma$ plus the
grouped error. In `local_bounds.py`, these steps use exact `Fraction`
arithmetic and integer square roots.

For the valley comparison, sum the two pure lower bounds at each outer
index and subtract an upper bound on their intersection coefficient. At
the middle index, sum the two pure upper bounds and the upper bound on
the residual coefficient.

== Mixed-status residual and Bernstein window bounds
<residual-and-bernstein-bounds>
The larger examples verified by `verify.py` compare the masses of three
equal-width windows by Bernstein's inequality @bernstein (Corollary 2.11,
p. 38). For these, write $kappa = \(1 - 2^(-b)\)^q$ as in Section 5; the
mixed status bound uses $2 binom(m, 2 j)$ arrangements with $j$
transitions of each type. Each such status contributes at most
$kappa^j$ relative to the larger pure mass. Thus the residual is at most
$m^2 kappa\/\(1 - m^2 kappa\)$ when $m^2 kappa < 1$. Every residual
status is nonconstant. Some nonconstant statuses are already in a pure
family, which only enlarges this upper bound.

In Lean, `CyclicResidual.lean` proves the mixed-status bound for the
normalized entries. The numbers of upward and downward transitions on
a cycle are equal. A mixed word has at least one downward transition.
A word with $j$ transitions of each type is determined by its
transition set and its value at position $0$. Hence there are at most
$2 binom(m, 2 j)$ such words. For $j gt.eq 1$,
$2 binom(m, 2 j) kappa^j lt.eq (m^2 kappa)^j$. In the normalized matrix,
each downward entry is at most $kappa$ and each other entry is at most
$1$. So each word with $j$ downward transitions has weight at most
$kappa^j$. Summing over $j gt.eq 1$ gives the geometric bound
$m^2 kappa\/\(1 - m^2 kappa\)$ when $m^2 kappa < 1$.

The window certificate uses the one-sided Bernstein bound @bernstein
(Corollary 2.11, p. 38) $e^(- u^2\/\[2\(V + w u\/3\)\])$ for distance
$u$, variance sum $V$, and centered term magnitudes at most $w$. The
bound follows by expanding the moment generating function of each
centered term and using $j ! gt.eq 2 dot.op 3^(j - 2)$ for $j gt.eq 2$.
Multiply the bounds and apply Markov's inequality at parameter
$u\/\(V + w u\/3\)$. The program bounds $e^(- z)$ from above by the
rational $\(1 + z\/32\)^(- 32)$.

In Lean, `Bernstein.lean` proves this one-sided bound for independent
centered finite variables with nonnegative normalized weights, term
magnitudes at most $w$, and $V > 0$. It also proves
$e^(- z) lt.eq \(1 + z\/32\)^(- 32)$ for $z gt.eq 0$. It gives the
corresponding two-sided rational bound with a factor of $2$. The
factorial step is stated there as $2 dot.op 3^n lt.eq (n + 2)!$.

== Roots-of-unity Fourier grids and Lean ball evaluation
<fourier-grids-and-lean-evaluation>
For the coefficient calculation in `ordinary.py`, divide the
polynomial by the constant $2^(C+m b q)$ for split graphs, with an
additional factor $2(2^d-1)$ for the bipartite graphs. This equals the
count of the all-singletons pure family in the split and total bipartite
cases; in the relaxed ordinary bipartite polynomial $R(x)$, the
all-singletons family carries the factor $2^(d+1) - 1$ rather than
$2(2^d - 1)$, and the verifier divides by $2^(C+m b q) dot.op 2(2^d - 1)$
uniformly. For ordinary bipartite graphs, apply the coefficient
calculation to $R(x)$ first, then subtract
the explicit correction and bound the coefficient of $E(x)$. Denote the
normalized polynomial before corrections by $P(x) = sum_k p_k x^k$. Let
$s = floor(sqrt(n)) + 1$, $N = 32s + 1$, $tau = 1\/s$, and
$zeta = e^((2 pi i)\/N)$. The roots-of-unity average of
$P(zeta^j)zeta^(-j k)$ equals the sum of $p_l$ over $l equiv k$ modulo
$N$. The coefficients are nonnegative. The excess over $p_k$ is bounded
by the tails with $l >= k+N$ and $l <= k-N$, evaluated at two positive
arguments. This gives the bound

$ P(e^tau)e^(-(k+N)tau) + P(e^(-tau))e^((k-N)tau) . $

Evaluate the root at $1$ and the conjugate pairs $1 <= j <= J$, where
$J = min((N - 1)\/2, ceil(4 N \/ floor(sqrt(C))))$, using 96-bit Arb/Acb
working precision. When $J < (N - 1)\/2$, set $theta_0 = 2 pi (J + 1)\/N$
for the smallest absolute angle omitted (when $J = (N - 1)\/2$, no
terms are omitted and this error is $0$); the error in the average from
all omitted terms is at most

$ P(1)e^(-C theta_0^2\/16) + 2^(m p-C\/2) . $

Fixing the variable selection gives a factor $((1+z)/2)^(C-h)$ relative
to its weight at $1$, up to factors of unit modulus, where $h$ counts
forced clauses. When $h <= C/2$, use
$abs(cos(theta/2)) <= e^(-theta^2/8)$ for $abs(theta) <= pi$. When
$h > C/2$, each variable selection permits at most $2^(C/2)$ clause
selections. The total number of such selections is thus at most
$2^(m\(p+b q\)+C/2)$. Divide by $2^(C+m b q)$ to get the second term. For
total domination every clause is free, so the second term is
unnecessary. The additional factors for the bipartite polynomials
have modulus at most their values at $1$. For the normalized relaxed
polynomial the second term may increase by a factor of at most two.

#strong[Second certificate calculation.] Keep the same $N$ and take
$t_0=1+min((N-1)\/2, ceil(6N \/ floor(sqrt(C))))$, which equals
$1+ceil(6N \/ floor(sqrt(C)))$ for the examples in the tables.
Keep frequency $j$ for $0 <= j < N$ if $j < t_0$ or $N-j < t_0$.
For every omitted frequency,

$ abs(1+zeta^j)/2 = abs(cos((pi j)/N)) <= u = 1-2(t_0/N)^2. $

Apply $cos x <= 1 - (2 x^2)\/pi^2$ for $0 <= x <= pi$ at
$x = (pi min(j,N-j))/N$. The omitted terms contribute at most
$P(1)u^C$ for total domination. For ordinary domination the bound is
$P(1)u^(C\/2)+2^(m p-C\/2)$. Multiply the second term by two for the
relaxed bipartite polynomial. For $r_+=1+1\/s$ and $r_-=1-1\/s$ the alias
error is at most

$ P(r_+)/r_+^(k+N)+P(r_-)/r_-^max(0,k-N). $

For ordinary bipartite graphs, bound the entire discarded proper-anchor
count by $2^d$ and the uncovered count by $m(p+b q)2^(-2 min(p,q))D_s\(1\)$
before normalization. The program checks all 28 cases with these bounds.

#strong[Lean evaluation.] For the 22 coefficient comparisons that use the
grid in Lean, take $N=8(floor(sqrt(n))+1)+1$ and keep the same rule for
the first omitted index $t_0$. Put $T=floor(sqrt(n)\/4)+1$. Use
$r_+=((T+1)\/T)^2$ and $r_-=1\/r_+$. Divide by $2^(m q (2p+b))$ in all four
families, retaining the anchor factors in the numerator. These choices
change the error bounds, so Lean checks the final inequalities again.

In the Lean definitions, each complex enclosure has integer center
coordinates and an integer radius in units of $2^(-160)$. Starting
with a linear approximation to
$exp((i pi)\/(N 2^80))$ with an explicit remainder bound, 80 squarings
enclose $exp((i pi)\/N)$. Its even powers give the grid. Lean bounds the
rounding errors in the matrix powers, the omitted frequencies, the
alias terms and the graph corrections. For the two additional window
comparisons, multiply the polynomial by $1+x+dots.c+x^(w-1)$. Its
coefficient at $k$ sums the original coefficients from $k+1-w$ through
$k$. This verifies the bounds on all six interval masses in
`certificates.txt`. The degree-five
example has order 4,664,621 and $w=4039$. Relative to the larger pure
family, each outer mass is at least $0.379403$ and the middle mass is at
most $0.377044$. For degree ten the order is 1,008,246,932 and
$w=61117$. The corresponding bounds are $0.380274$ and $0.380140$.

#show bibliography: set text(size: 9.2pt)
#bibliography("refs.bib", title: "References", style: "ieee")
