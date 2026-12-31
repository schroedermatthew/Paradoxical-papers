The goal is truth, not credit.

# A Classification of Clopen and Borel Matching Spectra on Minimal Cantor Forests

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

Replace every vertex of a bipartite graph by \(k\) copies and allow every pair of copies over each edge. For which \(k\) is there a clopen perfect matching? For which \(k\) is a Borel matching possible? For regular bipartite Cantor graphs of degree \(d\ge3\) with a finite clopen presentation and no invariant probability, the possible pairs of spectra are exactly \(d\in M\subseteq S\), where \(M\) is an additive submonoid of the nonnegative integers and \(S\) a numerical semigroup. Each pair occurs on a minimal forest with \(d+1\) colors. In these realizations Baire class one instructions attain every Borel count and clopen bijections by words attain exactly the multiples of \(\gcd(M)\). For every \(n\ge1\) we also find two minimal forests of the same degree with identical edge spectra whose word spectra differ at exactly the first \(n\) positive counts. In degree four, two and three copies can work by edges while one fails even by words.

## 1. Which numbers of copies work?

Can three copies work, four fail, and five work again? Can five copies require a discontinuous choice, even though a continuous rule works on seven? We will realize all these behaviors on one graph. Its components are regular trees, and each of them is dense in the entire vertex space.

### 1.1. One graph and three questions

A Cantor space is a nonempty compact metrizable space with a clopen base and no isolated points. Fix \(d\ge3\). Our graph \(G\) is simple, bipartite and \(d\)-regular, with vertex space \(V=V_0\sqcup V_1\) Cantor and both sides clopen. There are finitely many colors. Each color is a homeomorphism between a clopen subset of \(V_0\) and a clopen subset of \(V_1\). Its pairs form one matching. Every edge has exactly one color. Each vertex therefore sees \(d\) distinct colors, and the list present is locally constant.

A probability on clopens is a nonnegative finitely additive function of total one. It is invariant if a clopen subset of any color domain and its image have equal mass. A component consists of all points reachable from a given point by finite paths. We call \(G\) **minimal** when each component is dense.

Write \(kV_i=V_i\times\{1,\ldots,k\}\). The graph on \(k\) copies joins \((x,a)\) to \((y,b)\) whenever \(x,y\) are joined in \(G\), for all \(a,b\). The copy number can change at every edge. A perfect matching specifies at each endpoint the edge color and the partner copy. These instructions at the two ends must be inverse. We use the following **spectra**, always including 0 by convention.

* \(C(G)\) consists of the counts admitting a perfect matching with locally constant instructions. Their finitely many level sets are clopen.
* \(B(G)\) consists of the counts admitting a Borel perfect matching everywhere.
* \(W(G)\) consists of the counts admitting a bijection from \(kV_0\) onto \(kV_1\) by finitely many clopen pieces. Each piece moves by a specified word in the colors and their inverses, with a specified change of copy. Intermediate vertices may be reused.

Only the first two questions require single edges. For coverage of one prescribed side we require an injection along edges from its enlarged side into the other. We specify the direction in advance. We call an instruction rule **Baire class one** if it is a pointwise limit of continuous functions into the finite discrete instruction set. The approximating functions need not be matchings.

**Counting instead of pairing.** A load on an edge is the number of pairs matched over it. The loads at each vertex sum to \(k\). Conversely, given nonnegative integer loads with these sums, give each edge as many slots as its load. Each slot has a color and a rank within that edge. For each possible row of loads fix a numbering of its \(k\) slots, for example in color order and then by rank. Match the copies with the same color and rank at the two ends. Each endpoint can read both numberings by a single step. This construction preserves both Borel and clopen regularity. Dividing loads by \(k>0\) gives a fractional perfect matching with values in \(\{0,1/k,\ldots,1\}\). Thus the question asks which common denominators are available. A load may exceed one, unlike an edge indicator of a spanning regular subgraph.

For example, suppose the three loads in color order at a vertex are \(2,0,1\). The first edge receives copies 1 and 2. The last receives copy 3. At the opposite end the first edge might have the last block, receiving copies 2 and 3. Along this edge we would then pair 1 with 2 and 2 with 3. The ranks within the two blocks tell both ends exactly what to do.

### 1.2. Classification

An additive submonoid of \(\mathbb N_0\) contains 0 and is closed under addition. A numerical semigroup is such a monoid whose complement in \(\mathbb N_0\) is finite.

**Theorem 1.** Among the graphs of §1.1 with no invariant probability on clopens, the possible pairs \((C(G),B(G))\) are precisely the pairs \((M,S)\) satisfying
\[
                 d\in M\subseteq S,\qquad
 \begin{array}{l}
        M\text{ an additive submonoid},\\
        S\text{ a numerical semigroup}.
 \end{array}
\]
Every such pair occurs on a **minimal forest** with \(d+1\) colors. The same graph has all of the following properties.

1. The perfect matching counts for Baire class one instructions equal \(S\).
2. For either prescribed side the clopen and Borel coverage counts both equal \(S\).
3. \(W(G)=\gcd(M)\mathbb N_0\), where the gcd is that of the positive members.
4. Each nonempty finite one-sided set \(F\) has at least \((d-1)|F|+1\) neighbors.

If one requires an invariant probability and allows nonminimal graphs, the same classification holds with the cofiniteness requirement on \(S\) removed. We prove this separately in Corollary 5.

The equality in part 3 concerns these realizations. Proposition 3 gives a sufficient hypothesis on a general graph. By Corollary 9 even the same \(d,M,S\) can give different word spectra. The color bound in Theorem 1 cannot be lowered for pairs with \(1\notin C(G)\). With only \(d\) colors every color is present at every vertex and gives a clopen perfect matching.

**The opening example.** Choose \(d=3\), \(M=\langle3,7\rangle\) and \(S=\langle3,5,7\rangle\), where brackets denote nonnegative integer combinations. The consecutive counts \(5,6,7\) in \(S\) give every larger count by adding threes. In \(M\), the least counts in residues 1 and 2 modulo 3 are 7 and 14. Thus \(5,8,11\) are exactly the counts in \(S\setminus M\). Since 3 and 7 are coprime, every count works by words.

![Three rows of copy counts. The gaps differ between clopen and Borel matchings.](figures/spectra.png)
*Figure 1. Filled marks denote feasible counts. Both edge rules fail at four. The first rule misses five, eight and eleven although the second succeeds. The bottom row allows longer words.*

A second example reverses the comparison between Borel edges and clopen words. Take \(d=4\), \(M=\langle4,6\rangle\), \(S=\{0\}\cup\{k:k\ge4\}\). Two copies suffice by words and fail for Borel edges. Five copies work for Borel edges and fail by clopen words.

### 1.3. Why this question survives earlier matching theorems

**A divisibility obstruction already follows from Marks.** The graph used in [Mar16, Theorems 3.7–3.9] has on its sides the finite orbits of the two cyclic factors of order \(d\) acting on the free part of their free-product shift. Each edge is represented by the unique point in the intersection of its two orbits. Indeed two distinct intersection points would give a nontrivial reduced word fixing a point. Marks proves that the two orbit relations have no disjoint Borel complete sections, that is, disjoint Borel sets meeting every class of the respective relations.

If \(d\nmid k\), a Borel matching covering one side on \(k\) copies would give a load above \(k/d\) somewhere at every source and below \(k/d\) somewhere at every target. The source sum is \(k\), the target sum is at most \(k\), and the loads are integers. The two strict tests select forbidden disjoint complete sections. Conversely uniform load \(k/d\) works when integral, ordering the finite incident sets by a Borel order. This yields exactly the multiples of \(d\) already for either one-sided question. The graph in that proof requires \(2d-1\) Borel colors by [Mar16, Theorem 3.9], more than our \(d+1\).

**A measure obstruction.** On Kun's probability-preserving treeing [Kun24, Theorem 1.2], let \(\ell\) be a measurable perfect load with incident sums \(k\). Give each edge oriented from the first side to the second the value \(d\ell-k\) and use its negative in reverse. The resulting bounded antisymmetric function has sum zero at every vertex where the equations hold. Kun's theorem forces this circulation to vanish almost everywhere. Thus again \(d\mid k\). The absence of an invariant probability in Theorem 1 changes the conclusion dramatically. We prove in §2 that every sufficiently large count works in the Borel problem.

**Exceptional sets.** The expansion in part 4 gives a Borel matching on an invariant comeager set by [MU16, Theorem 1.3]. On \(k\) copies, a test set projects to a set \(F\) with at least a \(1/k\) fraction of its size, and its neighborhood contains all \(k\) copies of every neighbor of \(F\). The expansion persists. Thus every positive count works after a category exception on our examples. The rounding result in [BCW24, Lemma 2.3] also allows an exceptional set. Theorem 1 requires every vertex to be matched.

### 1.4. How the two restrictions coexist

Disjoint union takes intersections of spectra. It also leaves two clopen invariant parts. To keep every component dense we will build two partial forests and attach both to the same minimal return map. Three problems have to be solved together.

* To exclude a Borel count we retain full stars at selected levels. The integer edge game proved in Appendix A and the growth estimate in §6.1 reduce any alleged matching to a finite arithmetic test.
* To exclude a clopen count we use the same arithmetic test in a different way. A finitely additive charge can evaluate the load of a continuous rule at a particular edge. Sections 3 and 6.2 explain how to arrange many evaluations simultaneously.
* To join the trees, a new edge must avoid every finite cycle and still realize its specified charge difference. Section 4 proves the extension lemma. Section 5 supplies the return map. Sections 7 and 8 assemble the graph and verify all the conclusions.

Theorem 1 uses Borel determinacy [Mar75] and no companion manuscript. For the word examples read §§1.1, 2.3, 4 and 9.1, then §10, which proves the special case of Wehrung's embedding theorem [Weh98] needed here.

**Formal verification.** The accompanying Lean files prove the numbered results, including the Borel determinacy needed in Appendix A. They use the same arguments as the paper. Lean checks the formal statements and proofs. It does not read the text.

## 2. What is forced on an arbitrary graph?

Combining matchings on disjoint blocks proves additivity of both edge spectra. A clopen matching is Borel. Unit load on each edge gives \(d\in C(G)\). The only remaining necessity for the pair is cofiniteness of \(B(G)\).

### 2.1. Two injections give Baire class one instructions

Let \(X=kV_0\), \(Y=kV_1\), and let \(f:X\to Y\) and \(g:Y\to X\) be clopen injections along edges. Here and below this means that finitely many clopen pieces are mapped homeomorphically to clopen images by the indicated moves. Put
\[
 U_n=\bigcup_{j=0}^n (gf)^j(X\setminus g(Y)),
 \qquad U=\bigcup_{n\ge0} U_n .
\]
Every \(U_n\) is clopen, and \(U=(X\setminus g(Y))\sqcup gf(U)\). Injectivity gives \(X\setminus U=g(Y\setminus f(U))\). Therefore using \(f\) on \(U\) and \(g^{-1}\) on \(X\setminus U\) pairs every vertex exactly once along the permitted edges.

For the rule at \(X\), use \(f\) on \(U_n\) and \(g^{-1}\) elsewhere. This is defined since \(U_n\) already contains the complement of \(g(Y)\). For the rule at \(Y\), use \(f^{-1}\) on \(f(U_n)\) and \(g\) elsewhere. All these instructions are locally constant. Each point eventually receives its final instruction because both sequences of sets increase to the stated unions. The two approximations need not agree at a finite stage. Their limits agree by the bijection just proved. Thus the matching has Baire class one instructions, which are Borel since each limiting value is characterized by eventual constancy.

### 2.2. Eventual existence

**Proposition 2.** In the absence of an invariant probability on clopens, every sufficiently large \(k\) admits clopen injections along the edges in both directions and a perfect matching with Baire class one instructions.

**Proof.** For a color \(f\) oriented from side 0 to side 1 and a clopen \(U\) in its domain define
\[
                   \varphi_{f,U}=1_U-1_{f(U)}.
\]
Consider the finitely additive probabilities on all subsets of the vertex space. They form a compact space. Indeed normalization and finite additivity are closed conditions in the product of copies of \([0,1]\) indexed by all subsets. A solution of all the invariance equations would restrict to an invariant probability on clopens. Since each equation is closed, already a finite list, say for \(\varphi_1,\ldots,\varphi_N\), has no solution.

The vectors \((\varphi_1(x),\ldots,\varphi_N(x))\) take only finitely many values. Zero is outside their convex hull. Otherwise a convex combination of point masses at corresponding vertices would solve the finite list. The hull is compact, so strict separation from zero in \(\mathbb R^N\) gives real \(a_i\) and \(u>0\) with \(\sum_i a_i\varphi_i(x)>u\) everywhere.

Set \(t=(N+1)/u\) and \(c_i=\lfloor t a_i\rfloor\). Since \(|\varphi_i|\le1\), rounding loses at most one per term. Hence
\[
             \sum_i c_i\varphi_i(x)\ge t\sum_i a_i\varphi_i(x)-N\ge1.
\]

For each edge \(e\) sum the \(c_i\) whose color is that of \(e\) and whose source set contains its side-0 endpoint. Write \(a(e)\) for this locally constant integer. Its incident sum is at least 1 at every vertex of side 0 and at most \(-1\) at every vertex of side 1, by the two signs in \(\varphi_i\).

Choose a nonnegative integer \(A\) bounding \(|a(e)|\) on all edges. Such a bound exists since the row of edge values is locally constant on a compact space and there are finitely many colors. Write \(k=dq+r\) with \(0\le r<d\). If \(k\ge d(d-1)A\) then \(q\ge(d-1)A\). Offer
\[
           q+r a(e)\quad\text{slots on edge }e
\]
when sending from side 0. These are nonnegative integers. At a source their sum is at least \(dq+r=k\). At a target it is at most \(dq-r\le k\). In the reverse direction offer \(q-r a(e)\) slots. The signs at the two sides interchange, so the same inequalities hold.

In each direction number the slots for each row of offers as in §1.1. Each source keeps the first \(k\) slots, sending the copy of rank \(j\) along slot \(j\) to the rank of that slot among **all** target slots. Distinct sent slots have distinct target ranks and no rank exceeds \(k\). The finite orders and ranks are locally constant, including whether a target slot was used. This gives the desired injections, and §2.1 gives the matching. \(\square\)

### 2.3. A criterion for words

The following elementary argument uses the addition of clopen types, as in [Mel25, §2]. The need to account for a common summand is important. A word bijection can traverse an edge in either direction, allowing negative net loads.

Write \(A\simeq B\) for a clopen bijection by finitely many words, allowing tagged clopen sets and changes of tags. Addition means disjoint tagged union. Write \(A\preceq B\) if \(A\) is equivalent to a clopen subset of \(B\). These relations compose by refining the finitely many pieces at intermediate steps. We say \(A\) is properly infinite when \(2A\preceq A\). Iterating then gives \(nA\preceq A\) for every finite \(n\).

**Proposition 3.** Every graph of §1.1 satisfies
\[
                       W(G)\subseteq\gcd(C(G))\mathbb N_0.
\]
If both sides are properly infinite there is equality.

**Necessity.** Take a word bijection on \(k\) copies. Count its crossings of every edge from side 0 to side 1 with sign \(+1\), and those in the other direction with sign \(-1\). This gives a bounded, locally constant signed integer on the edges. For each step on each clopen piece its contribution on a label is a signed indicator of a clopen image.

At an intermediate vertex the two successive crossings contribute opposite signs. Each start on side 0 and each finish on side 1 contributes \(+1\). The incident sum at every vertex is therefore \(k\). Add a large common integer \(N\) to all edge values to make them nonnegative. Their incident sums become \(k+Nd\). Pair corresponding slots along each edge as in §1.1. This gives a clopen perfect matching on \(k+Nd\) copies. Since \(d\) and \(k+Nd\) both belong to \(C(G)\), their common divisor \(\gcd(C(G))\) divides \(k\).

**Sufficiency.** The empty matching handles \(k=0\). Suppose \(k>0\) is divisible by this gcd. In \(\mathbb Z\) the ideal generated by \(C(G)\) consists of the multiples of its gcd. Indeed the positive generator of the ideal divides each member of \(C(G)\), and every common divisor divides every finite integer combination. The ideal is nonzero since it contains \(d\). Write its generator as a finite integer combination and multiply by the quotient to obtain \(k\). Moving the negative terms to the other side gives \(r,r+k\in C(G)\) for some \(r\ge0\).

Put \(A=kV_0,\ B=kV_1,\ T=rV_0\simeq rV_1\). The matching on \(r+k\) copies gives
\[
                         A+T\simeq B+T.
\]
We must justify removing the common summand. Proper infiniteness gives \(A+T\preceq A\) and \(B+T\preceq B\). Let \(D,E\) be the respective clopen complements. Thus
\[
 A\simeq A+T+D\simeq B+T+D,\qquad
 B\simeq B+T+E\simeq A+T+E.
\]
Substitute the second expression for \(B\) in the first, and regroup:
\[
 A\simeq (A+T+E)+T+D
   \simeq (A+T+D)+T+E
   \simeq A+T+E\simeq B .
\]
This constructs the required equivalence without any general cancellation assumption. \(\square\)

## 3. How to enforce the clopen obstruction

Choose positive generators \(g_1,\ldots,g_t\) with \(M=\langle d,g_1,\ldots,g_t\rangle\). Use the least member in each nonzero residue class modulo \(d\) met by \(M\). If there are none, use \(t=1,g_1=d\). Put
\[
  \mathbf g=(g_1,\ldots,g_t),\qquad
  D=\prod_{b=1}^t\{0,\ldots,g_b\}.
\]
Let \(\mathcal F\) consist of the ordered lists \(F=(z_1,\ldots,z_d)\) in \(D^d\) whose sum is \(\mathbf g\). For \(z\in D\) let \(b_z(F)\) be the number of occurrences of \(z\) in \(F\). View \(b_z\) as a vector in the additive group \(\Gamma=\mathbb Q^{\mathcal F}\). Write \(\mathbf 1\) for the all-ones vector in this group. Then
\[
                   \sum_{z\in D} b_z=d\mathbf 1 .
\]

**The finite test.** Suppose \(f:D\to\mathbb N_0\) and
\[
                   \sum_{z\in D} b_z f(z)=k\mathbf 1.                 \tag{1}
\]
Then \(k\in M\). Indeed for \(u+v\le\mathbf g\) compare the lists beginning
\[
 (u,v,\mathbf g-u-v),\qquad (u+v,0,\mathbf g-u-v)
\]
with zeros appended to length \(d\). Subtract to obtain \(f(u)+f(v)=f(u+v)+f(0)\). Add unit vectors one at a time to conclude
\[
 f(z)=a+\sum_b p_b z_b,\qquad
 k=da+\sum_b p_b g_b ,
\]
where \(a=f(0)\) and \(p_b=f(\mathbf e_b)-a\) are integers. Set \(K=\sum_{p_b<0}|p_b|g_b\). Evaluate \(f\) at the corner with entry \(g_b\) exactly when \(p_b<0\), zero otherwise. This gives \(a-K\ge0\). Consequently
\[
 k=d(a-K)+\sum_{p_b>0}p_bg_b
                  +(d-1)\sum_{p_b<0}|p_b|g_b\in M.
\]

**How to get (1).** A charge \(\mu\) is a finitely additive function on clopens with values in \(\Gamma\). It may have negative entries. Integrate a locally constant integer function by summing its values times the charges of its level sets. Compactness makes the sum finite.

We will arrange \(\mu(V_0)-\mu(V_1)=\mathbf 1\). Orient each color from side 0 to side 1 and partition its domain into finitely many disjoint clopen pieces. For each \(z\in D\) designate one piece \(P_z\), write \(\phi_z\) for the restriction of its color to \(P_z\), and choose \(x_z\in P_z\). Distinct vectors using the same color have disjoint pieces. All remaining pieces preserve charge. On each designated piece we require, for every clopen \(U\subseteq P_z\),
\[
          \mu(U)-\mu(\phi_z U)=b_z\,1_U(x_z).                       \tag{2}
\]
The pieces and points are fixed independently of the coordinate \(F\). A further clopen subdivision of \(P_z\) preserves charge on every part missing \(x_z\) and retains (2) on the part containing \(x_z\).

Take a clopen perfect matching on \(k\) copies. Subtract the integral of the incident sum on side 1 from that on side 0. This gives \(k\mathbf 1\). Split each color domain into its pieces and then into level sets of its load. Ordinary pieces cancel against their images. On \(P_z\) only the level set containing \(x_z\) contributes, by (2). Its contribution is \(b_z f(z)\), where \(f(z)\) is the load on the edge from \(x_z\) to \(\phi_z(x_z)\). Summing gives (1). The same computation need not hold for Borel loads because the charge is defined only on clopens.

In the degree-four example we have \(\mathbf g=(6)\). Two of the required equations are \(f(6)+3f(0)=k\) and \(2f(3)+2f(0)=k\). The latter already rules out odd counts. The full list also excludes 2 by the corner calculation. Our next task is to impose (2) without introducing cycles.

## 4. Adding a homeomorphism without creating cycles

Call a charge **filling** if every nonempty clopen set has a nonempty proper clopen subset of any prescribed charge. Subtracting a point mass preserves this property. Indeed, inside the given clopen take a smaller nonempty clopen avoiding the specified point and split there. We work on Cantor spaces throughout.

This condition is the filling condition in [Nie25, Definition 5.1]. Requiring it also for the whole space is equivalent here, since we can start inside a proper nonempty clopen. We use the first two consequences below. The third records a more general choice of permitted pairs for signed charges.

1. A nonempty clopen can be split into nonempty clopen cells of any prescribed nonempty finite list of charges summing to its charge. Split off each charge in turn by filling, keeping the remainder nonempty. Use that remainder for the last cell. Finite additivity gives its prescribed charge.
2. Two spaces with filling charges of equal total have a charge-preserving homeomorphism. Enumerate the clopens of each space. There are only countably many, since each is a finite union of members of a countable base. Pair the whole spaces. Take the clopens in order, alternating sides. Cut each current cell by the next clopen. If both pieces are nonempty, split the paired cell into two nonempty pieces of the same respective charges by rule 1, even if a charge is zero. Otherwise leave the pair intact. The nested partners of the cells containing a point have a common point by compactness and only one since every clopen on the other side is eventually resolved. This works in both directions. Every clopen eventually is a union of cells, proving continuity in both directions and charge preservation.
3. Suppose the two spaces in rule 2 have finite partitions into nonempty clopen cells. If a connected bipartite graph on these cells specifies the permitted pairs, we can require the homeomorphism to use only those pairs. Fix a source cell \(x_0\). From every other cell take a path to \(x_0\) and put the charge of the starting cell on successive edges with alternating signs, starting with plus. Add the contributions on each edge, using zero on unused edges. The two signs cancel at every intermediate cell. Thus the incident sum at each cell except \(x_0\) is its charge, and equality of the two totals gives the same at \(x_0\). Each cell has an incident edge. By rule 1 split it into one nonempty piece per incident edge with the assigned charges, including zero charges. On each edge apply rule 2 to its two pieces. The resulting maps have disjoint clopen domains and disjoint clopen images covering the two spaces. Their union is a homeomorphism and preserves charge by finite additivity.

The next result concerns a fixed forest. For context, [Suz17, Corollary 2.4] obtains generic freeness when the whole Cantor action may vary. The Category Lemma of [Tor06, §III] adjoins a generator to a given measure-preserving action and gives freeness almost everywhere. We need a continuous map preserving prescribed signed charges and avoiding cycles at every point while the old edges stay fixed.

**Lemma 4.** Suppose a forest on a compact zero-dimensional metrizable space is presented by finitely many named clopen matchings, with each edge listed once. Let \(A,B\) be disjoint nonempty Cantor clopens with filling charges of equal total. There is a charge-preserving homeomorphism \(f:A\to B\) whose addition as a new matching keeps the graph a forest, counting parallel edges as a cycle of length two.

**Proof.** Give each matching its own name, even when we will later reuse colors on disjoint pieces. A walk is reduced if it never immediately retraces an edge. On a closed walk require this also across the join and call the result cyclically reduced. A pair of parallel edges with different names gives such a walk of length two. We will exclude every nonempty cyclically reduced closed walk.

Consider all charge-preserving homeomorphisms from \(A\) onto \(B\). They form a nonempty complete metric space using uniform distance on both the map and its inverse, with compatible compact metrics. Indeed uniform limiting maps in both directions remain inverses. The image of a fixed clopen eventually agrees with its image under the limit, by uniform convergence of inverses. Hence charge preservation is closed.

**Avoiding a finite list.** Let \(f\) be a preserving homeomorphism. Inside a nonempty clopen \(D\subseteq A\) we want to change \(f\) so as to miss the graphs of \(s\) prescribed homeomorphisms of the ambient space, keeping \(f(D)\) fixed as a set. Choose \(N>2s\). By rule 1 divide \(D\) into \(N\) nonempty pieces of equal charge, each with charge \(1/N\) of the total on \(D\). This works even when the total is zero. Identify the pieces with one reference piece by rule 2. Use \(f\) to give their images the same coordinates.

Over one reference point, pair the \(N\) source points with the \(N\) target points. Forbid an entry only when one of the specified maps takes that source point to that target point. Each row and column loses at most \(s\) entries by injectivity. Every nonempty set of at most \(N-s\) rows sees at least \(N-s\) columns. A larger set has more than \(s\) rows and sees every column. Hall's theorem gives a permitted permutation.

Each forbidden graph is closed, so a permutation that works at a point works on a neighborhood. By compactness choose a finite clopen partition of the reference piece with one permitted permutation on each cell. Keep the reference coordinate and permute the piece indices accordingly. This gives a homeomorphism onto \(f(D)\). To check preservation, split any clopen by the reference cells and the piece indices. The permutation only reorders the contributions to the sum.

We can also preserve the images of any given finite clopen partition of \(A\). Apply the construction separately inside each nonempty intersection of \(D\) with a partition cell, leaving \(f\) unchanged off \(D\). Taking the partition fine in both source and image makes the change arbitrarily small in both directions.

**Eliminating one length.** For \(n\ge2\) the condition excluding cyclically reduced closed walks of lengths 2 through \(n\) is open. There are only finitely many lists of names and directions to test. For a convergent sequence of maps violating the condition, pass to a fixed list and a convergent subsequence of starting points. Each step persists by the clopen domain condition and uniform convergence in both directions. The limiting walk closes, and the names still exclude an immediate reversal, including at the join.

We prove density by induction. Fix a nonempty open set of preserving maps. Choose \(f\) in it satisfying the condition for all shorter lengths. At \(n=2\) any map works since there are no loops. Otherwise use the induction hypothesis. We keep all changes inside this open set and the open condition for shorter lengths.

Fix \(x\in A\). A reduced walk cannot traverse the new edge at \(x\), take between 1 and \(n-2\) further steps, and traverse that edge again in either direction. With equal directions, the first traversal and the intervening steps give a shorter cyclically reduced closed walk. With opposite directions the intervening steps alone form a nonempty reduced closed walk. Strip off inverse first and last edges as long as possible. Each removal leaves a reduced closed walk. We cannot finish with one edge since there are no loops, or delete a final inverse pair since the walk is reduced. We again obtain a shorter cyclically reduced closed walk.

The same exclusion holds for two new edges with sources in a sufficiently small clopen neighborhood of \(x\), allowing either direction on each edge. Indeed a violation is closed in the pair of sources by the finitely many walk tests just used. Take a finite clopen partition of \(A\) into such neighborhoods. The exclusion on each cell persists for all maps sufficiently close to \(f\), by compactness of the pairs of sources in that cell. Work in this neighborhood and keep the images of all cells fixed as sets.

Process one cell \(U\) at a time. For the current matching, extend each named move to a homeomorphism of the ambient space by swapping its two ends and fixing the other points. Form the finite list of all words of length at most \(n-1\) in these homeomorphisms and their inverses. Delete the new edges from \(U\) to \(f(U)\). Every path of length at most \(n-1\) in the remaining graph still follows a word on the list. Reconnect \(U\) to \(f(U)\) by the finite avoidance argument, missing every graph on the list. We can make this change as small as needed.

A cyclically reduced closed walk of length at most \(n\) using the reconnected edges just once is impossible by avoidance. If it uses them at least twice, consecutive visits are separated by at most \(n-2\) steps. There must be at least one intervening step since the new edges form a matching. This contradicts the exclusion for \(U\). If a short cyclically reduced closed walk survived at the end, it would use a new edge since the old graph was a forest. Take the last processed cell contributing an edge to that walk. Every edge of the walk was already present just after that step, a contradiction.

This proves density for length at most \(n\). The Baire category theorem gives one map meeting all these open dense conditions. \(\square\)

In particular we can impose (2) whenever the total difference is \(b_z\). Apply Lemma 4 using the source charge reduced by \(b_z\) at the chosen point. This is why the final construction does not need to average a distinguished load over a covering space.

## 5. A minimal return preserving the charge

We will join all components to two copies of one Cantor space \(P\). The edges between them will include the identity and a map \(L\). Walking across by \(L\) and back by the identity realizes \(L\) on the first copy. We need every orbit of \(L\) to be dense and its action to preserve a filling charge of total \(d\mathbf 1\).

Fix a Cantor space \(P\). We first construct a filling charge with any prescribed total \(v\in\Gamma\), including zero. We then use the return construction of Lemma 7. Separating these two steps lets us treat signed charges and the values of §10 by the same argument.

**Prescribing the values.** Start with the point charge \(v\delta_p\) at one point \(p\in P\). Protect the value of \(P\) throughout. Enumerate all clopens, and separately enumerate all pairs \((U,w)\) with \(U\) nonempty clopen and \(w\in\Gamma\). These lists are countable since the clopens are finite unions of members of a countable base and \(\Gamma\) is a finite product of copies of \(\mathbb Q\).

Consider the next request \((U,w)\), with current charge \(\lambda\). Cut \(U\) by the finitely many protected clopens and choose two distinct points \(x,y\) in one nonempty cell. Take a clopen \(D\subseteq U\) containing \(x\) and missing \(y\). Replace \(\lambda\) by
\[
               \lambda+(w-\lambda(D))(\delta_x-\delta_y).
\]
The new charge gives \(D\) value \(w\). It agrees with \(\lambda\) on every protected clopen since the two points have the same membership in each. Protect \(D\) and the next clopen in the first enumeration, with their current values.

Every clopen acquires an eventual value. Finite additivity follows by taking one stage beyond the stabilization of all sets in a given identity. Each request has a permanent witness \(D\), nonempty and proper in \(U\). This proves filling. Take \(v=d\mathbf 1\).

**The return map.** The argument of §10.2 applies whenever nonempty clopens of equal value can be identified preserving values and each of two disjoint nonempty clopens can be partitioned into finitely many pieces matching subclopens of the other. Here the first assertion is rule 2 of §4. For the second, a single piece suffices. Inside any nonempty clopen one can find a nonempty subclopen with the entire value of the other, even if that value is zero. The proof in §10.2 uses no later result about forests. It gives a charge-preserving homeomorphism \(L\) with every orbit dense. No orbit is periodic since \(P\) is infinite.

For comparison, [ADMY08, Theorem 2.3] gives minimal homeomorphisms preserving good probability measures. The construction here allows simultaneous signed charges.

## 6. The two old forests and their charges

### 6.1. Retaining the Borel obstruction

For each nonzero residue \(r\) modulo \(d\) let \(n_r\) be the least member of \(S\) in that residue. It exists by cofiniteness. Then \(S=\langle d,n_1,\ldots,n_{d-1}\rangle\). Set
\[
 h=d-1,\qquad \mathbf n=(n_1,\ldots,n_h),\qquad
                      \mathbf w=(\mathbf n,\mathbf g).
\]
Choose \(m\ge1\) with \(h^{2m}\) larger than every missing nonnegative count of \(S\). We will use the enlarged box \(0\le v\le\mathbf w\).

First we build the parts of the graph on which the Borel obstruction will be tested. We call these the old forests and their edges the old edges. In the old forest \(H_i\) the levels are
\[
             T_0,A_0,T_1,A_1,\ldots,A_{m-1},T_m.
\]
The \(T\)'s are on side \(i\), the \(A\)'s on side \(1-i\). At \(T_0\) all \(d\) edges go forward. At each intermediate level \(h\) go back and one goes forward. At \(T_m\) only the \(h\) backward edges are present. These last vertices form the terminal set \(\Theta_i\). All components meet this set, by following forward edges.

![The levels of one partial tree. Each link is labeled by the two incident slot counts.](figures/levels.png)
*Figure 2. The case \(m=2\). Each line represents an entire family of edges. The number beside each end counts the slots there at a single vertex. At the far right one slot remains available for the completion.*

Use colors \(1,\ldots,d+1\), distinct at a vertex. Put a nonnegative integer vector \(v\) on every edge. Allow every full star summing to \(\mathbf w\), and every terminal star with sum at most \(\mathbf w\) coordinatewise. The terminal deficit is \(\mathbf w\) minus the incident sum. We write \(z\in D\) for its last \(t\) coordinates.

Record the star at each vertex as an ordered list of \(d\) distinct colors with their vectors summing to \(\mathbf w\). At every positive level distinguish one position. It points forward at an intermediate level and is discarded at a terminal. Thus the other \(h\) positions point backward. At level zero all positions point forward. Every terminal star above has such a description, since we may append its deficit with an unused color. Keep the list and distinguished position as part of the star, even if several choices describe the same incident edges.

Use all such rooted trees up to rooted isomorphism preserving all the data. Give each vertex one free bit and give the whole tree a shared binary sequence. At each vertex add a distance mark at each index \(j\ge1\). The mark at index \(j\ge1\) separates points within distance \(j\), using \(1+d\sum_{a=0}^{j-1}h^a\) colors. Such marks exist separately at each index by coloring the countably many vertices successively. The number of forbidden colors is at most the palette size minus one. A finite test specifies a finite ball, its vertex bits, finitely many marks there and a finite prefix of the shared sequence. Rooted balls are unambiguous since a path is specified by its successive colors. There are finitely many possibilities at each fixed test size. Coherent choices of larger and larger balls form a closed subspace of their product, and every coherent sequence defines a tree with the required marks. This proves compactness, metrizability and the clopen base. The shared sequence excludes isolated points. Moving the root across a named edge is continuous because a test of radius \(r\) after the move is determined within radius \(r+1\) before it. The inverse is the reverse move. Distinct vertices in a tree have distinct rooted descriptions by their distance marks. Its rerooting component is therefore a copy of the tree. In particular the levels, colors, vectors and terminal deficits are clopen data.

**Old-edge obstruction.** A Borel matching covering all \(k\) copies of the \(A\)-levels of \(H_i\) by old edges forces \(k\in S\).

First check that each edge of an allowed star occurs in an allowed star at its other end. Keep the full list, with the same colors and vectors. At level zero all positions point forward. At an intermediate level distinguish the edge’s own position if it must point forward, and any other position if it must point backward. At a terminal discard any other position.

Restrict to the invariant closed set where the shared sequence is zero. Apply Lemma A.3 of Appendix A, naming the \(A\)-levels the sources. The pair of color and full vector is a finite proper edge mark. Each choice of order and distinguished position specifies an allowed star, with the same bounds on the incident sum. The lemma gives simultaneous integer values between 0 and \(k\) for the marks at each successive pair of levels. Their sums are at least \(k\) at sources and at most \(k\) at targets.

Fix a list of \(d\) distinct colors with vectors summing to \(\mathbf w\). For \(0\le j<m\) let \(X_j,Y_j\) be the sums of the table values of its entries on \(T_j A_j\) and \(A_j T_{j+1}\) respectively. Set \(X_m=0\) because there is no forward edge at the terminal. Designating each entry in turn as the forward one, and deleting it at the terminal, gives
\[
 X_0\le k,\qquad hX_j+Y_j\ge dk,\qquad
 hY_j+X_{j+1}\le dk,\qquad X_m=0.
\]
Indeed at \(A_j\), each of the \(d\) choices of forward position gives one inequality. In their sum every entry occurs \(h\) times as a backward entry and once as a forward one. This gives the middle inequality. At the next level the inequalities are reversed, and at the terminal each deletion is legal since the discarded vector is exactly the deficit. These are the last two relations. Subtracting and substituting gives
\[
 Y_j-k\ge h(k-X_j),\qquad
 k-X_{j+1}\ge h(Y_j-k)\ge h^2(k-X_j).
\]
Induction now gives \(h^{2j}(k-X_0)+X_j\le k\) for \(0\le j\le m\). At \(j=m\) this gives \(h^{2m}(k-X_0)\le k\). If \(k\notin S\), the choice of \(m\) forces the nonnegative integer \(k-X_0\) to vanish for every full list.

Take any vector \(0\le v\le\mathbf w\) and compare two distinct colors for it. Removing those two from the palette of \(d+1\) leaves exactly \(d-1\) common colors. Use them for \(\mathbf w-v,0,\ldots,0\) in both lists. Subtracting the two identities \(X_0=k\) shows that on \(T_0 A_0\) the value of \(v\) is independent of color. Call it \(f(v)\).

Every ordered list of \(d\) vectors summing to \(\mathbf w\) can be given distinct colors. Hence its \(f\)-values sum to \(k\). This is (1) with \(\mathbf g\) replaced by \(\mathbf w=(\mathbf n,\mathbf g)\) and \(D\) by the enlarged box. The comparison of triples in §3 gives the same affine formula, and the corner with all negative coefficients selected again gives \(a\ge K\). Thus
\[
                   k\in\langle d,n_1,\ldots,n_h,g_1,\ldots,g_t\rangle=S,
\]
a contradiction. The last equality uses \(M\subseteq S\). The choices made when we later join the terminals cannot change any edge incident to an \(A\) vertex.

### 6.2. Assigning the terminal charges

At each terminal choose a missing color \(c\) by the following rule. Use \(c_*=d+1\) whenever it is missing. Otherwise take the least missing color different from 3. There are two missing colors, so this is possible. Write \(\Theta_i(c,z)\) for the resulting cells. Every \(c\ne3\) and every \(z\in D\) occurs. For \(c\ne c_*\) use missing colors \(c,3\), and for \(c=c_*\) omit \(c_*,3\). Put the desired retained sum on one incoming edge and zeros on the others. This extends to an old tree by the star rules.

We require filling charges invariant under all old edges with
\[
 \mu(\Theta_0(c,z))=
 \begin{cases} b_z&c=c_*,\\0&c\ne c_*,\end{cases}
 \qquad
 \mu(\Theta_1(c,z))=0 .                                            \tag{3}
\]
The total charge on side 0 minus side 1 in the old spaces must be \(\mathbf 1\).

**Step 1. Pairing slots.** We need two kinds of charges. First we want exact masses for the cells in (3). Then we want one rational charge positive on every nonempty clopen, so that we can correct values on small sets. We use finite sets of states for both purposes.

Number the levels from \(0\) to \(2m\). Fix an ordered full list. At level zero take \(N_0=h^{2m}\) states with this list. At each level \(a>0\) take \(h^{2m-a}\) states for each of the \(d\) choices of distinguished position, thus \(N_a=dh^{2m-a}\) in all. A state has one slot for each retained entry. Its kind specifies the two consecutive levels, the color and the vector.

The number of slots of each kind is the same at the two ends. For one position on the first link the counts are \(N_0\) and \(hN_1/d\). On link \(a,a+1\) with \(a>0\) they are \(N_a/d\) and \(hN_{a+1}/d\). In both cases they agree, since there are \(h\) choices of distinguished position leaving the given position backward. The counts add when we take several lists with repetitions.

Pair slots of the same kind across the link. Each kind now gives an involution of the finite state set, fixing states where the slot is absent. Different kinds may join the same states. The next step removes all reduced returns without changing any of the counts.

**Step 2. Lifting and marking.** Use one letter for each kind. For \(j\ge1\) let \(K_j\) consist of the words of length at most \(j\) with no equal consecutive letters, including the empty word. A letter acts by prepending it and cancelling a repetition, fixing a word if the result would leave the ball. This is an involution. Each reduced word of length at most \(j\) sends the empty word to that word, since its successive suffixes all lie in the ball.

Take the product \(D_*=\prod_{j\ge1}\operatorname{Sym}(K_j)\). On the product of the states with \(D_*\), crossing a paired slot changes the state to its partner and multiplies the second coordinate on the left by the tuple of the corresponding involutions. An absent move fixes both coordinates. A nonbacktracking path uses a reduced word, since two successive steps of the same kind would retrace one edge. For a path of length between \(1\) and \(j\) the \(j\)-th permutation changes, by cancellation in the group. In particular each component is a tree.

For the \(j\)-mark keep just the state and the \(j\)-th permutation. The moves descend to this finite set. Join distinct points within \(j\) steps. Each point has at most \(d\sum_{a=0}^{j-1}h^a\) neighbors, by counting nonbacktracking paths. Color greedily with the palette of §6.1. Any proper partial coloring can be kept by coloring the remaining points last. Pulling back gives a continuous \(j\)-mark since the projection distinguishes the ends of every such path.

Choose a bit at each state and a fixed shared sequence. Reading the marked tree from each point commutes with changing the root. It is continuous since a finite test reads only finitely many permutation coordinates. Give each state mass one and in its fiber count uniformly on the finitely many coordinates tested. By compactness each clopen is decided by a finite prefix. The rational frequencies agree for any two such prefixes. Indeed, average the indicator on products \(yx\), where \(x,y\) range independently over the two finite groups of prefixes, extended by identities. For fixed \(y\), left multiplication permutes the first prefix group after projection, giving the first frequency. For fixed \(x\), right multiplication gives the second. Common refinements give finite additivity, and left multiplication permutes each finite coordinate. Thus the image charge is nonnegative and invariant under each kind of edge. It is also invariant under each graph color, by partitioning the domain into its finitely many kinds.

**Step 3. The required totals.** In coordinate \(F=(z_1,\ldots,z_d)\) use just one ordered list on \(H_0\). Give position \(j\) color \(j\) and last block \(z_j\). Give the first position the first block \(\mathbf n\) and the others zero there. Take the shared sequence to be zero. Color \(d+1\) is absent. At the terminal level there is exactly one state for each discarded position. Its vector is the deficit. Each occurrence of a repeated last block counts separately, so the mass of terminals with last deficit \(z\) is \(b_z(F)\), all in class \(c_*\).

Through level \(2r\) the excess of even over odd mass is \(h^{2m-2r}\). It starts at \(N_0\). For \(r<m\), adding levels \(2r+1,2r+2\) replaces \(h^{s+2}\) by \(h^{s+2}-dh^{s+1}+dh^s=h^s\), where \(s=2m-2r-2\). At \(r=m\) the excess is one. Use zero charge on \(H_1\). This proves (3) and the required side difference in every coordinate.

**Step 4. One reference charge.** First fix a nonempty clopen \(U\) of either old space. Choose a tree in \(U\) and an integer \(n\) so that its ball of radius \(n\), with bits, marks through index \(n\) and a finite prefix of the shared sequence, suffices for membership.

Take all full lists in Step 1 and pair the slots. Make one copy of this finite system for each vertex in the ball of radius \(2n\). In its own copy give that vertex a state with its list, distinguished position when present, and level. Enforce the edges of the ball one at a time. If a required pair \(x,y\) of slots of the same kind is missing, exchange the partners of \(x\) and the current partner of \(y\). Those two slots are on the same side. Neither belongs to a pair already required, since each slot has only one prescribed partner. Thus every earlier requirement survives. Keep the given vertex bits on these states and the given shared sequence.

For \(1\le j\le n\), prescribe the given \(j\)-marks on entire fibers over states of the inner ball of radius \(n\). To check properness in the finite projection of Step 2, take a path of length at most \(j\) between distinct prescribed points. Lift its successive moves to the full product starting at any lift of the first point. The endpoints remain distinct after projection, so deleting stationary steps and cancelling immediate reversals leaves a nonempty reduced path. Starting at depth at most \(n\), each step leaves a vertex of depth less than \(2n\). Its edge is therefore forced by the larger ball. The resulting path in that tree has distinct endpoints at distance at most \(j\), so their prescribed marks differ. Extend the coloring as in Step 2. Now the entire fiber over the root state passes the test. This gives a nonnegative invariant rational charge positive on \(U\).

**Combining the witnesses.** We now need one charge positive on every nonempty clopen. To keep the values rational we will use finite rational mixtures and fix one value at a time. Enumerate the clopens. There are only countably many, since each is a finite union of basic clopens. Start with the family of all nonnegative invariant rational charges. At each step keep the family convex over \(\mathbb Q\) and retain, for each nonempty clopen \(A\), some member positive on \(A\).

Suppose the next clopen is \(U\). If its value is forced, keep it. Otherwise choose two attainable values \(a<b\) and a rational \(t\) strictly between them. Keep only charges taking value \(t\) at \(U\). Given a witness \(\mu\) positive on \(A\), keep it if \(\mu(U)=t\). If \(\mu(U)<t\), mix it with a charge attaining \(b\) until the value is \(t\). If \(\mu(U)>t\), use a charge attaining \(a\). Both coefficients are positive rationals, so the new charge remains positive on \(A\). All earlier values are unchanged.

![Two witnesses approach the same target charge on U from opposite sides. Both mixtures remain above zero on A.](figures/pruning.png)
*Figure 3. Mix \(\mu_1\) toward the charge attaining \(b\) and \(\mu_2\) toward the one attaining \(a\). At \(t\) each mixture \(\nu_i\) retains positive weight on \(\mu_i\), so \(\nu_i(A)>0\) even when both endpoint charges vanish on \(A\).*

The fixed values define a single rational charge \(\rho\). Each finite additivity or invariance equation holds once its finitely many arguments have been treated. When the value on a nonempty \(A\) is fixed, some remaining witness is positive there, so \(\rho(A)>0\).

**Filling.** Enumerate the pairs of a nonempty clopen \(U\) and a desired value \(w\in\Gamma\). At step \(n\) choose a coordinate of the shared sequence with index at least \(n\) and greater than every shared index used in the present test or in previously secured tests and subsets. Let \(T_b\) set that bit equal to \(b\) throughout the tree, leaving all other data unchanged. These continuous maps commute with changing the root and preserve the domains of the steps. Hence
\[
                         \eta=(T_1)_*\rho-(T_0)_*\rho
\]
is an invariant rational charge, where \((T_b)_*\rho(E)=\rho(T_b^{-1}E)\). It vanishes on sets ignoring the fresh bit. On the subset \(U'\) of \(U\) where this shared bit is one, \(\eta(U')=\rho(U)>0\). The subset is proper and nonempty by freedom of the bit. Replace the present vector charge \(\mu\) by
\[
                      \mu+\frac{w-\mu(U')}{\rho(U)}\,\eta .
\]
Its value at \(U'\) is now \(w\). Earlier secured values remain fixed. No level or terminal total changes. Every clopen uses finitely many bits, so its charge stabilizes. Each identity of invariance or additivity involves finitely many clopens and survives in the limit. The enumeration therefore gives filling charges. \(\square\)

## 7. Completing the graph

### 7.1. The spaces and their totals

For each \(i=0,1\) take a copy \(R_{1-i}\) of \(\Theta_i\) on side \(1-i\), and a copy \(J_i\) of \(\Theta_i\) on side \(i\). Preserve the cells \((c,z)\) and their charges. Write \(P_0,P_1\) for two copies of the Cantor space \(P\) of §5 on their indicated sides. Their charge is also copied.

For these copies it suffices to start with separate Cantor spaces carrying filling charges of the indicated totals, as constructed in §5. Rule 2 of §4 gives charge-preserving identifications cell by cell. Fix them before choosing the edges. In particular the identification with \(R_{1-i}\) preserves both \(c\) and \(z\), as needed for the loads in §8. The table records the charges on each side.

\[
\begin{array}{c|c|c}
 \text{space}&\text{total on side 0}&\text{total on side 1}\\ \hline
 \Theta&d\mathbf 1&0\\
 R&0&d\mathbf 1\\
 J&d\mathbf 1&0\\
 P&d\mathbf 1&d\mathbf 1
\end{array}
\]

The first row is already in the old forests. The last three rows add the same total on each side. Thus the side difference on the whole space remains \(\mathbf 1\). Take the finite disjoint union topology. Each summand is Cantor, so the union is a Cantor space. Write \(R_i(c,z),J_i(c,z)\) for the indicated cells, and omit \(z\) when taking their union over \(z\).

**Reading the construction.** The following display lists the routes used for the two injections. Vertical alignment is only for readability. In particular, the single arrow from a union means that the two source parts have disjoint images filling the target.

\[
 \begin{array}{rcl}
 \Theta_0&\longrightarrow&R_1\\
 R_0\sqcup J_0&\xrightarrow{\alpha}&J_1\\
 P_0&\xrightarrow{\mathrm{id}}&P_1\\ \hline
 \Theta_1&\longrightarrow&R_0\\
 R_1\sqcup J_1&\xrightarrow{\beta}&P_0\\
 P_1&\xrightarrow{\gamma}&J_0
 \end{array}
\]

The first three arrows start on side 0 and the last three on side 1. More edges will be needed for regularity and for the clopen matchings.

![Terminal sets feed the R copies. Alpha and beta each combine two domains. The identity arrow runs left from P₀ to P₁.](figures/assembly.png)
*Figure 4. For coverage from side 0 follow the filled arrowheads, including the identity from \(P_0\) to \(P_1\). For side 1 follow the arrows with open heads. Arrows with a common target have disjoint images. Each dashed line stands for \(d-2\) additional maps. The boxes are sets, so a circuit of boxes does not imply a cycle of points.*

### 7.2. Choosing the edges

**Fixed edges.** Join each terminal to its copy in \(R_{1-i}\). These edges add leaves to the old forests. Between \(P_0,P_1\) use the identity and \(L\) of §5. All these maps preserve charge. The two central neighbors at any point are distinct since \(L\) has no fixed point. In the graph of these two maps a cycle would exhaust both edges at each of its vertices. Its finite vertex set would therefore be a whole component. Yet from each point on \(P_0\), alternating \(L\) and the inverse identity in either direction reaches a dense orbit in the infinite space \(P_0\). A finite set is closed, so this is impossible.

**Ordinary additional edges.** Add the following maps one at a time using Lemma 4 with the indicated inherited charges.

* For each \(i,c,z\) add \(d-2\) separate homeomorphisms from \(R_{1-i}(c,z)\) to \(J_i(c,z)\). The totals agree since these are copies of the same terminal cell. Distinguish the first such map.
* Add \(d-3\) further homeomorphisms from \(P_0\) to \(P_1\). In degree three this step is empty.
* Add \(\beta:R_1\sqcup J_1\to P_0\) and \(\gamma:P_1\to J_0\). The table gives total \(d\mathbf 1\) at both ends of each map.

Each displayed map is onto its indicated target. The charges on the domains, including disjoint unions, are filling because every nonempty clopen contains a nonempty clopen in a single summand.

**The exceptional map \(\alpha\).** For each \(c\) use the following separate homeomorphisms, again one at a time:
\[
\begin{array}{ll}
 J_0(c,z)\longrightarrow J_1(c,z) & (z\ne0),\\
 R_0(c)\sqcup J_0(c,0)\longrightarrow J_1(c,0).&
\end{array}                                                        \tag{4}
\]
The source total minus target total is 0 for \(c\ne c_*\) and \(b_z\) for \(c=c_*\), counting the second line as \(z=0\). This uses \(\mu(R_0(c))=0\). For \(c=c_*\) choose one point \(x_z\) anywhere in the source, including either summand when \(z=0\). Subtract \(b_z\) times evaluation there from the source charge **only for choosing this map**. Lemma 4 applies and gives exactly (2) for the original charges. For all other colors use the charges unchanged.

The union in (4) gives \(\alpha:R_0\sqcup J_0\to J_1\). Its pieces have disjoint sources and disjoint targets. At every step the graph remains a forest. In particular no two of the maps have created parallel edges between the same points. No quotient or further lift of this graph is taken.

### 7.3. Degree and colors

Old vertices off the terminals already have degree \(d\). Each terminal gains one edge. Each \(R\) has its terminal edge, \(d-2\) edges to \(J\), and its edge in \(\alpha\) or \(\beta\). Each \(J_0\) has \(d-2\) edges to \(R_1\), one in \(\alpha\) and one in \(\gamma\). Each \(J_1\) has \(d-2\) edges to \(R_0\), one incoming from \(\alpha\) and one in \(\beta\). Each \(P_i\) has \(d-1\) internal edges to the other central copy and one external edge.

For each chosen terminal color \(c\ne3\), permute the palette so that local color 2 means \(c\) and local color 3 means global 3. Use the same permutation throughout that \(c\)-class on both sides.

| Edges | Color |
| --- | --- |
| Terminal to its \(R\) copy | Local 2 |
| The \(d-2\) maps between \(R\) and \(J\) | Local \(4,\ldots,d+1\) in order |
| \(\alpha\) from \(R_0\) | Local 1 |
| \(\alpha\) from \(J_0\) | Local 2 |
| \(\beta,\gamma\) | Global 3 |
| Between the two central copies | Every color except \(3\) and \(d+1\), one apiece |

At \(R_0\) the extra color is 1 and at \(R_1\) it is 3. At \(J_0\) the two extra colors are 2 and 3. At \(J_1\) they are 3 and exactly one of 1 and 2. Thus all incident colors are distinct. At a terminal the color \(c\) was missing. On the central copies the external color 3 is absent from the internal list. All the color tests are clopen.

Cut each map along the rows of the table. In particular the second map of (4) for \(c=c_*\) splits at \(R_0(c_*)\) and \(J_0(c_*,0)\). Only the part containing the distinguished point for \(z=0\) retains the discrepancy in (2). The other preserves charge. Orient each piece from side 0 to side 1 and unite pieces of the same global color. Their domains and images are disjoint within that color, so the union is a homeomorphism between clopens. The exceptional domains \(P_z\) of §3 are precisely the parts carrying \(x_z\). We may compute with the separate maps throughout. Restricting to these finitely many pieces or joining them preserves clopen and Borel instructions, and every move by a separate map is a move by its assigned color on that piece.

### 7.4. Minimality and absence of invariant probability

Every old vertex has a path to a terminal. Every terminal reaches \(R\). All points of \(R_1,J_1\) reach \(P_0\) by \(\beta\), all points of \(J_0\) reach \(P_1\) by reversing \(\gamma\), and points of \(R_0\) reach \(J_1\) by \(\alpha\). The identity joins \(P_1\) back to \(P_0\). Hence every component meets \(P_0\).

Two steps using \(L\) and the inverse identity realize \(L\) on \(P_0\). The closure of every component therefore contains all of \(P_0\). That closure is invariant because each label swaps its two clopen ends by a homeomorphism extended by the identity elsewhere. Since every component meets \(P_0\), the closure is the whole space.

The same maps give an identity of clopen sets up to words, in the notation of §2.3. Apply \(\beta^{-1}\), then \(\alpha^{-1}\) on \(J_1\), then \(\gamma^{-1}\) and the inverse identity on the resulting \(J_0\) part. This gives
\[
 P_0\simeq R_1+J_1\simeq R_1+R_0+J_0
                     \simeq R_1+R_0+P_0.
\]
An invariant probability on clopens would give equal mass to the two ends of any such word bijection, adding the masses of the tagged pieces. Cancelling the mass of \(P_0\) would give mass zero to the nonempty clopen \(R_1\sqcup R_0\). But every nonempty clopen has positive mass. Its images under finite words cover the space by minimality, and compactness gives a finite subcover. This contradiction rules out an invariant probability. Our signed charge has the exceptions in (2).

## 8. Checking all three lists

### 8.1. The clopen perfect matchings

By §3 and the side difference, integrating the loads of a clopen perfect matching gives (1). Therefore \(C(G)\subseteq M\).

For the reverse inclusion put a vector of \(t\) nonnegative integers on every edge. We specify all of them in the table. Here \(z\) refers to the last block of the relevant terminal deficit.

| Edge | Vector |
| --- | --- |
| Old edge | Last \(t\) entries of its original mark |
| Terminal to \(R\) | \(z\) |
| First map between \(R\) and \(J\) in a cell | \(\mathbf g-z\) |
| Other maps between \(R\) and \(J\) | \(0\) |
| \(\alpha\) from \(J_0(c,z)\) | \(z\) |
| \(\alpha\) from \(R_0\), and all of \(\beta,\gamma\) | \(0\) |
| Identity between central copies | \(\mathbf g\) |
| All other central edges | \(0\) |

At a terminal \(z\) completes the old sum. At an \(R\) the two contributions are \(z,\mathbf g-z\). At \(J_0(c,z)\) the first \(R\)-map contributes \(\mathbf g-z\) and \(\alpha\) contributes \(z\). At \(J_1(c,z)\) for \(z\ne0\), (4) makes the incoming contribution exactly \(z\). For \(z=0\) either possible origin gives zero. The identity supplies the whole sum on \(P_i\). Thus all incident sums equal \(\mathbf g\). For each coordinate allocate slots by edge color and match equal ranks in the two blocks as in §1.1. This gives clopen perfect matchings on the \(g_b\) copies. Add the \(d\)-copy matching and combine blocks to obtain every member of \(M\).

### 8.2. Borel matchings and covering just one side

A Borel matching covering side \(1-i\) must cover every \(A_j\) in \(H_i\). All their incident edges are old. Restricting to the matched edges at these vertices gives exactly the old-edge problem in §6.1. Consequently every such count belongs to \(S\). Both choices of side are available in the construction.

Conversely take \(k=n_r\). For a chosen source side, each old nonterminal sends copies along its incident old edges using coordinate \(r\) of the first block. At each such source the sum is \(k\). At each old target the sum received is at most \(k\), because the old marks give at most \(k\) and terminal sources now send elsewhere. All terminal and auxiliary sources send every copy along the corresponding arrow in §7.1. In each direction these arrows have disjoint target sets, all outside the old spaces. Each is injective on its stated domain. Thus at every target there is room for the indicated copies.

Apply the block rule of §1.1 to the sent loads. In color order allocate consecutive blocks starting at copy 1 at each end. An edge carrying \(a\) copies gets a block of length \(a\) at both ends. Pair the two blocks in order. The blocks exhaust a source and can leave a final unused segment at a target. Since all loads are locally constant, the partner and unused-copy tests are clopen. This gives the two injections.

Use the universal \(d\)-copy matching and disjoint blocks to obtain the two injections for all \(k\in S\). By §2.1 they yield perfect matchings with Baire class one instructions on the same edges. Each such matching is Borel. The old-edge obstruction already excludes all remaining counts, even for Borel coverage in either single direction. This proves parts 1 and 2.

### 8.3. Words and expansion

With \(D'=R_1\sqcup R_0\), the identity of §7.4 reads
\[
                        P_0\simeq P_0+D'.
\]
Every component meets this nonempty clopen by minimality. Finitely many word images cover \(V\) by compactness. Partition the cover into disjoint clopens by using the first available image. The inverse words embed \(V\) into \(aD'\) for some finite \(a\), using a separate tag for each image. Iterating the displayed equality yields \(P_0\simeq P_0+2aD'\). It follows that \(2V\preceq P_0\). The identity also gives \(P_0\simeq P_1\). For each side we now have \(2V_i\preceq P_i\preceq V_i\). Proposition 3 proves the claimed formula for \(W(G)\).

Finally for a nonempty finite one-sided set \(F\) the forest consisting of its incident edges and their endpoints has \(d|F|\) edges and \(|F|+|N(F)|\) vertices. There is at least one component, hence \(d|F|\le |F|+|N(F)|-1\). This proves the expansion bound and completes Theorem 1. \(\square\)

## 9. What changes with an invariant probability?

**Corollary 5.** Among the graphs of §1.1 admitting an invariant probability on clopens, the possible pairs \((C(G),B(G))\) are exactly
\[
 d\in M\subseteq S,\qquad M,S\text{ additive submonoids of }\mathbb N_0 .
\]
Every pair occurs on a forest with \(d+1\) colors. Here we impose neither minimality nor full support of the probability.

**Proof.** Necessity follows from addition of matchings and the unit load. For sufficiency first construct a forest with \(C=B=S\). Choose generators \(d,g_1,\ldots,g_t\) of \(S\) by the residue argument of §3, using \(g_1=d\) if there are no other residues. Use its vector \(\mathbf g\) and box \(D\).

Take two types, one on each side. At each vertex allow all ordered lists of \(d\) distinct colors out of \(d+1\), with one vector in \(D\) per color and sum \(\mathbf g\). The same lists are allowed on both sides, so each edge of an allowed star occurs in one at its other end. Use the compact space of marked trees of Appendix A.2 with these pairs as the game colors. The distance marks make each component a tree. To see that no point is isolated, choose a mark index beyond those tested in a given neighborhood. At that index interchange the root's mark with a different palette color throughout the tree. All inequalities between marks persist, and the root now distinguishes the two points in the neighborhood. Joining the finitely many clopen restrictions with the same original color gives one partial homeomorphism because that color occurs at most once per star.

Each coordinate \(b\) gives a clopen perfect load of sum \(g_b\), so \(S\subseteq C\). Conversely take a Borel perfect matching on \(k\) copies. Its edge loads sum to \(k\) at every vertex. Apply Lemma A.3 with lower bound \(k\) on side 0 and upper bound \(k\) on side 1. The same lists occur at both ends. Hence the values sum to exactly \(k\) on every allowed list. To compare the values of one vector in two colors, complete each list using the same remaining \(d-1\) colors and vectors. Subtraction shows that the two values agree. The resulting function of the vector alone satisfies (1) for the generators of \(S\). The finite test of §3 gives \(k\in S\).

To obtain an invariant probability, fix one allowed list and use it at every vertex, with all free bits zero. We realize the \(d\) moves as probability-preserving involutions with no nonempty reduced return. For \(n\ge1\) let \(K_n\) be the finite ball of reduced words of length at most \(n\) in the \(d\) involutions. Each letter permutes \(K_n\) by prepending and reducing whenever the result stays in the ball, fixing the other words. This is an involution. A nonempty reduced word of length \(n\) acts nontrivially on \(K_n\), since it sends the empty word to that word.

Take the product of the permutation groups of the \(K_n\), together with the permutation group of two points. Give this compact group its normalized Haar probability. Each letter acts by left translation by its tuple of permutations, using the transposition in the two-point coordinate. These translations preserve probability. No nonempty reduced word fixes a point, by the coordinate of its length. The image of \(0\) under the two-point permutation gives the side, which changes at every move.

Use the coloring procedure of Lemma A.2 directly on the permutation product. For each \(j\), join distinct points within \(j\) moves. There are at most \(d\) choices for the first step and \(d-1\) thereafter on a shortest path, since each move is an involution. This gives the same degree bound as in that lemma. Finite coordinate prefixes distinguish each point from its finitely many neighbors, so the Borel greedy coloring supplies the marks. Two distinct vertices of the tree are joined by a nonempty reduced path, which acts without fixed points. They therefore correspond to distinct product points, and if their distance is at most \(j\) they receive different \(j\)-marks. Reading the marked tree at each point is Borel and intertwines the translations with rerooting. The image probability is invariant under each color of the list. The other colors have domains of mass zero.

Now take the disjoint clopen union of this forest and the forest of Theorem 1 for \((M,\mathbb N_0)\). Use the same palette on both. An edge matching restricts to each summand, and two such matchings combine, preserving the required regularity. The spectra are therefore \(S\cap M=M\) and \(S\cap\mathbb N_0=S\). Give the first summand the probability just constructed and the second mass zero. \(\square\)

For example \(d=4\), \(M=4\mathbb N_0\) and \(S=2\mathbb N_0\) give different spectra, both with infinitely many gaps. Proposition 2 rules out this pair without an invariant probability.

### 9.1. Remaining questions

**Minimality and invariant probability.** The construction in Corollary 5 has two invariant clopen parts. Which pairs are possible with an invariant probability and every component dense? In that case every invariant probability has full support. Indeed, finitely many word images of pieces of any nonempty clopen cover the space by minimality and compactness. A nonempty clopen of mass zero would then force the entire space to have mass zero.

Full support has an immediate consequence for one-sided coverage. The two sides have equal mass, since summing the masses of all color domains counts side 0 exactly \(d\) times and summing the masses of their ranges counts side 1 exactly \(d\) times. Give each copy the same mass as its original. A clopen injection along edges preserves this mass on its finitely many pieces. Its unused target set is clopen and has mass zero, so it is empty. Thus under full support any such injection is already a perfect matching.

For the minimal case, [Paper 11, Theorem A](../invariant-matchings/offlinepaper.html) gives a realization for every pair in Corollary 5. Take both Borel one-sided lists equal to \(S\). The complement rule holds since \((d-1)k\) is a sum of \(d-1\) copies of \(k\in S\). The Borel perfect list is then \(S\), and the clopen perfect list is \(M\).

**One-sided coverage.** In the examples of Theorem 1, clopen coverage of either prescribed side has exactly the same counts as Borel perfect matching. What can happen on other graphs?

Suppose a matching covers side 0 on \(k\) copies. Its loads \(\ell\) sum to \(k\) at every vertex of side 0 and to at most \(k\) at every vertex of side 1. Replace each load by \(k-\ell\). The sums become \((d-1)k\) on side 0 and at least \((d-1)k\) on side 1. At each vertex of side 1 keep only the first \((d-1)k\) slots in color order. The sums on side 0 can only decrease. The slot rule of §2.2 now covers side 1 on \((d-1)k\) copies. The operation preserves clopen and Borel regularity and works with the sides interchanged.

Now return to the setting of Theorem 1, with no invariant probability. For each side \(i\), let \(U_i\) and \(T_i\) denote the counts for clopen and Borel coverage of side \(i\), respectively. Each list is a numerical semigroup by addition and Proposition 2. Put \(h=d-1\) and \(hA=\{ha:a\in A\}\).

**Companion results.** The draft *Which copy counts cover one prescribed side?* treats the two regularities separately. For either one, every pair of numerical semigroups containing \(d\) and satisfying the complement rule in both directions occurs.

The note *Borel perfect matchings without clopen coverage of either side* and [Paper 3, Theorem 1](../one-sided-matchings/offlinepaper.html) give a simultaneous realization on a single minimal forest. Its conditions on the four numerical semigroups and the additive submonoid \(M=C(G)\) are
\[
 \begin{aligned}
 &d\in M\subseteq U_i\subseteq T_i,\\
 &hU_i\subseteq U_{1-i},\qquad hT_i\subseteq T_{1-i}
 \end{aligned}
 \qquad(i=0,1).
\]
The Borel perfect list is then \(T_0\cap T_1\), since injections in both directions give a Borel perfect matching by the construction of §2.1.

For example, Paper 3 takes \(d=3\), \(M=3\mathbb N_0\), \(U_0=\langle3,4,5\rangle\), \(U_1=\langle2,3\rangle\) and \(T_0=T_1=\mathbb N_0\). A Borel perfect matching exists on one copy although no clopen matching covers either side. On two copies only side 1 admits clopen coverage. On four copies either side can be covered by a clopen matching, but no single clopen matching covers both. The companion results await human verification. The proof of Theorem 1 uses none of these companion results.

**Bijections by words.** Suppose two and three copies admit clopen perfect matchings. Can we move one copy of the left side onto one copy of the right by clopen pieces following paths? Proposition 3 gives an affirmative answer if both sides are properly infinite. The next section gives a negative answer even when one side is properly infinite.

## 10. When one copy fails even by words

The tempting calculation is \(3-2=1\). Subtract the two-copy load from the three-copy load. The sum at every vertex is one, but some edges may now carry negative integers. To obtain a bijection this way one would have to remove two matched copies from three. We will arrange that this cancellation is impossible.

**Theorem 6.** Let \(t\ge2\) and \(d\ge\max\{t+2,2t-1\}\) be integers. There is a minimal \(d\)-regular bipartite Cantor forest as in §1.1, with no invariant probability, for which
\[
             C(G)=W(G)=\{0\}\cup\{k\in\mathbb N:k\ge t\}.
\]
For \(t=2\) and every \(d\ge5\) we can also require that exactly one prescribed side be properly infinite.

The counts \(t,t+1\) are coprime. Thus \(\gcd(C(G))=1\) while \(1,\ldots,t-1\) are all absent from \(W(G)\). Corollary 9 compares two forests with exactly the same edge spectra. We use finitely many colors. We do not specify the Borel spectrum or require the \(d+1\) colors of Theorem 1.

To exclude the small counts we give every clopen a value that every edge preserves. To produce the matchings we split the left side into \(d\) pieces. Each piece will supply one copy of a whole extra sheet on the right as soon as we use \(t\) copies of the piece. We first explain the arithmetic that makes this possible.

### 10.1. A value that detects small counts

A **cone** is a commutative monoid with zero in which \(a+b=0\) forces \(a=b=0\). Write \(a\le b\) if \(a+c=b\) for some \(c\). The cone is simple if, for each \(a\ne0\) and each \(b\), some positive integer \(n\) satisfies \(b\le na\). It is divisible if \(nx=b\) is solvable for every \(b\) and every positive \(n\). Refinement means that two finite lists with equal sum are the row and column sums of a matrix over the cone. To pass from two-by-two refinement to two rows and many columns, group all but the first column, refine and repeat on the grouped column. For more rows group all but the first row in this two-row construction, then repeat on that group. If one list is empty, the cone condition forces every entry of the other list to vanish.

Start with the finite cone \(D\) consisting of the vectors in \(\{0,\ldots,t-1\}^d\) and one extra element \(p\). Add coordinates as usual until any coordinate reaches or exceeds \(t\), at which point the result is \(p\). Set \(p+x=p\) for all \(x\). Addition is associative because vectors outside the box in \(\mathbb N_0^d\) stay outside under further addition. A sum can be zero only if both terms are zero. Every nonzero element reaches \(p\) by repetition, and \(b+p=p\) for every \(b\), proving simplicity.

Let \(a_j\) be the \(j\)-th unit vector and put \(u=a_1+\cdots+a_d\). We have
\[
        ta_j=p=p+u,\qquad
        ku=2ku\quad\Longleftrightarrow\quad k=0\ \text{or}\ k\ge t .
\]
Indeed, for \(0<k<t\) all coordinates of \(ku\) are \(k\). Doubling either changes all of them or leaves the box. For \(k\ge t\) both sides equal \(p\). The first equality will allow the extra sheet. The second will exclude small counts.

We use the method of Boldrini and Prasad [BP26, proof of Proposition 3.11]. They start from a finite truncated cone, pass to a countable refinement cone and realize it as the type semigroup of certain minimal Cantor actions [BP26, Corollary 6.14 and Remark 6.15]. Here each coordinate has its own threshold, so even \(t\) copies of a single \(a_j\) reach \(p\). We need a single minimal homeomorphism and a finite-degree forest with specified edges.

**Embedding the box.** We will embed \(D\) in a countable simple divisible refinement cone \(Q\). Wehrung's theorem [Weh98, Corollary 2.7] gives a stronger embedding. We give the argument we need, following [Weh98, Lemma 2.3] for the passage to a simple cone.

**Adjoining a root.** In a countable cone \(H\), given \(a\) and \(n\ge1\), we want a root \(r\) with \(nr=a\). We also want \(x+r=y+r\) whenever \(x+a=y+a\) in \(H\). For \(a=0\) take \(r=0\). Otherwise identify pairs \((b,j)\in H\times\mathbb N_0\) having the same
\[
                  \bigl(j\bmod n,\ b+\lceil j/n\rceil a\bigr).
\]
This respects addition. Increasing \(j\) by a fixed amount increases the ceiling by an amount determined by the residue. Only \((0,0)\) represents zero, since no positive multiple of \(a\) vanishes. Thus the quotient is a cone and \(b\mapsto[(b,0)]\) embeds \(H\). Both requirements hold for \(r=[(0,1)]\), since the ceiling is one at \(j=1\) and at \(j=n\).

**Adjoining a refinement.** Given \(a+b=c+e\), a zero row or column sum allows us to fill that row or column with zeros and the other with the prescribed sums in the opposite direction. Otherwise start with \(H\times\mathbb N_0^4\), viewing the four new generators as entries of a square. Impose row sums \(a,b\) and column sums \(c,e\). In any additive context, replacing a row or column by its sum or conversely preserves whether the expression is zero, since the four sums are nonzero. Thus the quotient is a cone.

To check injectivity, observe that every replacement preserves equality of the two diagonal totals of the multiplicities. When these totals agree, remove all possible complete columns. The difference between upper and lower multiplicities is the same in both columns, so only copies of a single row remain. Evaluate the removed columns and remaining rows by their prescribed sums and add the old part. Adding a column adds exactly its value. Adding a row either increases the remaining row count by one or combines with an opposite row to form two columns, using \(a+b=c+e\). Thus the evaluation survives every replacement and distinguishes the old elements.

**Meeting all requests.** Start at \(D\). Both extensions preserve countability. At each stage \(i\) enumerate the current elements and list all requests for roots and squares on them. Process request \(j\) of stage \(i\) at step \(\langle i,j\rangle\), using a pairing of nonnegative integers with \(\langle i,j\rangle\ge i\). Identify each cone with its image. The union \(H_\infty\) is a countable cone with refinement. It also has the following property for \(n\ge1\).
\[
 x+a=y+a\quad\Longrightarrow\quad
 \exists r\ \bigl(nr=a\ \text{ and }\ x+r=y+r\bigr).
\]
Indeed, the elements of any given equality occur together at a stage where the equality already holds by injectivity. The request for the root of \(a\) from that stage takes account of this equality.

**The simple part.** In \(H_\infty\) call \(x\) full if \(x\le p\le nx\) for some positive \(n\). Keep zero and all full elements. This gives a subcone containing \(D\), since \(p+p=p\) and every nonzero element of \(D\) reaches \(p\). If \(nr=x\) with \(n\ge1\) and \(x\) full, then \(r\le x\le p\) and some multiple of \(nr\) dominates \(p\). Thus \(r\) is full and the subcone is divisible. For \(x\) full and \(y\) in the subcone, write \(y+c=nx\) in \(H_\infty\). Then \(x\le c+x\le(n+1)x\le p\), so \(y+(c+x)=(n+1)x\) witnesses simplicity inside the subcone.

Two full elements have a common full summand. First take arbitrary \(x,y\) in \(H_\infty\) with \(x\le ny\), \(n\ge0\). We show that some \(r\le x,y\) satisfies \(x\le nr\). For \(n=0\) we have \(x=0\) and take \(r=0\). For \(n+1\) refine \(x\le ny+y\) to write \(x=b+c\) with \(b\le ny\) and \(c\le y\). By induction take \(s\le b,y\) with \(b\le ns\). Refine two decompositions of \(y\) with first summands \(s,c\). The sum \(r\) of all entries except the lower right satisfies \(s,c\le r\le y\) and \(r\le s+c\le x\). Hence \(x\le(n+1)r\). For full \(x,y\) we can choose \(n\) with \(x\le p\le ny\), and \(x\le nr\) then makes \(r\) full.

To refine \(a+b=c+e\) inside the subcone, handle a zero row or column sum as before. Otherwise take a common full summand \(r\) of all four elements and write \(a=r+a'\), and likewise for the others. Apply the root property with \(n=2\) to one occurrence of \(r\) on each side, then to the other. We obtain full \(v,w\) with \(2v=2w=r\) and
\[
           (v+a')+(w+b')=(v+c')+(w+e').
\]
Refine this equality in \(H_\infty\). To restore the original sums, choose a common full summand \(s\) of \(v,w\), write \(v=s+h\), \(w=s+k\), and take \(2\ell=s\). Add to the refinement the matrix
\[
             \begin{pmatrix}h+\ell&\ell\\ \ell&\ell+k\end{pmatrix}.
\]
Its row and column sums are \(v,w\). Thus the new sums are the prescribed ones. Each new entry dominates \(\ell\) and lies below its row sum, hence is full. This gives refinement in the simple subcone without cancelling any summand.

Let \(Q\) be this simple subcone. It is countable since \(H_\infty\) is countable. The embedding of \(D\) is injective, so the tests for \(ta_j\) and \(ku\) survive.

**Realizing sums by clopen partitions.** We need a Cantor space \(X\) with a finitely additive \(Q\)-valued measure \(\mu\) on its clopens, nonzero on nonempty sets, with \(\mu(X)=u\). We require that every expression for \(\mu(U)\) as a finite sum be realized by a clopen partition of \(U\) with those values, allowing empty parts of value zero. This is the splitting property of [BP26, Definition 2.12]. We give a direct construction in the spirit of [BP26, Proposition 5.2 and Theorem 5.3].

Fix any Cantor space \(X\). Its clopens are countable since each is a finite union of members of a countable base. Enumerate all triples \((U,a,b)\) of a clopen and two elements of \(Q\). Start with \(X\) as one cell of value \(u\). For each triple, first cut the current cells along \(U\). Whenever a cell breaks into two nonempty pieces, give both pieces the same value \(c\) with \(2c\) equal to the old value. Divisibility gives \(c\), and it cannot be zero.

If \(a+b\) is now the value of \(U\), refine the sum of its cell values against \(a+b\). In each row cut the cell into clopens with the two indicated values. A zero entry gets the empty set. For two nonzero entries use any proper nonempty clopen subset and its complement in that cell. The columns give the requested cut. Every later step preserves the sum on every earlier union of cells. Thus each clopen acquires a permanent value, nonzero for a nonempty clopen since \(Q\) is a cone. A common stage proves finite additivity. Every valid binary request succeeds when its triple is processed, and iteration realizes finite sums.

Add the values on finite tagged unions. Refining the values of the separate pieces against a requested list gives the same property on the union. Two nonempty clopens of equal value now admit a value-preserving homeomorphism by the alternating construction of §4, rule 2. When a cell splits, prescribe the values of both pieces. Their sum is the value of the paired cell, and both values are nonzero, so both new pieces there are nonempty. This uses no cancellation. Extending the map to an automorphism of an ambient space would also require matching the complements.

### 10.2. A minimal homeomorphism preserving the values

**Lemma 7.** There is a homeomorphism \(L:X\to X\) preserving \(\mu\) for which every two-sided orbit is dense.

**Proof.** We use two properties of the clopen values. First, nonempty clopens of equal value admit a value-preserving homeomorphism. Second, given disjoint nonempty clopens \(D,R\), one can partition \(D\) into finitely many nonempty clopens, each having the value of some subclopen of \(R\). These subclopens of \(R\) may overlap.

The first property was proved in §10.1. For the second put \(r=\mu(R)\). By simplicity \(\mu(D)+x=mr\) for some \(x,m\). Refine this equality against \(m\) copies of \(r\). Realize the row for \(D\) by a clopen partition and discard zero entries. Each remaining entry is a summand of \(r\), so it occurs on a nonempty subclopen of \(R\). This is the only use of simplicity and refinement in the proof. For the signed charges of §5 both properties were verified there.

**Permanent transitions.** Start with \(F\) the identity on \(X\) and \(B=X\). At each stage \(F\) is a value-preserving homeomorphism and the clopen \(B\) is the union of the tower bases. Put \(T=F^{-1}B\). The transitions \(x\mapsto F(x)\) with \(x\notin T\) are permanent. Call two points linked if one can get from one to the other by finitely many permanent transitions in either direction. We maintain two facts. Every point is linked to a base point, and every \(x\) is linked to \(F(x)\), including when \(x\in T\). Thus the temporary closing transitions do not change the equivalence classes.

**Reducing the bases.** We can replace \(B\) by any nonempty clopen \(R\subseteq B\). If \(B\setminus R\) is nonempty, partition it by the second property. For each piece \(P\) choose an equal-valued clopen \(E\subseteq R\) and identify \(P\) with \(E\) by the first property. Do the following for one piece at a time.

Let \(\sigma\) exchange \(P,E\) by this identification and its inverse and fix everything else. Replace \(F\) by \(\sigma F\) and remove \(P\) from the current bases. The new map preserves values by additivity on the three clopen parts. All old permanent transitions remain permanent. For \(p\in P\) and \(e=\sigma p\), the old link from \(e\) to \(F^{-1}(e)\) and the new permanent step from \(F^{-1}(e)\) to \(p\) link the two points \(e,p\). Hence each removed base point is linked to a retained one, and every point is linked to its new image. This proves both facts at the new stage. Reuse of parts of \(R\) causes no conflict.

**Visits and diameters.** Enumerate the nonempty clopens. At step \(n\ge1\) let \(U\) be the next one. The points linked to \(U\) form the open set \(\bigcup_{j\in\mathbb Z} F^j(U)\), by the second fact. This set meets \(B\) by the first. Choose \(R\) in that intersection, nonempty clopen of diameter less than \(1/n\), and reduce the bases to \(R\). Every point is now linked to \(U\).

Apply the same reduction to the inverse map, whose bases are the current tops. Its permanent transitions are the old ones reversed. Choose the new bases of the inverse to have diameter less than \(1/n\), then return to the forward map. Each reduction shrinks both the base and top sets by inclusion, since permanent transitions stay permanent. The visits to \(U\) therefore survive, and both diameters are now less than \(1/n\).

**Passing to the limit.** Write \(L_n,B_n,T_n\) for the map, bases and tops at the end of step \(n\).

For \(m\ge n\), the maps \(L_m,L_n\) agree off \(T_n\). Since both are bijections, both send \(T_n\) onto \(B_n\). Thus their uniform distance is at most the diameter of \(B_n\). The inverses agree off \(B_n\) and differ by at most the diameter of \(T_n\). Both sequences converge uniformly, and passing to the two compositions shows that the limits are mutually inverse. Call the forward limit \(L\).

For a fixed clopen \(U\), the indicators \(1_U\circ L_n^{-1}\) eventually agree everywhere with \(1_U\circ L^{-1}\) by uniform continuity of \(1_U\). Thus \(L_n(U)=L(U)\) eventually. This proves preservation without subtracting any values. Every point was linked to each nonempty clopen at its appointed step. Each such finite path uses only permanent transitions and so remains a path for \(L\). Every orbit is dense. \(\square\)

### 10.3. Adding edges without subtraction

**Lemma 8.** Let a forest be presented by finitely many named clopen matchings on a compact metrizable zero-dimensional space, with each edge listed once. Let \(A,B\) be disjoint nonempty Cantor clopens. Suppose their clopens carry finitely additive \(Q\)-valued measures, nonzero on nonempty sets, with the splitting property of §10.1 and equal total values. There is a value-preserving homeomorphism \(A\to B\) whose addition keeps the graph a forest, counting parallel edges as a cycle of length two.

**Proof.** Use the finite permutation argument of Lemma 4. There is one issue to check in \(Q\). Given a nonempty clopen \(D\) of value \(q\) and \(s\) forbidden maps, choose \(N>2s\). By divisibility write \(q=Np\). Since \(q\ne0\), also \(p\ne0\). The splitting property gives \(N\) nonempty pieces of value \(p\), and §10.1 identifies them with a single reference piece. Every required piece value is prescribed, so no subtraction is needed.

The rest of Lemma 4 now applies. The space of preserving maps is nonempty by §10.1 and complete because images of clopens stabilize under uniform convergence of inverses. The open conditions excluding short cycles depend only on the named moves and the topology. In the density step for length \(n\), avoid every word of length at most \(n-1\) in the current homeomorphisms and their inverses. This covers all returns through the graph remaining after a cell's edges are deleted. The separation for lengths up to \(n-2\) still excludes cycles visiting the reconnected edges twice or more. Induction and Baire category finish the proof. \(\square\)

### 10.4. One extra sheet on the right

**Proof of Theorem 6.** Apply the construction of §10.1 with total \(3u\) and partition the space into three clopens \(X,Y,Z\) of value \(u\) each. These totals are nonzero since \(u\ne0\) and \(Q\) is a cone. Use a value-preserving homeomorphism of §10.1 to identify \(Y\) with a copy of \(X\). The same is possible for \(Z\), whose identification we leave open. Put \(V_0=X\) and \(V_1=Y\sqcup Z\). Every edge we put in will preserve the value of every clopen in its domain. Hence so will each word and, by finite additivity, each clopen bijection by words. On \(k\) copies this forces \(ku=2ku\). Section 10.1 already rules out \(1\le k<t\).

Split \(X\) into clopens \(A_1,\ldots,A_d\) of values \(a_1,\ldots,a_d\), and write \(B_j\) for the copy of \(A_j\) in \(Y\). Put in the identity \(I:X\to Y\) and the map \(L:X\to Y\) of Lemma 7, using the identification of \(Y\) with \(X\). As in §7.2, these two maps have distinct images at every point. A cycle would be a finite component, whereas every component meeting \(X\) contains a dense orbit in \(X\). Add \(d-t-2\) further maps from \(X\) onto \(Y\), one at a time by Lemma 8. Thus the current degrees on \(X,Y,Z\) are \(d-t,d-t,0\).

**One block for each piece.** The \(j\)-th block will give a bijection on tagged slots
\[
                        tA_j \longrightarrow tB_j\sqcup Z .
\]
The two values are \(ta_j=p\) and \(ta_j+u=p\). To see how this bijection gives edges, refine the equality into a matrix with \(t\) rows for the input slots and \(t+1\) columns for the output slots. Split each slot into clopen pieces of its row or column values. Omit the zero entries.

For each remaining entry forget the slot numbers temporarily. The two pieces now lie in opposite sides of the actual graph, with equal value. Apply Lemma 8 to put in a new edge map between them, keeping all earlier maps fixed. Use a separate color for each entry. In particular a pair already used cannot occur again, since parallel edges would give a cycle of length two. Restore the slot numbers. In each slot we still have exactly its original partition, so the new maps together give the displayed bijection.

The block contributes \(t\) edges at every point of \(A_j\) and \(B_j\), and one at every point of \(Z\). After all \(d\) blocks every degree is \(d\). We used at most \(d-t+dt(t+1)\) colors, and the graph is a simple forest.

Every component meets \(X\), since each vertex on the right has a neighbor in \(X\). Walking by \(L\) and back by \(I\), or in reverse, gives a dense orbit in \(X\). As in §7.4, the closure of a component is invariant under every color. It contains \(X\), so it contains every component and is the whole space.

An invariant probability would give \(X,Y\) equal mass by \(I\). Summing invariance over all colors counts each vertex \(d\) times and gives equal mass to \(X\) and \(Y\sqcup Z\). This forces the nonempty clopen \(Z\) to have mass zero, contradicting full support by §9.1.

### 10.5. Reading the matchings from the blocks

Fix \(t\le k\le2t-1\). Then \(k\le d\) by the degree bound. Give load one to every edge of the first \(k\) blocks and zero to the other blocks. At each point of \(Z\) this supplies exactly \(k\). At a point of \(A_j\) or \(B_j\) it supplies \(t\) if \(j\le k\) and zero otherwise.

The deficits agree across each identity edge \(I:A_j\to B_j\). Give that edge load \(k-t\) for \(j\le k\) and \(k\) for \(j>k\). Give every other initial edge load zero. All loads are nonnegative and locally constant, and the incident sums are now \(k\) everywhere.

![Four blocks on two slots each. The first three supply the extra sheet Z once each. Their identity loads are one, and the last identity load is three.](figures/blocks.png)
*Figure 5. Take \(t=2,d=4,k=3\). Each solid arrow uses a whole block. Its two slots at each point of \(A_j\) supply two at each point of \(B_j\) and one at each point of \(Z\). The three active rows use three separate copies of the same \(Z\). The dashed row has load zero. The identity loads complete all four rows.*

By §1.1 these loads give clopen perfect matchings. Every integer at least \(t\) can be reduced to the interval from \(t\) to \(2t-1\) by repeatedly subtracting \(t\) while the count is at least \(2t\). Addition of matchings restores the subtracted copies. Since \(C(G)\subseteq W(G)\), the exclusion in §10.4 proves both asserted equalities.

### 10.6. Why one properly infinite side does not suffice

Take \(t=2\) and \(d\ge5\). There is at least one extra map from \(X\) to \(Y\) besides \(I,L\). In place of one such map use Lemma 8 to add a value-preserving homeomorphism \(X\to Z\). Use this map to identify \(Z\) with \(X\). In the last block replace the single output slot \(Z\) by the whole sheet \(Y\). This is possible since both sheets have value \(u\). Even where this slot overlaps \(B_d\), its tag is different. As before, add all the block maps on the underlying graph by Lemma 8.

The initial change costs \(Y\) one edge per point and gives \(Z\) one. The last block restores both degrees. Minimality and the contradiction to invariance follow as before. The matchings for two and three copies use just \(I\) and the first two or three blocks. Thus they survive, all larger counts follow by addition and the value obstruction still excludes one.

The two identifications give \(V_1\simeq2X\) and the two-copy matching gives \(2X\simeq2V_1\). Hence \(V_1\simeq2V_1\), so \(V_1\) is properly infinite. If \(X\) were too, Proposition 3 and \(\gcd(2,3)=1\) would give \(1\in W(G)\), a contradiction. Interchange the sides to prescribe the other orientation. \(\square\)

Thus in degrees five and seven, for example, the clopen and word spectra are exactly \(\{0,2,3,4,\ldots\}\).

**Corollary 9.** For each \(t,d\) in Theorem 6 there are two minimal \(d\)-regular Cantor forests without invariant probability with identical clopen and Borel perfect matching spectra but different word spectra. Their word spectra differ at exactly \(1,\ldots,t-1\).

**Proof.** Take \(G\) from Theorem 6 and put \(M=C(G)\), \(S=B(G)\). Since \(S\) is additive and contains \(M\), it is cofinite. Also \(d\in M\). Apply Theorem 1 to this pair in degree \(d\). The second forest has word spectrum \(\gcd(M)\mathbb N_0=\mathbb N_0\) since \(t,t+1\in M\). The first misses exactly \(1,\ldots,t-1\). \(\square\)

## Appendix A. From Borel edge loads to a finite table

In §6 a load can depend on the entire marked tree. The game below extracts a single integer from each edge kind. The extracted table satisfies all source lower bounds and target upper bounds simultaneously. We do not assert that the original load is constant on a kind.

The proof uses the determinacy method of [Mar16]. The device of directing points of a nonfree component toward disjoint cycles is related to [BCCG24, Lemma 4.2]. We include all details of the reduction for integer bounds.

### A.1. Rooted types and the exceptional trees

**Stars and trees.** Fix \(d\ge3\), a finite set of vertex types, each assigned to side 0 or side 1, and a finite set \(\mathcal C\) of edge colors. A star consists of a central type and between two and \(d\) colors, each with a type on the opposite side. A star may carry additional data from a finite set. These data belong to the central vertex and need not agree across an edge. Fix a nonempty finite list of allowed stars with the following extension property. If a color joining types \(\tau,\tau'\) occurs in an allowed star centered at \(\tau\), it occurs with the same types in some allowed star centered at \(\tau'\).

Let \(\mathcal T\) consist of rooted trees carrying a type, the additional star data and one free bit at each vertex, and a color on each edge. Require the star at every vertex, including its additional data, to be allowed. Identify trees by rooted isomorphisms preserving all these data. Colors at a vertex are distinct, so the colors on the path from the root name the vertex. The finite rooted balls make \(\mathcal T\) compact metrizable and zero-dimensional. Every allowed star occurs. Indeed, fill the stars outwards. At a new vertex only the incoming edge is prescribed, and the extension property supplies a star. For a color \(\gamma\) present at the root write \(\gamma\cdot t\) for \(t\) rerooted across that edge. This is an involution on a clopen set.

In §6.1 the types are the levels, and a color for the game records both the graph color and the vector. The ordered list and any distinguished position are data of the star. The last coordinates of the vector play no special role in the game. We use \(h=d-1\) in the marking bounds below.

**Rigid trees.** The rooted type of a vertex is the tree rerooted there, a point of \(\mathcal T\). Call a tree rigid if distinct vertices have distinct rooted types. The rigid trees form an invariant Borel set \(P\). Indeed, two distinct reduced color words from the root, allowing the empty word, reach distinct vertices whenever both paths exist. Here reduced means that consecutive colors differ. Equality of the rooted types at their ends is closed on the clopen set where both words are defined. The nonrigid set is the union of these tests over countably many pairs of words. On \(P\) the component of a point under rerooting is a copy of its tree.

**Lemma A.1 (a choice on nonrigid trees).** There is a Borel map \(a\) assigning to every nonrigid \(t\) a color present at its root such that

1. never \(a(t)=\gamma\) and \(a(\gamma\cdot t)=\gamma\) together, and
2. the points \(t,\ a(t)\cdot t,\ \ldots\) eventually run around a fixed finite cycle.

Consequently, in a nonrigid tree, following \(a\) from any vertex gives a ray without backtracking along which the free bits are eventually periodic.

**Proof.** On the nonrigid trees form the multigraph \(Q\) joining \(t\) to \(\gamma\cdot t\) for each present color \(\gamma\). It has no loops since sides alternate. It may have parallel edges. The map from the vertices of a tree to its component in \(Q\) is bijective on stars. For a nonrigid tree take distinct vertices of the same rooted type. Consecutive colors on the path between them differ, so the path projects to a nonempty closed walk in \(Q\) without immediate reversal. A forest has no such walk. Hence every component of \(Q\) contains a cycle, possibly of length two.

Code each rooted type by an infinite binary sequence recording its finite balls. Fix a word of colors for a directed simple cycle and prescribe a different binary prefix of the same length at each of its positions. Test at a starting point whether the word is defined, returns to the start, has the prescribed prefixes and has consecutive colors distinct, including at the join. These are Borel tests. They allow a cycle of length two using two different colors.

For fixed data the cycles passing the test are pairwise vertex-disjoint. A common vertex would have the same position in both cycles by its prefix, and reversing the word up to that position would recover the same start. There are countably many choices of data, and every simple cycle occurs since a single prefix length distinguishes its finitely many vertices. Process the choices in order. At each step keep every cycle passing the test that misses the vertices already kept. This is Borel, since the maps to the successive positions are partial homeomorphisms. A component containing any cycle therefore contains a kept one, either that cycle or an earlier one meeting it.

On a kept cycle let \(a\) point forward in the selected direction. Elsewhere choose a color decreasing the distance in \(Q\) to the union of kept cycles, fixing one choice for each nonempty set of such colors. The distance is finite. To test whether it is at most \(n\), enumerate all color words of length at most \(n\), check their domains, and test their endpoints for membership in a kept cycle. That membership is Borel by the construction above. Thus the distance is Borel. It decreases to zero, after which the path follows a kept cycle. This proves property 2. For property 1, an edge chosen at a point off the kept cycles leads to a point strictly closer to them, whose own choice leads still closer or forward along a cycle. On a kept cycle the forward edges are distinct edges of \(Q\), also when the cycle has length two.

In the tree of a nonrigid \(t\), property 1 says that no edge is chosen from both ends, so the ray following \(a\) never backtracks. By property 2 its rooted types are eventually periodic, and the free bit is read from the rooted type. \(\square\)

### A.2. Recovering the distance marks

**Distance marks.** For \(j\ge1\) use a palette of \(1+d\sum_{\ell=0}^{j-1}h^\ell\) colors. This exceeds the number of vertices at positive distance at most \(j\) from a vertex. A \(j\)-marking colors the vertices from this palette so that distinct vertices at distance at most \(j\) differ. For this appendix only, let \(V\) consist of the trees of \(\mathcal T\) with a \(j\)-marking for every \(j\), tested on finite balls. The conditions are closed, so \(V\) is compact metrizable and zero-dimensional. The marks distinguish all the vertices of a tree, so rerooting on \(V\) is a forest whose components are copies of the trees. In §6.1 this is the closed invariant part of \(H_i\) on which the shared sequence is zero.

**Lemma A.2 (marking the rigid trees).** There is a Borel map \(\iota:P\to V\) commuting with rerooting such that forgetting the marks of \(\iota(t)\) returns \(t\).

**Proof.** Fix \(j\). Join distinct points of \(P\) within \(j\) rerooting steps. Each component of \(P\) is a copy of its tree, so the degree is less than the palette size. Enumerate the finite binary strings. Give each point the first string that begins its code and begins none of its neighbors’ codes. There are only finitely many neighbors, reached by finitely many words, so this choice exists and is Borel. Each resulting class is independent. Start all points at one palette color. Process the classes in order, recoloring each point of the current class with a color absent from all its neighbors, including those still awaiting their turn. Fix one choice for each set of colors to avoid. The degree bound makes this possible. Each stage is Borel, each point changes color at most once, and the later endpoint of each edge avoids the final color of the earlier one. At each vertex of a tree in \(P\) use the color of its rooted type. Vertices at distance at most \(j\) have distinct rooted types within \(j\) steps of each other, so their colors differ. Doing this for every \(j\) gives \(\iota\). \(\square\)

### A.3. The edge games

**Lemma A.3 (integer edge games).** Fix an integer \(k\ge0\). An edge kind consists of a color and the types at its two ends. Suppose the edges of \(V\) carry Borel loads in \(\{0,\ldots,k\}\). Prescribe an integer lower bound for each allowed star centered on side 0 and an integer upper bound for each allowed star centered on side 1. Suppose that at every vertex of every tree of \(V\) the incident sum of the loads obeys the bound of its star. Then each edge kind \(\kappa\) can be given one value \(\operatorname{val}(\kappa)\in\{0,\ldots,k\}\) such that for every allowed star the sum of the values of its edges obeys the bound of that star.

The bounds depend on the star alone. They do not depend on the free bits or the distance marks. Either side may be named side 0.

**Proof.** Pull the loads back to the trees of \(P\) by \(\iota\). Use the edge kinds themselves as colors, recording the endpoint types in side order. At a vertex the star determines its incident kinds, and forgetting the types on those labels recovers the original colors. Give any kind absent from all allowed stars value zero. It enters no sum. For each remaining kind the extension property gives an allowed star at each end.

*The game for a kind.* Fix such a kind \(\kappa\) with color \(\gamma\). A play builds a tree around a distinguished edge of that kind with endpoints \(x_0\) on side 0 and \(x_1\) on side 1. Removing the edge leaves two halves. Player 0 builds the half of \(x_0\), player 1 the half of \(x_1\). In round \(r=0,1,\ldots\), player 0 and then player 1 chooses allowed stars and free bits for all the vertices at depth \(r\) from the endpoint in that player's half, respecting the data already given. Legal moves always exist by the extension property. Each move is a finite object, and a play determines a tree of \(\mathcal T\) with a distinguished edge.

On a rigid tree the score is the load of the distinguished edge. On a nonrigid tree the score is \(k+1\) if \(a\) at \(x_0\) is \(\gamma\), it is \(-1\) if \(a\) at \(x_1\) is \(\gamma\), and it is 0 otherwise. The two cases are disjoint by property 1. The score is a Borel function of the play. Indeed finite prefixes give the finite rooted ball tests, rigidity is Borel and the two scoring rules are Borel on their respective domains. Encode a move by a natural number specifying a finite table of proposed stars and bits indexed by paths, with a default entry. Replace an incompatible proposal by a fixed legal star at that position, keeping its bit. Each round has only finitely many positions, so every legal move has a code. Reserve codes 0 and 1 for tables giving the indicated bit everywhere. Fix a code for each finite table. Thus every sequence of codes gives a legal play, and decoding a finite prefix needs only that prefix.

*The value.* Use the indicator of the squares, starting at depth 0. This sequence is not eventually periodic, since the gaps between successive ones tend to infinity. Either player can play its bit at every vertex of each depth using the reserved codes. Suppose the tree is nonrigid and \(a\) points across the distinguished edge into that half. From the endpoint the ray following \(a\) never backtracks, so it visits depths \(0,1,2,\ldots\) of the half in order. Its bits contradict Lemma A.1. Thus player 0 can exclude \(-1\) and force a score at least 0. Player 1 can exclude \(k+1\) and force a score at most \(k\).

Let \(\operatorname{val}(\kappa)\) be the largest \(\theta\in\{0,\ldots,k\}\) for which player 0 can force a score at least \(\theta\). Player 1 can force a score at most this value. For value \(k\) this was just proved. Otherwise the payoff set for the next integer is Borel and player 0 cannot win it, so player 1 wins its complement by Borel determinacy [Mar75, p. 371].

![Local games around three edges at a center. Each exterior move sees only the required earlier part of the other branches.](figures/games.png)
*Figure 6. At a side-0 center the three exterior players move second. In their own coordinates they need the central half through depth \(r\), which uses the other exterior halves only through depth \(r-1\). This prevents a circular dependency.*

*One tree for all the games.* Fix an allowed star at a center \(z\) and set its free bit to zero. For each incident edge call the half away from \(z\) exterior. First take arbitrary streams of moves for these exterior halves. Each stream builds its half independently, since the edge kind already specifies the two endpoint types. Attach the halves to the chosen star. The result is a single tree rooted at \(z\).

In the game on any incident edge, supply the half containing \(z\) from this tree. Its round 0 gives the chosen star and bit. For \(r\ge1\), each position at depth \(r\) comes from one of the other exterior halves at depth \(r-1\), determined by the first edge of the path. Encode the resulting table using the fixed codes. All entries are legal, so decoding leaves them unchanged. Thus each game yields exactly the assembled tree when rooted at \(z\), and its central move in round \(r\) depends only on exterior moves in rounds strictly before \(r\).

*Joining the strategies.* In each game let the exterior player use the strategy for its edge value. If \(z\) is on side 0 the exterior players move second. In round \(r\) they need the central moves through round \(r\). If \(z\) is on side 1 they move first and need only the central moves strictly before round \(r\). In both cases all required moves can be read from the earlier exterior rounds. Recursion therefore supplies simultaneous exterior streams following the prescribed strategies.

*The tree is rigid.* Let \(z\) be on side 1. Every score is at least its value and so nonnegative. On a nonrigid tree the edge chosen by \(a\) at \(z\) would score \(-1\) in its own game. Let \(z\) be on side 0. Every score is at most its value and so at most \(k\). On a nonrigid tree the edge chosen by \(a\) at \(z\) would score \(k+1\).

*The bounds.* Let \(t\) be the common rigid tree rooted at \(z\). Since \(\iota\) commutes with rerooting and the load agrees at both ends of each edge, all scores are the corresponding loads at the root of \(\iota(t)\). Its star is the one prescribed. At a center on side 0 each load is at most the value of its kind. The loads obey the lower bound, hence so do the values. At a center on side 1 each load is at least the value of its kind. The loads obey the upper bound, hence so do the values. The same values serve for every allowed star. \(\square\)

## References

**[ADMY08]** Ethan Akin, Randall Dougherty, R. Daniel Mauldin and Andrew Yingst, [*Which Bernoulli measures are good measures?*](https://www.impan.pl/shop/en/publication/transaction/download/product/87525), Colloquium Mathematicum **110** (2008), no. 2. See Theorem 2.3 on p. 249.

**[BCCG24]** Sebastian Brandt, Yi-Jun Chang, Jan Grebík, Christoph Grunau, Václav Rozhoň and Zoltán Vidnyánszky, [*On homomorphism graphs*](https://doi.org/10.1017/fmp.2024.8), Forum of Mathematics, Pi **12** (2024), e10. Numbering as in the [preprint](https://arxiv.org/abs/2111.03683v2).

**[BCW24]** Matt Bowen, Clinton T. Conley and Felix Weilacher, [*Measurable regular subgraphs*](https://arxiv.org/abs/2408.09597), arXiv:2408.09597 (2024).

**[BP26]** Paolo Boldrini and Akshara Prasad, [*Topologically free minimal actions without dynamical comparison*](https://arxiv.org/abs/2607.01896v2), arXiv:2607.01896v2 (2026).

**[Kun24]** Gábor Kun, [*The measurable Hall theorem fails for treeings*](https://arxiv.org/abs/2106.02013v3), arXiv:2106.02013v3 (2024).

**[Mar75]** Donald A. Martin, [*Borel determinacy*](https://doi.org/10.2307/1971035), Annals of Mathematics **102** (1975), 363–371.

**[Mar16]** Andrew S. Marks, [*A determinacy approach to Borel combinatorics*](https://doi.org/10.1090/jams/836), Journal of the American Mathematical Society **29** (2016), 579–600. Numbering as in the [preprint](https://arxiv.org/pdf/1304.3830v2). See also the [author's corrections](https://math.berkeley.edu/~marks/errata/determinacy_errata.html).

**[Mel25]** Julien Melleray, [*Clopen type semigroups of actions on 0-dimensional compact spaces*](https://doi.org/10.4171/GGD/844), Groups, Geometry, and Dynamics **19** (2025), 957–987.

**[MU16]** Andrew Marks and Spencer Unger, [*Baire measurable paradoxical decompositions via matchings*](https://doi.org/10.1016/j.aim.2015.11.034), Advances in Mathematics **289** (2016), 397–410.

**[Nie25]** Piotr Niemiec, [*Automorphism groups of measures on the Cantor space. Part II. Abstract homogeneous measures*](https://arxiv.org/abs/2506.20797), arXiv:2506.20797 (2025).

**[Suz17]** Yuhei Suzuki, [*Minimal ambient nuclear \(C^*\)-algebras*](https://doi.org/10.1016/j.aim.2016.09.002), Advances in Mathematics **304** (2017), 421–433. Numbering as in the [preprint](https://arxiv.org/abs/1510.05592v2).

**[Tor06]** Asger Törnquist, [*Orbit equivalence and actions of \(F_n\)*](https://doi.org/10.2178/jsl/1140641174), Journal of Symbolic Logic **71** (2006), 265–282. Numbering as in the [preprint](https://arxiv.org/abs/0912.1506v2).

**[Weh98]** Friedrich Wehrung, [*Embedding simple commutative monoids into simple refinement monoids*](https://arxiv.org/pdf/math/0503155), Semigroup Forum **56** (1998), 104–129. Numbering as in the author's version.
