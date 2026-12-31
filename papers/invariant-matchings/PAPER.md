The goal is truth, not credit.

# Matching Spectra of Minimal Cantor Forests with an Invariant Probability

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

Which numbers of copies of a regular bipartite Cantor forest admit a matching covering one specified side? We classify the two Borel spectra and the clopen perfect spectrum together when every component is dense and the forest carries an invariant probability. The elementary inclusions, addition and the complement rule suffice. The two Borel spectra have a common greatest common divisor \(q\) dividing the degree \(d\). A finite sequence of levels detects the missing multiples of \(q\). To exclude every nonmultiple we force the load of a prescribed group of edges to be \(k/q\) almost everywhere on a set of positive measure. All allowed Borel counts have witnesses of Baire class one. In our construction every multiple of \(q\) admits a perfect matching with relatively clopen instructions on one common invariant dense conull \(G_\delta\). The construction uses \(d+1\) colors.

## 1. Which counts survive an invariant probability?

Can a four-regular forest admit a Borel matching covering the left side on two copies while **every odd count fails**, even for coverage of just one side? Can two copies fail on the right, and can four copies be necessary for a clopen perfect matching? We ask for all three properties on the same forest, with each component dense and a probability invariant under every edge color.

Here is the complete list of answers for one such example. Zero copies always work.

| Requirement | Successful counts |
|---|---|
| Clopen, either prescribed side or perfect | \(0,4,8,12,\ldots\) |
| Borel, left side | \(0,2,4,6,8,\ldots\) |
| Borel, right side | \(0,4,6,8,10,\ldots\) |
| Borel, perfect | \(0,4,6,8,10,\ldots\) |

The obstruction at two and the obstruction at all odd numbers have different proofs. It will matter that a Borel rule has to work at every point, including those in sets of invariant measure zero.

### 1.1. The graph and the six spectra

A Cantor space is a nonempty compact metrizable space with a base of clopen sets and no isolated points. Let \(G\) be a simple \(d\)-regular bipartite forest on such a space \(V\), with clopen sides \(V_0,V_1\). Throughout \(d\ge3\) and \(h=d-1\). Each edge has one of finitely many colors. The edges of each color form the graph of a homeomorphism between clopen subsets of the two sides. In particular the \(d\) colors at a vertex are distinct. We say \(G\) is **minimal** if every component is dense in \(V\).

Write \(kV_i=V_i\times\{1,\ldots,k\}\). Across an edge \(xy\) allow all \(k^2\) pairs of copies of \(x,y\). A matching covering side \(i\) is an injection from \(kV_i\) into \(kV_{1-i}\) along these edges. A perfect matching is a bijection of this kind. The instruction at a copy is the color and the partner's copy number, or a symbol for unused. We require instructions at both ends to agree. A **clopen** matching has locally constant instructions. A **Borel** matching has Borel instructions. All requirements hold everywhere.

Write \(C_s,B_s\) for the corresponding sets of copy counts on side \(s\), and \(C,B\) for perfect matchings. A probability on clopen sets is finitely additive, nonnegative and has total one. It is invariant if every color preserves it on clopen subsets of its domain. Full support means every nonempty clopen set has positive mass.

An additive submonoid of \(\mathbb N_0\) contains zero and is closed under addition. Write \(hT=\{ht:t\in T\}\).

### 1.2. The classification

**Theorem A (invariant classification).** For minimal forests as in §1.1 with an invariant probability the possible spectra are exactly
\[
 C=C_0=C_1=M,\qquad B_0=T_0,\qquad B_1=T_1,\qquad B=T_0\cap T_1,
\]
where \(M,T_0,T_1\) are additive submonoids of \(\mathbb N_0\) satisfying
\[
 d\in M\subseteq T_0\cap T_1,\qquad
 hT_0\subseteq T_1,\qquad hT_1\subseteq T_0 .
\]
Every such triple is realized with \(d+1\) colors. In this realization all Borel counts, for one side or for both, have instructions of Baire class one.

Here Baire class one means a pointwise limit of continuous maps to the finite discrete instruction set. The approximating maps need not themselves define matchings. With just \(d\) colors any one color would match everyone. Thus the color bound is sharp whenever \(1\notin M\).

**Corollary B.** The same classification holds if minimality is dropped and the invariant probability is required to have full support.

**Corollary C (discarding a null set).** For the forest and probability constructed in Theorem A let \(q=\gcd T_0=\gcd T_1\). On **every** invariant conull Borel subset of \(V\), all three Borel spectra are contained in \(q\mathbb N_0\). There is **one** invariant dense conull \(G_\delta\) on which all three equal \(q\mathbb N_0\). On that set each multiple of \(q\) admits a perfect matching with relatively clopen instructions.

In the opening example \(h=3\). Tripling any positive even number gives an even number at least six. Tripling a member of the right list gives a member of the left list. All multiples of four belong to both. This checks every hypothesis. Here \(q=2\), so two copies suffice for a perfect matching on the common set in Corollary C. The whole space is also invariant and conull, but two copies cannot cover its right side.

In degree three another choice is \(M=3\mathbb N_0\), \(T_0=\mathbb N_0\), \(T_1=\{0,2,3,\ldots\}\). Doubling takes each list into the other. Thus the two Borel sides can differ even when their intersection has finite complement.

### 1.3. Where the infinite omission enters

Paper 3 [OS26, Theorem 1] treats the case without invariant probability. There the one-sided spectra have finite complement. Its full-support construction [OS26, Corollary 9] gives \(B_0=B_1\) and has two disjoint invariant clopen parts. The earlier note [IL26, Theorems A and B] gives the full-support result and the minimal result for cofinite Borel sides. We include the construction needed for the latter, with the finite bound stated so it also applies here.

The special obstruction at \(d\mathbb N_0\) has a measured explanation. On the treeing of [Kun24, Theorem 1.2] every integrable antisymmetric circulation vanishes almost everywhere. Subtracting the average \(k/d\) from a perfect edge load there forces the edge load to equal that average almost everywhere. The project note [Inv26, Theorem 10] transfers that example to a minimal model. We need to permit departures from the average. In degree four we may want to force just the **sum on two edges** to be \(k/2\). Killing every circulation would lose the required example at two.

Sections 2 and 3 separate the arithmetic into two tests. Sections 4–8 construct a forest passing the finite test and realizing the required clopen spectrum. Sections 9–12 impose the divisibility test. The construction there uses Kun's idea of approximating a function on edges by differences of vertex functions [Kun24, Lemma 3.3 and Construction 4.1]. We arrange the approximation on specified arms of stars while retaining the earlier forest on every slice of a product. Section 13 checks the resulting matchings, including their regularity.

**Formal verification.** The accompanying Lean proofs cover Theorem A, both corollaries, the twenty numbered results and the mathematical examples. The proofs here and in Lean use the same arguments. Lean checks formal statements and proofs. It does not read this text.

Kun and Tóth [KT25, Theorems 1.1 and 1.4] prescribe the finite dimension of a space of square-integrable circulations in one construction and obtain exactly the generator perfect matchings among measurable perfect matchings up to null sets in another. Our test asks for one specified linear combination of loads to vanish after centering on a positive measure set. We impose it simultaneously with pointwise Borel tests on null sets and a clopen charge constraint.

## 2. Necessary conditions and a reduction

### 2.1. Loads and unused copies

The **load** \(\ell(e)\) is the number of matched pairs over the edge \(e\). At each source vertex the incident sum is \(k\). At each target it is at most \(k\). Conversely, fix nonnegative integral loads with these sums. Order the edges at a vertex by color, and assign consecutive blocks of copies of lengths equal to the loads in that order, starting at copy 1. Pair equally ranked copies in the two blocks of each edge. At a source all copies are used. At a target the blocks are disjoint. Each instruction uses the loads at the two endpoints, so locally constant or Borel loads give instructions of the same regularity. Conversely the load is read from the finitely many source copies.

Add the two loads edge by edge and form the blocks again to prove addition. Unit loads give \(d\in C\). A cover at \(k\) on side \(s\) gives one at \(hk\) on the other side. Replace \(\ell(e)\) by \(k-\ell(e)\). At the old sources the new sums are \(dk-k=hk\). At the old targets the sums are at least \(hk\). These targets are the new sources. Keep only the first \(hk\) units of load there in color order, counting individual units within each edge. Each edge is trimmed at exactly one end. The receiving sums can only decrease. Apply the block construction again.

Suppose \(f:X\to Y\) and \(g:Y\to X\) are Borel injections along edges, where \(X=kV_0\), \(Y=kV_1\). Their images of Borel sets are Borel, by splitting into the finitely many possible colors and copy moves and using the inverse homeomorphisms. Put
\[
 X_*=\bigcup_{n\ge0}(gf)^n(X\setminus g(Y)).
\]
Then \(X_*=(X\setminus g(Y))\sqcup gf(X_*)\). Since \(g\) is injective, \(X\setminus X_*=g(Y\setminus f(X_*))\). Use \(f\) on \(X_*\) and \(g^{-1}\) elsewhere. The ranges partition \(Y\), so this gives a Borel perfect matching. Restricting any perfect matching to its two directions gives the converse. Hence \(B=B_0\cap B_1\).

### 2.2. What the probability forces

A countable disjoint family of clopens with clopen union has only finitely many nonempty members by compactness. Thus the probability is a premeasure and extends uniquely to the Borel sets. Uniqueness applied on each color domain gives Borel invariance. The support is a nonempty closed union of components since a color takes open neighborhoods to open neighborhoods. Minimality makes it the whole space.

Sum the measures of the domains and ranges of the colors. Each side is counted \(d\) times, so each has mass \(1/2\). For a Borel cover integrate the load over each color domain and its range. Invariance equates the two sums of integrals. The source integral is \(k/2\), so the nonnegative deficit at the targets integrates to zero. Thus the unused target copies have mass zero. A clopen cover leaves a clopen unused set, which must be empty under full support. This proves all necessary conditions, also for Corollary B. Sufficiency there follows from Theorem A.

### 2.3. A common divisor and two finite sets

**Lemma 1.** Under the hypotheses on the three monoids in Theorem A we have
\[
 q=\gcd T_0=\gcd T_1,\qquad q\mid d,\qquad
 E_s=q\mathbb N_0\setminus T_s\ \text{finite}.
\]

**Proof.** Each greatest common divisor divides \(d\), hence is prime to \(h\). Since \(\gcd T_1\) divides every \(ht\) with \(t\in T_0\), it divides \(\gcd T_0\). Reverse the sides to get equality. The residues of a monoid modulo \(d\) form a subgroup, since the inverse of any residue is a nonnegative multiple of it. For either \(T_s\) this subgroup consists of the multiples of \(q\) modulo \(d\), by the integer greatest common divisor identity. Choose a representative in the monoid for every represented residue. Every multiple of \(q\) larger than their sum is obtained from one of them by adding \(d\) repeatedly. This proves finiteness. For generators of any monoid containing \(d\), take in each residue the least positive member if there is one, and \(d\) otherwise. In residue zero this gives \(d\). Every positive member is the sum of its chosen representative and a nonnegative multiple of \(d\). \(\square\)

Choose \(m\ge1\) once and for all so that
\[
 h^{2m}>\max(\{0\}\cup E_0\cup E_1).
\]
Only the missing multiples matter in this choice. The graph below must still exclude arbitrarily large nonmultiples when \(q>1\).

## 3. The two tests on finite lists

Use these positive generator vectors of length \(d\), denoted by \(\mathbf a_0,\mathbf a_1,\mathbf g\) for \(T_0,T_1,M\), respectively. Put
\[
 \mathbf w=(\mathbf a_0,\mathbf a_1,\mathbf g),\qquad
 E=\prod_b\{0,\ldots,w_b\}.
\]
A list of \(d\) vectors is **full** if it sums to \(\mathbf w\). It is **admissible on side \(s\)** if its sum equals \(\mathbf w\) in the blocks \(\mathbf a_s,\mathbf g\) and is at most \(\mathbf w\) in the block \(\mathbf a_{1-s}\). Vector inequalities are coordinatewise.

### 3.1. Reading an integer from a table

**Lemma 2.** Suppose \(f:E\to\mathbb N_0\) sums to \(k\) on every full list and to at least \(k\) on every list admissible on side \(s\). Then \(k\in T_s\). With just the block \(\mathbf g\) and the full-list equalities, \(k\in M\).

**Proof.** For \(u+v\le\mathbf w\) compare the full lists beginning with \(u,v,\mathbf w-u-v\) and \(u+v,0,\mathbf w-u-v\), padding with zeros. This gives \(f(u)+f(v)=f(u+v)+f(0)\). Thus \(f(v)-f(0)\) is additive whenever the sum stays inside the box. Subtract a coordinate unit \(\mathbf e_b\) at a positive entry of \(v\) and induct on the sum of its coordinates. The induction starts at zero and gives integers \(t=f(0)\), \(\pi_b=f(\mathbf e_b)-t\) with
\[
   f(v)=t+\sum_b\pi_bv_b,\qquad k=dt+\sum_b\pi_bw_b .
\]
For a coordinate of \(\mathbf a_{1-s}\), use the source list \(\mathbf w-\mathbf e_b,0,\ldots,0\). Its sum \(k-\pi_b\) is at least \(k\), so \(\pi_b\le0\). The coordinates in \(\mathbf a_s,\mathbf g\) need no sign constraint.

Let \(J=\sum_{\pi_b<0}|\pi_b|w_b\). At the corner equal to \(w_b\) in exactly the negative coordinates, nonnegativity gives \(t\ge J\). Rearrange the sum as
\[
       k=d(t-J)+\sum_{\pi_b>0}\pi_bw_b+
                         h\sum_{\pi_b<0}|\pi_b|w_b .
\]
The first two terms belong to \(T_s\) because \(d\) and all the generators in \(\mathbf a_s,\mathbf g\) belong to it. In the last term use \(hT_{1-s}\subseteq T_s\) for coordinates of \(\mathbf a_{1-s}\). For the others, \(h\) copies of a member of \(T_s\) belong to \(T_s\) by addition. With only \(\mathbf g\) every summand belongs to \(M\) regardless of sign. \(\square\)

### 3.2. Why a finite depth suffices for the small gaps

Use levels \(P_0,A_0,P_1,A_1,\ldots,A_{m-1},P_m\) with the \(A\)'s on side \(s\). At \(P_0\) all \(d\) edges go forward. At each interior level \(h\) go back and one goes forward. At \(P_m\) only \(h\) backward edges remain. Allow all admissible lists with distinct colors from \(1,\ldots,d+1\), in every order. A terminal list is obtained by deleting one entry of a full list.

![The two source levels alternate with three receiving levels.](figures/levels.png)
*Figure 1. The case \(m=2\). The numbers count incidences at the respective ends. A source must send all its copies on these edges even after we add an edge at each terminal.*

Take all the rooted trees with these rules and the auxiliary markings of [OS26, §3.2]. We use the integer edge games theorem [OS26, Lemma A.3], with Borel determinacy as in [Mar75]. Its consequence here is that Borel loads covering the \(A\)-levels with target sums at most \(k\) yield a single integer table on edge kinds. Each kind specifies its interface, color and vector. The table has source sums at least \(k\) and target sums at most \(k\) on **every** allowed star. The degrees lie between \(h\) and \(d\), the data are finite, and each possible entry extends at either end by adding its complement and zeros with fresh colors, deleting a spare slot at a terminal. These are exactly the unmarked spaces used in [OS26, §§4–5]. If four lists are used there, take \(U_i=T_i\). The game reduction itself requires no bound on the omitted counts. We retain just the tests on the initial and source levels and those from full lists at subsequent receiving levels, with one deletion at the terminal.

On \(P_jA_j\) and \(A_jP_{j+1}\) write the table values as \(x_j(e),y_j(e)\) for a colored entry \(e\). Suppose \(k\in E_s\), so \(k<h^{2m}\). Fix any full colored list. Let \(X_j,Y_j\) be the sums of the \(x_j,y_j\) values over this same list. Put \(X_m=0\). The initial level gives \(X_0\le k\). Choose each entry in turn as the forward edge at \(A_j\) and sum the \(d\) inequalities. Every entry occurs \(h\) times backward and once forward. Do the same at \(P_{j+1}\), deleting the chosen entry if this is the terminal. At a terminal each entry survives exactly \(h\) of the \(d\) deletions. This explains the convention \(X_m=0\). The two sums of inequalities give
\[
 hX_j+Y_j\ge dk,\qquad hY_j+X_{j+1}\le dk.
\]
For \(b_j=k-X_j\) this says \(Y_j-k\ge h b_j\) and \(b_{j+1}\ge h(Y_j-k)\ge h^2 b_j\). Since \(b_0\ge0\) and \(b_m=k\), iteration gives
\[
 0\le b_0\le k/h^{2m}<1,\qquad
 0\le Y_0-k\le b_1/h\le k/h^{2m-1}<h .
\]
For the second estimate we used \(b_m\ge h^{2(m-1)}b_1\), with equality if \(m=1\). Integrality gives \(X_0=k\). The second estimate alone still allows a positive surplus \(Y_0-k\).

*Use the individual stars.* At \(A_0\) choose entry \(e\) of the full list as the forward edge. The lower bound gives \(k-x_0(e)+y_0(e)\ge k\). Thus \(y_0(e)-x_0(e)\ge0\) for every entry, since every entry belongs to a full list.

Suppose a list admissible on side \(s\) has \(x_0\)-sum less than \(k\). Making each entry \(e\) the forward edge in turn gives \(y_0(e)-x_0(e)\ge1\) for every entry of this list. Add the entire vector deficit to one entry, keeping its color. The new vector lies in \(E\) because it is \(\mathbf w\) minus the sum of the other vectors. The resulting full list retains \(h\) differences of at least one, and the remaining difference is nonnegative. Thus \(Y_0-k=Y_0-X_0\ge h\), a contradiction. In Figure 1 with \(d=3\), such a surplus of at least two would force \(b_1\ge4\) and \(k=b_2\ge16\).

So \(x_0\) has sum at least \(k\) on every source list. Its sum is at most \(k\) on every target list by the rule at \(P_0\). To compare two colors at a given vector, complete to a full list using the other \(d-1\) colors, one complementary vector and zeros. Subtracting the equalities \(X_0=k\) removes the color. Lemma 2 gives \(k\in T_s\), a contradiction. Consequently **no count in \(E_s\) can cover these sources**.

*The endpoint for this table test.* Fix the depth \(m\) before choosing the lists. At \(k=h^{2m}\) take constant values on each interface,
\[
 x_j=\frac{k-h^{2j}}{d},\qquad y_j=\frac{k+h^{2j+1}}{d}
 \quad(0\le j<m),\qquad x_m=0 .
\]
These are nonnegative integers since \(h\equiv-1\pmod d\). We have \(dx_0=k-1\), \(hx_j+y_j=k\) and \(hy_j+x_{j+1}=k\), including \(hy_{m-1}=k\) at the terminal. Every allowed star passes, whatever its vectors. Yet \(k\) can be a missing count. Take \(M=d\mathbb N_0\) and \(T_0=T_1=M\cup\{k+1,k+2,\ldots\}\). The hypotheses hold, \(q=1\) and \(k\equiv1\pmod d\). Thus the strict bound is sharp for this table test. It gives no lower bound on the depth needed by other constructions.

Let \(K'=\{x_n:n\in\mathbb Z\}\cup\{\infty\}\) be the one-point compactification of the discrete set of the \(x_n\). The **block** \(B_k\) is \(\{x_k,\ldots,x_{k+h}\}\). We will add these marks to the trees in §6. The trees with all marks infinite will retain the test we have just proved.

## 4. A measure and a charge together

In Paper 3 a filling charge makes it possible to choose the maps that join the old forests. Here the maps must also preserve a probability. We need a measure and a charge that can be split simultaneously. A charge here is a finitely additive vector-valued function on clopens. It can have negative values and need not be bounded. Its integral against a locally constant function is the finite sum over the level sets. We use this distinction twice. A charge will detect a clopen rule in §8, while actual probability will detect a Borel rule in §12.

For a first reading, the statements of Lemmas 3–5 give the tools needed for the construction. The key fact about §5 is that two sections can have identical mass and different charge. Section 6 then matches each terminal section to exactly the right amount of mass.

### 4.1. Filling pairs

Let \(\mathcal F\) be the family of ordered \(d\)-tuples of nonnegative integer vectors summing to \(\mathbf g\), and \(\Gamma=\mathbb Q^{\mathcal F}\), with basis vectors \(\mathbf e_\tau\) and all-ones vector \(\mathbf 1\), as in [OS26, §6.3]. Fix a countable subfield \(\mathbb F\) of \(\mathbb R\). Lemma 3 will choose it.

A **pair** on a compact zero-dimensional metrizable space consists of a finitely additive \(\nu\) on its clopen sets with values in \(\mathbb F\), positive on every nonempty clopen set, and a finitely additive \(\mu\) on its clopen sets with values in \(\Gamma\). The pair is **filling** if for every nonempty clopen \(U\), every \(r\in\mathbb F\) with \(0<r<\nu(U)\) and every \(w\in\Gamma\) there is a clopen \(U'\subseteq U\) with \(\nu(U')=r\) and \(\mu(U')=w\). We use three consequences. They replace the three rules of [OS26, Appendix B.1].

1. *Splitting.* A nonempty clopen \(U\) can be split into nonempty clopen cells with any prescribed values \((r_1,w_1),\ldots,(r_n,w_n)\), where \(r_j\in\mathbb F\) is positive and the values sum to \((\nu(U),\mu(U))\). Split the cells off in turn and take the remainder last. In particular every point has clopen neighborhoods of arbitrarily small \(\nu\).
2. *Matching.* Two spaces with filling pairs of equal totals have a homeomorphism carrying one pair to the other. List the clopen sets on each side. These lists are countable by compactness and second countability. Refine a partition of one side by the next clopen, split the paired cells on the other by rule 1, and alternate. Each clopen eventually becomes a union of cells. Nested paired cells determine unique corresponding points by compactness and separation, giving the required homeomorphism.
3. *A point mass.* If \((\nu,\mu)\) is filling, so is \((\nu,\mu-b\,\delta_x)\) for any \(b\in\Gamma\) and any point \(x\). Given \(U\ni x\), \(r\) and \(w\), take a clopen neighborhood \(W\subseteq U\) of \(x\) with \(\nu(W)<\min(r,\nu(U)-r)\). Choose a clopen \(V'\subseteq U\setminus W\) with \(\nu(V')=\nu(U)-r\) and \(\mu(V')=\mu(U)-b-w\). Then \(U\setminus V'\) has the required values.

Finite disjoint unions of filling pairs are filling. In a clopen set meeting several summands, allocate the requested mass to the intersections in proportion to their masses. Give the entire charge to one and zero to the rest. The same proofs apply when the second value lies in any countable additive group. We will use several charges together by taking the product of their groups.

### 4.2. A Cantor space with a minimal homeomorphism

**Lemma 3.** There are a countable subfield \(\mathbb F\subseteq\mathbb R\), a Cantor space \(P\), a minimal homeomorphism \(\Lambda\) of \(P\), a probability \(\nu_P\) on the clopen sets of \(P\) with values in \(\mathbb F\), and charges \(\mu_P,\mu_K\) with values in \(\Gamma\), all three invariant under \(\Lambda\), such that
\[
 \mu_P(P)=0,\qquad \mu_K(P)=-d\,\mathbf 1,
\]
and \((\nu_P,\mu_P)\), \((\nu_P,\mu_K)\) are filling pairs.

**Proof.** Start with a countable family \(1,\alpha_1,\alpha_2,t_{\tau,n}\), \(\tau\in\mathcal F\), \(n\ge1\), linearly independent over \(\mathbb Q\). At each step the previous span is countable. Scale the \(t_{\tau,n}\) by nonzero rationals so that \(0<t_{\tau,n}<1/n\). They and \(1,\alpha_1,\alpha_2\) generate a countable field \(\mathbb F\). Prescribe \(\mathbb Q\)-linear maps \(\pi_1:\mathbb F\to\mathbb Q\) and \(\pi_2,\pi_2':\mathbb F\to\Gamma\) by the following values, extending linearly from the span and then to the entire field.
\[
 \pi_1(1)=1,\quad \pi_1(t_{\tau,n})=0,\quad \pi_2(1)=0,\quad
 \pi_2'(1)=-d\,\mathbf 1,\quad \pi_2(t_{\tau,n})=\pi_2'(t_{\tau,n})=n^2\mathbf e_\tau.
\]
Let \(\mathcal A\) be the Boolean algebra of finite unions of intervals \([a,b)\subseteq[0,1)\) with endpoints in \(\mathbb F\), and \(P_1\) its Stone space, a Cantor space as in [OS26, Appendix B.2]. Put \(P=P_1\times P_1\). A clopen subset of \(P\) is a finite disjoint union of rectangles \(\widehat I\times\widehat J\) with \(I,J\) intervals of \(\mathcal A\). For such a rectangle with side lengths \(|I|,|J|\) put
\[
 \nu_P=|I|\,|J|,\qquad \mu_P=\pi_1(|I|)\,\pi_2(|J|),\qquad \mu_K=\pi_1(|I|)\,\pi_2'(|J|).
\]
Each is a product of two functions of intervals that are additive under subdivision, so each is well defined and finitely additive. The totals are \(1\), \(\pi_2(1)=0\) and \(\pi_2'(1)=-d\mathbf 1\). A nonempty clopen set contains a rectangle of positive area.

Let \(\Lambda\) be induced by the rotations by \(\alpha_1\) and \(\alpha_2\) modulo 1 in the two coordinates. A rotation cuts an interval into at most two intervals of the same total length, with endpoints in \(\mathbb F\). So \(\nu_P,\mu_P,\mu_K\) are invariant. Since \(1,\alpha_1,\alpha_2\) are linearly independent over \(\mathbb Q\), every orbit of the rotation of the torus is dense. So finitely many translates of the interior of a rectangle cover the torus. The same translates of the half-open rectangle cover \([0,1)^2\), and passing to the Stone space every orbit of \(\Lambda\) meets every nonempty clopen set. Thus \(\Lambda\) is minimal.

*Filling.* Let \(\mu\) be either charge. First obtain any required mass \(0<r<\nu_P(U)\) in \(\mathbb F\) inside a clopen \(U\). Decompose \(U\) into disjoint rectangles. Take whole rectangles up to the required mass and, if necessary, cut the next one at a height in \(\mathbb F\). Call the result \(U_1\).

Call \(w\in\Gamma\) obtainable if, in any two nonempty clopens \(R,R'\), one can choose clopens \(V\subseteq R,V'\subseteq R'\) of equal mass with \(\mu(V')-\mu(V)=w\). The obtainable vectors form a subgroup. Empty sets give zero, interchanging the roles gives negatives, and splitting each of \(R,R'\) into two nonempty clopens gives addition by disjoint union.

For \(a\in\mathbb Q\) positive, take \(n\) so large that the following two rectangles fit inside interval rectangles of \(R,R'\), respectively. In \(R\) use width \(t_{\tau,n}\) and height \(a/n^2\). In \(R'\) use width \(a/n^2\) and height \(t_{\tau,n}\). The areas agree. Their charges are zero and \(a\mathbf e_\tau\), since \(\pi_1\) fixes the rationals. Thus the subgroup is all of \(\Gamma\). For prescribed charge \(w\) take \(R=U_1,R'=U\setminus U_1\) and obtain \(w-\mu(U_1)\). Replacing \(V\) by \(V'\) gives the desired clopen set. \(\square\)

Fix these objects and a point \(p_*\in P\) for the rest of the paper. The homeomorphism \(\Lambda\) has no periodic point.

### 4.3. Products

**Lemma 4.** Let \(Y\) be a compact zero-dimensional metrizable space and \(\nu_Y\) a finitely additive function on its clopen sets with rational values, positive on every nonempty clopen set. On \(Y\times P\) let
\[
 \nu=\nu_Y\otimes\nu_P,\qquad \mu=\kappa+a\,(\nu_Y\otimes\mu'),
\]
where \(\mu'\) is \(\mu_P\) or \(\mu_K\), \(a\) is a positive rational number, and \(\kappa\) is a finitely additive function with values in \(\Gamma\). Suppose every nonempty clopen subset of \(Y\times P\) contains a nonempty clopen rectangle \(B\times V\) such that \(\kappa\) vanishes on all clopen subsets of \(B\times V\). Then \((\nu,\mu)\) is a filling pair on every nonempty clopen subset of \(Y\times P\).

**Proof.** Values of \(\nu\) lie in \(\mathbb F\) and are positive on nonempty clopen sets. Let \(U\) be nonempty clopen, \(0<r<\nu(U)\) and \(w\in\Gamma\). Take \(B\times V\subseteq U\) as in the hypothesis. Shrink \(V\) by rule 1 for \(\nu_P\) so that \(\nu(B\times V)<\min(r,\nu(U)-r)\), and put \(r_0=\nu(B\times V)/2\). The set \(U\setminus(B\times V)\) is a finite disjoint union of clopen rectangles \(B_t\times V_t\). Take whole rectangles, and replace one \(V_t\) by a clopen subset of prescribed \(\nu_P\), to get a clopen \(U_1\subseteq U\setminus(B\times V)\) with \(\nu(U_1)=r-r_0\). This is possible because \(\nu_Y(B_t)\) is a positive rational number. On clopen sets \(B\times V'\) with \(V'\subseteq V\) we have \(\nu=\nu_Y(B)\nu_P(V')\) and \(\mu=a\,\nu_Y(B)\mu'(V')\). Since \((\nu_P,\mu')\) is filling, there is \(V'\subseteq V\) with
\[
 \nu_P(V')=\frac{r_0}{\nu_Y(B)},\qquad \mu'(V')=\frac{w-\mu(U_1)}{a\,\nu_Y(B)} .
\]
Take \(U'=U_1\cup(B\times V')\). \(\square\)

### 4.4. Adding a matching

**Lemma 5.** Suppose a forest on a compact zero-dimensional metrizable space is presented by finitely many named clopen matchings. Let \(A,B\) be disjoint nonempty clopen sets carrying filling pairs of equal totals. Then the homeomorphisms \(f:A\to B\) that carry one pair to the other form a nonempty completely metrizable space in the topology of uniform convergence of \(f\) and \(f^{-1}\). Those whose addition as a new matching keeps the graph a forest are dense in it. Parallel edges count as a cycle.

**Proof.** We give the argument of [OS26, Lemma B.1] with the extra mass constraint. The space is nonempty by rule 2 of §4.1. Store a map and its inverse as a single involution interchanging \(A,B\) and fixing their complement. In the uniform metric of continuous self-maps of the compact space, the involution and the prescribed images are closed conditions. This metric controls both directions. The image of a fixed clopen eventually agrees with its image under the limit, by uniform convergence of inverses and separation from the complement. Thus preserving the pair is a closed condition and the space is complete. Name each matching by the involution that exchanges its ends and fixes the remaining points. A walk may use this letter only on the ends of that matching. A reduced walk never immediately retraces an edge. Its word gives a homeomorphism between clopen sets, by finite composition.

*Avoiding a finite list.* Let \(U\subseteq A\) and \(V\subseteq B\) be nonempty clopen sets with the same values of the pair, and let \(g_1,\ldots,g_s\) be homeomorphisms of the whole space. The composites of the involutions above extend all walk maps needed here. We find a homeomorphism \(U\to V\) carrying one pair to the other whose graph is disjoint from the graphs of the \(g_j\). Let \(n=2s+1\). By rule 1 split \(U\) and \(V\) into \(n\) coarse cells each, all of \(\nu\)-value \(\nu(U)/n\). Refine them to fine cells \(u_i\) of \(U\) and \(v_j\) of \(V\) on which each \(g_l\) and each \(g_l^{-1}\) maps each relevant cell into one opposite coarse cell or outside the opposite set. Call a pair \((u_i,v_j)\) permitted if \(u_i\times v_j\) meets no graph. A fine cell is not permitted with fine cells of at most \(s\) coarse cells of the other side. So two fine cells \(u_i,u_{i'}\) have a common permitted partner, every \(v_j\) has one, and the graph \(\mathcal E\) of permitted pairs is connected.

We need positive numbers \(\phi(i,j)\in\mathbb F\) on \(\mathcal E\) with sums \(\nu(u_i)\) and \(\nu(v_j)\). Let \(r,r'\) count the fine cells, \(m_0=\nu(U)/n\) and \(\epsilon\in\mathbb F\) be positive and no larger than \(m_0\) or any fine mass. Reserve \(\delta=\epsilon/(rr'+r+r'+1)\) on every permitted edge. The remaining margins are nonnegative and satisfy Hall's condition. For a nonempty family \(S\) of left cells of mass at most \(s m_0\), the remaining mass of its neighbors is at least \((s+1)m_0-rr'\delta\ge s m_0\). If its mass exceeds \(s m_0\), every right cell is a neighbor and the remaining totals agree.

Here is a proof of the required flow assertion over the field. Write \(a,b\) for the remaining margins and \(N(S)\) for the neighbors of \(S\). Induct on the number of positive margins. If none on the left is positive take zero. Otherwise choose an edge \(ij\) with positive margins, possible by Hall's condition on a singleton. Send the minimum of \(a_i,b_j\) and all slacks \(b(N(S))-a(S)\) for \(i\notin S,\ j\in N(S)\). Subtraction at both ends preserves Hall's condition, since only those slacks can decrease. If an endpoint is exhausted, apply induction. Otherwise some such \(S\) is tight. Solve separately on \(S,N(S)\) and on their complements. The first problem inherits Hall's condition and the second gets it by applying the condition to the union with \(S\) and subtracting equality. The two problems omit the positive margins at \(i\) and at \(j\), respectively. Thus induction applies even if the amount sent was zero. The equal totals ensure every right margin is filled. Add the reserved \(\delta\) to get \(\phi\).

For the charges fix one left vertex \(i_0\). Along an even path from \(i\) to \(i_0\) add alternately \(\mu(u_i)\) and its negative, starting with plus. This contributes the prescribed charge at \(i\) and its negative at \(i_0\), cancelling at interior vertices. Use the empty path for \(i=i_0\). Along an odd path from \(i_0\) to each \(j\) do the same with \(\mu(v_j)\), now contributing that value at both ends. Equality of totals gives the required sum also at \(i_0\). By rule 1 split each fine cell into nonempty clopen pieces with the values \(\phi\) and these charges, one for each permitted partner, and map corresponding pieces by rule 2. Applying this construction within each cell of an arbitrarily fine paired partition gives arbitrary closeness to a prescribed map in both directions.

**Eliminating one length.** For each \(n\ge2\) the condition of having no cycles of length at most \(n\) is open. A failure can be witnessed by a nonempty reduced closed walk of length at most \(n\). There are finitely many word patterns. For a converging sequence of maps, a subsequence of witnessing vertices converges by compactness. Clopen domains and uniform convergence along a fixed word preserve the witness. Any reduced closed walk contains a cycle.

Start with a map for which the graph has no cycles of length less than \(n\). This is automatic for \(n=2\). At any \(x\in A\), no reduced walk of length 1 through \(n-2\) has both ends in \(\{x,f(x)\}\), except for the single new edge in either direction. Indeed a repeat would give a shorter cycle. A simple path different from the new edge would close with that edge to give a cycle of length at most \(n-1\).

By the finitely many clopen domain and continuity tests, there is a clopen neighborhood \(U\) of \(x\) for which the same forbidden words cannot have both ends in \(U\cup f(U)\). Shrink and partition to get finitely many such cells covering \(A\). Keep all their images fixed as sets. The finitely many separation conditions persist in a neighborhood of the current map, by the same compactness argument as for cycles. Work inside that neighborhood.

Reconnect the cells in order, counting only edges on the already processed cells as added. For the next \(U\) there is no nonempty reduced path of length at most \(n-2\) in this graph joining two points of \(U\cup f(U)\). The single-edge exceptions are absent. Choose the new map on this cell by avoiding the finitely many composites for paths of length at most \(n-1\). This can be done arbitrarily close to the current map while retaining the prescribed cell images.

A cycle of length at most \(n\) using exactly one reconnected edge is excluded by avoidance. If it uses two or more, between consecutive reconnected edges lies a nonempty path of length at most \(n-2\) with both endpoints in the union. It is nonempty because the new edges form a matching. This contradicts separation. By induction on the processed cells the graph has no short cycle, starting with the original forest. The final step includes the entire new matching.

Induction makes the open condition for each \(n\) dense. The Baire category theorem gives a dense set of maps meeting every condition. \(\square\)

By rule 3 of §4.1, Lemma 5 applies when the charge on \(A\) has been changed by a multiple of a point mass. In a finite product of spaces of maps as in Lemma 5, choices giving a forest are a dense countable intersection of open sets. Density follows by choosing the maps successively in any prescribed open box. For a fixed length, the existence of a cycle is closed by compactness, passing to a subsequence with a fixed sequence of named edges and no immediate reversal. A nonbacktracking closed walk contains a cycle. The maps and their inverses converge uniformly, and all domains are fixed clopens.

## 5. Two sections of equal mass and different charge

We will need two clopen sets with equal mass whose charge values differ. An invariant charge would forbid this if the sets corresponded under one fixed iterate. Instead, on a cycle of length \(2n\) their connecting time will be \(n\). In the limit the two marked positions lie on separate infinite lines.

Let \(D\) consist of the points \((C_n,j)\) for \(n\ge2\) and \(j\in\mathbb Z/2n\), the points \((\gamma_0,k)\) and \((\gamma_1,k)\) for \(k\in\mathbb Z\), and a point \(\infty\). The points \((C_n,j)\) are isolated. Define the following tails for every \(N\ge2\), using the stricter bound shown when choosing basic neighborhoods. A neighborhood base of \((\gamma_0,k)\) consists of the sets
\[
 U_N(\gamma_0,k)=\{(\gamma_0,k)\}\cup\{(C_n,k\bmod 2n):n\ge N\},\qquad N>2|k|+2,
\]
and one of \((\gamma_1,k)\) of the sets \(U_N(\gamma_1,k)=\{(\gamma_1,k)\}\cup\{(C_n,(n+k)\bmod 2n):n\ge N\}\). A base at \(\infty\) consists of the sets \(U_m(\infty)\), \(m\ge2\), the complement of the cycles \(C_n\) with \(n<3m\) and of the sets \(U_{3m}(\gamma_e,k)\) with \(|k|\le m\). So the cycle \(C_n\) of length \(2n\) approaches the line \(\gamma_0\) near its position 0 and the line \(\gamma_1\) near the opposite position \(n\). Let \(T\) advance the position by one on each cycle and on each line, and fix \(\infty\). Let
\[
 A_0=\{(\gamma_0,0)\}\cup\{(C_n,0):n\ge2\},\qquad A_1=\{(\gamma_1,0)\}\cup\{(C_n,n):n\ge2\},
\]
and \(A_2\) the rest of \(D\).

**Lemma 6.** The following facts hold.

1. \(D\) is compact, metrizable and zero-dimensional, \(T\) is a homeomorphism, and \(A_0,A_1,A_2\) are clopen. The sets \(T(A_0)\) and \(T(A_1)\) lie in \(A_2\).
2. Let \(m_n\), \(n\ge2\), be positive rational numbers such that \(\sum m_n\) and \(\sum n m_n\) are rational. Let \(\nu_D\) give each point of \(C_n\) the mass \(m_n\) and the other points mass zero. Then \(\nu_D\) is invariant under \(T\), rational on clopen sets and positive on nonempty ones, and
\[
 \nu_D(A_0)=\nu_D(A_1)=\sum_n m_n,\qquad \nu_D(A_2)=\sum_n(2n-2)m_n .
\]
3. Let \(Q\) be a compact zero-dimensional metrizable space with a rational probability \(\nu_Q\) on its clopen sets, positive on the nonempty ones, and a finitely additive \(\lambda_Q\) with values in \(\Gamma\). On \(S=D\times P\times Q\) let \(T_2=T\times\Lambda\times\mathrm{id}\), \(\nu_S=\nu_D\otimes\nu_P\otimes\nu_Q\) and
\[
 \mu_S=\nu_D\otimes\mu_P\otimes\nu_Q+\mu_{\rm as}.
\]
For \(u\in D\) write \(U_{u,k}=\{y\in Q:(u,\Lambda^kp_*,y)\in U\}\). Define
\[
 \mu_{\rm as}(U)=\sum_{k\in\mathbb Z}
    \bigl(\lambda_Q(U_{(\gamma_0,k),k})-\lambda_Q(U_{\infty,k})\bigr).
\]
The sum is finite for every clopen \(U\). Both \(\nu_S\) and \(\mu_S\) are invariant under \(T_2\), which has no periodic point. The values of \(\mu_S\) on \(A_0\times P\times Q\), \(A_1\times P\times Q\), \(A_2\times P\times Q\) are \(\lambda_Q(Q)\), \(0\), \(-\lambda_Q(Q)\). The pair \((\nu_S,\mu_S)\) is filling on every nonempty clopen subset of \(S\).

**Proof.** *Part 1.* Code a point \(u\) by the sequence in \(\{0,1,2\}^{\mathbb Z}\) recording which \(A_e\) contains \(T^k u\) at each time \(k\). The code distinguishes points. On a cycle the gaps between successive visits to \(A_0\) determine \(2n\), and the visit times determine the position. On a line there is just one visit to \(A_0\) or \(A_1\). At infinity every entry is 2. In the induced topology the shift is a homeomorphism and the three sets are clopen. Every cycle point is isolated by the times of two consecutive visits and the intervening word. After a visit to \(A_0\) or \(A_1\) the next symbol is 2 since \(n\ge2\).

Each \(A_e\), \(e=0,1\), is a convergent sequence with its limit. In every fixed window about its marked position a sufficiently long cycle has just that one mark. Thus these sets and their translates are compact. Any ultrafilter containing one of these translates converges. Otherwise it contains the complement of every such translate, hence converges to \(\infty\) coordinate by coordinate. This proves compactness. Metrizability and zero-dimensionality follow from the code space.

The tails \(U_N(\gamma_e,k)\) are translates of the marked sections with finitely many isolated points removed, and shrink to the indicated point. The sets \(U_m(\infty)\) are clopen by their definition, using translates again. They exclude all visits to the two marked sections at times of absolute value at most \(m\), hence form a base at infinity. This identifies the given topology.

*Part 2.* Invariance is clear. A clopen set is a finite Boolean combination of basic sets, and a nonempty one contains an isolated point. For any fixed finite Boolean combination, on every sufficiently large cycle the tests distinguish just a fixed finite list of positions near the two marked points and the complement of this list. Those positions are eventually distinct after repetitions are removed. Thus the number selected is eventually a constant or \(2n\) minus a constant. The two given rational sums suffice. The three masses are counts of positions.

*Part 3.* Let \(U\subseteq S\) be clopen. It is a finite union of clopen rectangles. For large \(m\) the set \(U_m(\infty)\) lies inside or outside each of their first sides. Then for \(|k|>m\) the points \((\gamma_0,k)\) and \(\infty\) lie in the same ones, and the \(k\)-th term of the sum vanishes. So \(\mu_{\rm as}\) is well defined and finitely additive. Applying \(T_2\) to \(U\) replaces \(k\) by \(k-1\) in both terms, so \(\mu_{\rm as}\) is invariant. The product terms are invariant because \(\nu_D\), \(\nu_P\), \(\mu_P\) are. A periodic point of \(T_2\) would give one of \(\Lambda\). On \(A_e\times P\times Q\) the product term is \(\nu_D(A_e)\mu_P(P)=0\). The set \(A_0\) contains \((\gamma_0,k)\) only for \(k=0\) and does not contain \(\infty\). The set \(A_1\) contains neither. The set \(A_2\) contains \(\infty\) and \((\gamma_0,k)\) for \(k\ne0\). This gives the three values.

For the last assertion apply Lemma 4 with \(Y=D\times Q\), \(\nu_Y=\nu_D\otimes\nu_Q\) and \(\kappa=\mu_{\rm as}\). A nonempty clopen subset of \(S\) contains a clopen rectangle whose first side is one isolated point of \(D\). On its clopen subsets \(\mu_{\rm as}\) vanishes. \(\square\)

## 6. The two leveled forests and their probability

We write \(\xi\) for a point of \(Q\) and reserve \(q\) for the common divisor. The old forests have levels as in [OS26, §4.2] and carry marks. They exchange the roles of the two sides. This section constructs finite invariant measures. Under their normalized laws, conditional on a terminal root, its missing mark is independent of the unmarked tree. As a result the terminals lacking a given mark have the same mass in both forests, and the trees seen from them are distributed as in the forest without marks.

### 6.1. The forests

Use the vectors and the box of §3. All probability calculations below work for every \(m\ge1\).

**Levels.** Number the levels \(0,\ldots,2m\). Level \(j\) is on side \(\sigma(j)\), equal to \(i\) for even \(j\) and \(1-i\) for odd \(j\). A vertex at level 0 has \(d\) edges to level 1. A vertex at level \(1\le j<2m\) has \(h\) edges to level \(j-1\) and one to level \(j+1\). A vertex at level \(2m\) is a **terminal** and has \(h\) edges to level \(2m-1\). These are the levels \(P_0,A_0,\ldots,P_m\) of [OS26, §4.2].

**The space.** \(H'_i\) consists of all rooted trees with these levels in which every edge has a color from \(1,\ldots,d+1\), a visible vector in \(E\) and a mark in \(K'\), subject to three rules. Colors at a vertex are distinct. At a nonterminal vertex of level \(j\) the vectors form a list admissible on side \(\sigma(j)\), and the \(d\) marks are either the members of one block, each once, or all \(\infty\). At a terminal the vectors sum to at most \(\mathbf w\), and one further mark is recorded at the vertex, its **missing mark**. The \(h\) marks on its edges and the missing mark are the members of one block, each once, or all \(\infty\). The vertices of the space are rooted isomorphism classes. A basic observation specifies a finite ball, clopen conditions on its marks and finite prefixes of its extra vertex labels. Rerooting moves the distinguished point along the named edge. Add free bits and distance markings at the vertices, and use the topology and the rerooting maps of [OS26, §3.2]. We call the rerooting maps old edges. The block rule is closed as in [OS26, §4.2], and every allowed star extends by completing a prescribed incidence with its complementary vector and zeros. A prescribed finite mark can be put in a block at any slot. An infinite mark requires all further marks to be infinite. The distance markings distinguish vertices at every bounded distance, so distinct rerootings cannot identify two points in a tree.

The rule for blocks containing \(x_0\) is the same as for all other finite blocks.

**The part with all marks infinite.** If one mark of a tree is \(\infty\), all are, since a block containing \(\infty\) consists of \(\infty\) alone. Let \(Z_i\) be the set of these trees. It is closed and invariant under old edges. Let \(\bar H_i\) be the space defined in the same way without marks. It is the \(T\) space of [OS26, §4.2] with the \(P\)-levels on side \(i\). Forgetting the marks is a continuous map \(\varphi:H'_i\to\bar H_i\) that commutes with old edges. It restricts to a homeomorphism from \(Z_i\) onto \(\bar H_i\). Write \(\iota\) for the inverse of that restriction.

**Cells and slices.** At a terminal choose color \(c=d+1\) if it is absent, and otherwise the least absent color different from 3 and read the last block \(z\) of the deficit, meaning \(\mathbf w\) minus the sum of the retained vectors, as in [OS26, §§6.3, 7.1]. To realize any \(c\ne3\) and \(0\le z\le\mathbf g\), omit colors \(c,3\) and place the required retained sum on one edge, padding with zeros. This gives clopen cells \(\Theta_i(c,z)\subseteq H'_i\) and \(\bar\Theta_i(c,z)\subseteq\bar H_i\). For \(r\in\mathbb Z\) the **slice** \(\Theta_i(c,z;r)\) consists of the terminals of the cell with missing mark \(x_r\). It is clopen. Put \(Q_i(c,z)=\Theta_i(c,z)\cap Z_i\). For a Borel set \(\bar V\subseteq\bar\Theta_i(c,z)\) its **lift** to the slice is
\[
 \bar V^{(r)}=\Theta_i(c,z;r)\cap\varphi^{-1}(\bar V).
\]

### 6.2. The result

Give \(B_k\) the weight
\[
 \beta_k=\frac{3^{-|2k+h|}}{S_d},\qquad S_d=\tfrac54\ (d\text{ odd}),\quad S_d=\tfrac34\ (d\text{ even}),
\]
and let \(\chi(r)=\beta_{r-h}+\cdots+\beta_r\) be the total weight of the blocks containing \(x_r\). Lemma 10 shows \(\sum_k\beta_k=1\) and \(\sum_r\chi(r)=d\).

Put \(N_0=h^{2m}\), \(N_j=dh^{2m-j}\) for \(1\le j\le2m\), and \(N=\sum_jN_j\). Among the ordered full lists of §6.3, let \(\pi(c,z)\) be the proportion whose first \(h\) entries form a terminal star in the cell \((c,z)\). It does not depend on \(i\).

**Proposition 7.** For \(i=0,1\) there is a Borel measure \(\nu_i\) on \(H'_i\), of total mass \(N\), with the following properties.

1. It is invariant under old edges. Level \(j\) has mass \(N_j\), and \(\nu_i(Z_i)=0\). Every clopen set has rational mass and every nonempty clopen set has positive mass.
2. Its image under \(\varphi\) is the measure \(\bar\nu_i\) constructed on the \(T\) space \(\bar H_i\) in §6.3 by the method of [OS26, §§6.1–6.2]. That measure is invariant, rational on clopen sets and positive on nonempty ones.
3. For every cell, every Borel \(\bar V\subseteq\bar\Theta_i(c,z)\) and every \(r\in\mathbb Z\),
\[
 \nu_i\bigl(\bar V^{(r)}\bigr)=\frac{\chi(r)}d\,\bar\nu_i(\bar V).
\]
4. \(\nu_i(\Theta_i(c,z;r))=\pi(c,z)\,\chi(r)\). In particular the two forests give every slice the same mass.
5. For every clopen \(U\subseteq\Theta_i(c,z)\) there is \(b\) such that \(U\cap\Theta_i(c,z;r)\) is the lift of \(\iota^{-1}(U)=\varphi(U\cap Z_i)\) for all \(|r|>b\).

Number the marks as \(r(2)=0\), \(r(2t+1)=t\), \(r(2t+2)=-t\) for \(t\ge1\), and write \(\Theta_i(c,z,n)\) for the slice at \(r(n)\).

**Corollary 8.** Put \(m_n(c,z)=\pi(c,z)\chi(r(n))\). This is the mass of \(\Theta_i(c,z,n)\) for both \(i\). It is a positive rational number, and
\[
 \sum_{n\ge2}m_n(c,z)=d\,\pi(c,z),\qquad
 \sum_{n\ge2}(2n-2)\,m_n(c,z)=\pi(c,z)\Bigl(2\chi(0)+\sum_{t\ge1}(8t+2)\chi(t)\Bigr)
\]
are rational. Transport \(\bar\nu_i/(d\,\pi(c,z))\) from \(\bar\Theta_i(c,z)\) to \(Q_i(c,z)\) by \(\iota\) and call the result \(\bar\nu^{(i)}_\infty\). It is a rational probability on the clopen sets of \(Q_i(c,z)\), positive on the nonempty ones. For every clopen \(V\subseteq Q_i(c,z)\) and **every** \(n\ge2\) the lift of \(V\) to the slice \(n\) has mass \(m_n(c,z)\,\bar\nu^{(i)}_\infty(V)\). For every clopen \(U\subseteq\Theta_i(c,z)\) we have \(\nu_i(U)=\sum_n\nu_i(U\cap\Theta_i(c,z,n))\), and for all large \(n\) the set \(U\cap\Theta_i(c,z,n)\) is the lift of \(U\cap Q_i(c,z)\).

For \(d=3,4,5,6\) the bracket in the second sum is \(\tfrac{1177}{90}\), \(\tfrac{1790}{81}\), \(\tfrac{25207}{810}\), \(\tfrac{32165}{729}\). The proofs of Proposition 7 and Corollary 8 follow the four auxiliary lemmas below.

### 6.3. The unmarked weights

An **ordered list** \(F\) consists of \(((c_1,v_1),\ldots,(c_d,v_d))\) with distinct colors from \(1,\ldots,d+1\) and vectors in \(E\), together with a permutation of \(1,\ldots,d\). In [OS26, §6.1] such a permutation orders the extra marks of a block. There are no extra marks here, so it only labels \(d!\) copies of each list. It is invisible on the tree, but we count all copies in both \(J\) and \(n_{\mathcal D}\) below. It is separate from the random marking of §6.5. We use the slots as in [OS26, §6.1]. At level 0 all \(d\) slots are forward. At a level \(1\le j<2m\) the first \(h\) slots are backward and slot \(d\) is forward. At level \(2m\) the first \(h\) slots are backward and slot \(d\) is discarded. The terminal star consists of the first \(h\) entries. Every terminal star arises from an ordered full list, by adding an unused color that carries the deficit.

Let \(J\) be the number of ordered full lists. Let \(\mathcal D\) be the set of pairs \((j,L)\) with \(0\le j<2m\) and \(L\) an ordered list that is admissible on side \(\sigma(j)\) and falls short of \(\mathbf w\). Let \(n_{\mathcal D}=|\mathcal D|\) and \(\varepsilon=1/((n_{\mathcal D}+1)J)\).

For a list \(L\), a step \(a\ge1\) and \(v\in E\), form a full list \(G_a(L,v)\). At odd steps interchange slots 1 and \(d\) in both the color list and the permutation label of \(L\), and at even steps use their original order. Put \(v\) in slot 1, zero vectors in slots 2 to \(h\) and \(\mathbf w-v\) in slot \(d\).

**Stage 1.** Put \(\omega_j(F)=N_j/J\) for every ordered full list \(F\) and every level \(j\), and \(\omega_j(F)=0\) otherwise.

**Stage 2.** For each \((j,L)\in\mathcal D\) do the following. Let \((c,u)\) be the entry of \(L\) in slot \(d\), let \(\Delta\) be \(\mathbf w\) minus the sum of \(L\), and put \(u^+=u+\Delta\). Then \(u^+\) is \(\mathbf w\) minus the sum of the first \(h\) vectors, so it lies in \(E\).

* At level \(j\) move \(\varepsilon\) from the list \(L^+\), obtained from \(L\) by putting \((c,u^+)\) in slot \(d\), to \(L\).
* For \(a=1,\ldots,2m-j\) in turn, move \(\varepsilon\) at level \(j+a\) from \(G_a(L,u^+)\) to \(G_a(L,u)\). Then replace \(u^+,u\) by \(\mathbf w-u^+,\mathbf w-u\).

At each step the color in slot 1 is the color just used in slot \(d\) at the preceding step. Complementing twice restores the original vector.

For an entry \((c,v)\) and \(0\le j<2m\) let \(f_j(c,v)\) be the total \(\omega_j\)-weight of forward slots at level \(j\) holding \((c,v)\). A list is counted once for each such slot. Let \(b_{j+1}(c,v)\) be the same for backward slots at level \(j+1\). For an ordered list \(F\) let \(\psi(F)\) record the colors and the last blocks of the vectors in its first \(h\) entries.

**Lemma 9.** The weights have four properties.

1. Every \(\omega_j(F)\) is rational. At a level \(j<2m\) it is positive exactly when \(F\) is admissible on side \(\sigma(j)\). At level \(2m\) it is positive exactly when \(F\) is full.
2. \(\sum_F\omega_j(F)=N_j\) for every \(j\).
3. \(f_j(c,v)=b_{j+1}(c,v)\) for every entry and every \(0\le j<2m\).
4. For every value \(s\) of \(\psi\), the total \(\omega_{2m}\)-weight of the lists with \(\psi(F)=s\) is \(d/J\) times the number of ordered full lists with \(\psi(F)=s\).

**Proof.** Each pair moves \(\varepsilon\) once at each level from \(j\) to \(2m\), every time out of a full list and into a full list or into \(L\). Hence a list loses at most \(n_{\mathcal D}\varepsilon<1/J\), while its weight after stage 1 was at least \(d/J\) if it is full. A deficient admissible list at level \(j\) receives \(\varepsilon\) from its own pair and loses nothing. No other list receives anything. This proves part 1, and part 2 holds because the moves stay within a level.

For part 3 start with stage 1. The number \(\kappa\) of ordered full lists with a given entry in a given slot does not depend on the slot. So \(f_0=dN_0\kappa/J\) and \(b_1=hN_1\kappa/J\), and for \(1\le j<2m\) we have \(f_j=N_j\kappa/J\) and \(b_{j+1}=hN_{j+1}\kappa/J\). These agree since \(dN_0=hN_1\) and \(N_j=hN_{j+1}\). Now take one pair. The move at level \(j\) changes only slot \(d\), which is forward. It lowers \(f_j(c,u^+)\) and raises \(f_j(c,u)\) by \(\varepsilon\). The move at level \(j+1\) lowers \(b_{j+1}(c,u^+)\) and raises \(b_{j+1}(c,u)\) by \(\varepsilon\). This restores the balance at that interface. Slots 2 to \(h\) are the same in the two lists at each subsequent step. Slot \(d\) differs, and that difference is exactly the one passed to the next level. At level \(2m\) slot \(d\) is discarded and nothing is passed on.

For part 4 the moves at level \(2m\) are between the two lists \(G_a(L,u^+)\) and \(G_a(L,u)\) of the last step. These have the same colors. Their vectors differ only in slots 1 and \(d\), by \(\pm\Delta\) for the deficit \(\Delta\) of the pair. The deficit of an admissible list vanishes outside one of the blocks \(\mathbf a_0,\mathbf a_1\). So \(\psi\) takes the same value on both lists, and the totals of part 4 are those of stage 1. \(\square\)

**The unmarked measure.** Let \(\bar\nu_i\) be \(N\) times the law of the following random tree in \(\bar H_i\), as in [OS26, §6.2]. The root has level \(j\) and ordered list \(F\) with probability \(\omega_j(F)/N\). To cross an edge with entry \((c,v)\) to the adjacent level \(\ell\), choose an ordered list \(F'\) and a slot of it of the reciprocal kind holding \((c,v)\), with probability \(\omega_\ell(F')\) divided by the common slot mass of part 3. Different branches are independent. The bits are fair and independent, and the distance markings are uniform. By part 3 and [OS26, §6.2] this is a rational charge on clopen sets, invariant under old edges. By part 1 every allowed star and every incidence has positive probability, so every nonempty clopen set has positive mass. Level \(j\) has mass \(N_j\) by part 2. A terminal star is the first \(h\) entries of the root list, so the cell of a terminal root is a function of \(\psi\), and part 4 gives
\[
 \bar\nu_i(\bar\Theta_i(c,z))=d\,\pi(c,z).\tag{1}
\]

### 6.4. The block weights

**Lemma 10.** We have \(\sum_k\beta_k=1\) and \(\beta_k=\beta_{-k-h}\). Hence \(\chi(-r)=\chi(r)\) and \(\sum_r\chi(r)=d\). For \(r\ge h\) we have \(\chi(r+1)=\chi(r)/9\). All these numbers are rational.

**Proof.** As \(k\) runs over \(\mathbb Z\), the integer \(2k+h\) runs over the even integers if \(d\) is odd and over the odd integers if \(d\) is even. The sums of \(3^{-|n|}\) over these are \(1+2/8=5/4\) and \(2\cdot\tfrac13\cdot\tfrac98=3/4\). The symmetry holds because \(2(-k-h)+h=-(2k+h)\). It maps the blocks containing \(x_r\) onto those containing \(x_{-r}\). Each block contains \(d\) marks, so \(\sum_r\chi(r)=d\sum_k\beta_k\). If \(r\ge h\), the blocks containing \(x_r\) have \(k\ge0\), where \(\beta_{k+1}=\beta_k/9\). \(\square\)

### 6.5. Adding the marks

**The random marked tree.** First draw the unmarked tree of §6.3 and forget all auxiliary lists. At each vertex number the slots using its incident colors, with one additional slot for the missing mark at a terminal. Use a fixed local numbering that does not depend on the root. A row is a block index and a bijection of these slots with \(\{0,\ldots,h\}\). Choose rows as follows.

* At the root choose \(k\in\mathbb Z\) with probability \(\beta_k\) and a bijection \(p\) from the slots onto \(\{0,\ldots,h\}\) uniformly. Slot \(t\) receives the mark \(x_{k+p(t)}\).
* At a vertex entered through its slot \(t'\) along an edge with mark \(x_r\), choose \(k'\in\{r-h,\ldots,r\}\) with probability \(\beta_{k'}/\chi(r)\), and a bijection \(p'\) uniformly among the \((d-1)!\) with \(p'(t')=r-k'\). Its other slots receive the marks \(x_{k'+p'(t)}\).
* At a terminal the mark of the extra slot is the missing mark.

These choices can all be drawn independently in advance, one for the root and one for each possible vertex, entering slot and entering mark. The vertex can be addressed by the reduced word of colors leading to it. Use only the choices called for, reading from the root outwards. Each entry of the marked tree is measurable by this finite recursion. Let \(\nu_i\) be \(N\) times its law. All marks are finite, so \(\nu_i(Z_i)=0\). Forgetting them recovers \(\bar\nu_i\).

**Lemma 11 (invariance).** \(\nu_i\) is invariant under old edges.

**Proof.** Fix the unmarked tree. Write \(w(k,p)=\beta_k/d!\). Under this row law the mass of rows with a specified mark \(x_r\) at a given slot is \(\chi(r)/d\), since for each \(k=r-h,\ldots,r\) exactly \((d-1)!\) bijections qualify. The entering rule assigns a compatible row its weight divided by \(\chi(r)/d\). Thus for prescribed rows \(\rho_v\) on a finite connected set \(C\) containing the root, the probability is zero if marks disagree along an edge and otherwise equals
\[
 \frac{\prod_{v\in C} w(\rho_v)}
      {\prod_{e\ {\rm inside}\ C}(\chi(r_e)/d)},
\]
where \(x_{r_e}\) is the common mark on edge \(e\). Indeed each vertex other than the root contributes exactly one entering factor, and the choices are independent.

If \(C\) contains both ends of the edge across which we reroot, this expression is unchanged. Such finite prescriptions determine the row law. Any finite observation can be enlarged to include both ends and the paths between the observed vertices, then summed over the countably many completions. Thus marking before or after rerooting gives the same conditional law. Integrate over the invariant unmarked measure to obtain invariance of \(\nu_i\). \(\square\)

**Lemma 12 (the missing mark).** Condition the random marked tree on its root being a terminal. Then the missing mark of the root is independent of the unmarked tree, and it equals \(x_r\) with probability \(\chi(r)/d\).

**Proof.** Given any unmarked tree with a terminal root, the extra slot is fixed. Its mark has the slot law computed in Lemma 11. This is the same for every such tree. \(\square\)

### 6.6. Proof of Proposition 7 and Corollary 8

**Parts 2 and 3.** Part 2 was noted in §6.5 and §6.3. For part 3, the set \(\bar V^{(r)}\) is the event that the root is a terminal, its unmarked tree lies in \(\bar V\) and its missing mark is \(x_r\). By Lemma 12 its mass is \(\bar\nu_i(\bar V)\,\chi(r)/d\).

**Part 4.** Take \(\bar V=\bar\Theta_i(c,z)\) in part 3 and use (1).

**Part 1.** Invariance is Lemma 11. The level masses follow from part 2.

*Two finite decisions.* Let \(U\) be clopen in the marked space. The set where membership in \(U\) changes upon replacing all marks by \(\infty\) is compact and disjoint from \(Z_i\). On this set each active root slot takes only finitely many values, by compactness on its clopen domain. Hence there is a bound \(b\ge0\) such that if all finite root indices have absolute value greater than \(b\), the answer agrees with that at infinity.

Near any given unmarked tree a finite ball of marks decides membership once the unmarked data are restricted to a sufficiently small neighborhood. Otherwise pairs over trees tending to that tree, with equal marks on growing balls and opposite answers, have a convergent subsequence with identical limits, impossible for a clopen test. Shrink the neighborhood to fix the slot positions and incidences on this ball. For fixed random choices, the resulting rows on the ball then agree throughout the neighborhood.

*Rational masses.* Fix the unmarked tree. If the all-infinite marking is outside \(U\), membership requires a root index of absolute value at most \(b\), so the root block index has absolute value at most \(b+d\). Each step changes the block index by at most \(d\). Thus there are only finitely many possible rows in the deciding ball for this event. Each compatible prescription has rational probability by Lemma 11. If the all-infinite marking belongs to \(U\), use the complement and subtract from one. The conditional probability is locally constant by the second decision above. Integrating on its finite clopen partition against \(\bar\nu_i\) gives a rational mass.

*Positive masses.* Take a tree in nonempty \(U\). If its marks are finite, its rows in a deciding ball have positive conditional probability by Lemma 11. If its marks are infinite, start the root block at \(b+1\) and extend compatibly. This gives a finite marking in \(U\) by the first decision. In either case the conditional probability is positive on a neighborhood of the unmarked tree, which has positive mass.

**Part 5.** Use the first decision for the given clopen \(U\). If the missing mark satisfies \(|r|>b+d\), all root indices have absolute value greater than \(b\), because they lie in one block. Hence membership agrees with membership of \(\iota(\varphi(\theta))\) in \(U\), exactly the required lift. \(\square\)

**Proof of Corollary 8.** The mass of the slice is part 4, and \(\chi\) is positive and rational. The first sum is \(\pi(c,z)\sum_r\chi(r)\). In the second, \(n=2\) contributes \(2\chi(0)\), and \(n=2t+1\) and \(n=2t+2\) contribute \(4t\,\chi(t)\) and \((4t+2)\,\chi(-t)\). Use \(\chi(-t)=\chi(t)\). The series is rational because \(\chi(t+1)=\chi(t)/9\) for \(t\ge h\). The measure \(\bar\nu^{(i)}_\infty\) is a probability by (1), and it is rational and positive on nonempty clopen sets by part 2. For a clopen \(V\subseteq Q_i(c,z)\) put \(\bar V=\iota^{-1}(V)\). Its lift has mass \(\chi(r)\bar\nu_i(\bar V)/d=\pi(c,z)\chi(r)\cdot\bar\nu^{(i)}_\infty(V)\) by part 3. The decomposition of \(\nu_i(U)\) holds because \(\nu_i\) is a measure, the slices and \(Q_i(c,z)\) partition the cell, and \(Q_i(c,z)\subseteq Z_i\) is null. The last assertion is part 5. \(\square\)

## 7. Joining the two forests

Keep the parameters of §§2–3. Take the forests \(H'_0,H'_1\) of §6.1 with their measures \(\nu_0,\nu_1\), the numbers \(\pi(c,z)\), \(m_n(c,z)\) and the probabilities \(\bar\nu^{(i)}_\infty\) on \(Q_i(c,z)\) of Corollary 8. Write \(\Sigma_d\) for the bracket in Corollary 8, so that \(\sum_n(2n-2)m_n(c,z)=\pi(c,z)\Sigma_d\). Recall \(\sum_{c,z}\pi(c,z)=1\). We first build a graph \(Y\). For \(q=1\) it will suffice. For \(q>1\) we will retain it with an explicitly described enlargement of one pair of vertex sets.

Here is the role of each space in the construction. The old trees enforce the finite exclusions. At a terminal a coordinate load can fall short. Two successive copies, called \(R\) and \(J\), let us pass that shortfall to different edges in the clopen and the Borel constructions. One special map \(\alpha\) between the \(J\)'s detects the clopen counts. The cycles and lines of \(S\) carry the Borel loads. The minimal homeomorphism on \(K\) will force density. First we balance the masses and charges of the sets about to be joined.

### 7.1. The old part

**The charge.** [OS26, §6.3] defines an initial charge \(\mu_{\rm init}\) on the \(T\) space with terminals on side 0, which is \(\bar H_0\). In the coordinate of a tuple \(\tau=(z_1,\ldots,z_d)\in\mathcal F\) it is the law of stage 1 on the permutations of one full list. It is finitely additive on clopen sets with values in \(\Gamma\) and rational coordinates, it is invariant under old edges, and
\[
 \mu_{\rm init}(\bar\Theta_0(c_*,z))=b_z,\qquad \mu_{\rm init}(\bar\Theta_0(c,z))=0\ \ (c\ne c_*),
\]
while its total on side 0 minus its total on side 1 is \(\mathbf 1\). Here \(c_*=d+1\), and \(b_z\in\Gamma\) counts the occurrences of \(z\) in each tuple, so \(\sum_zb_z=d\mathbf 1\). Put \(\lambda_0(U)=\mu_{\rm init}(\iota^{-1}U)\) for clopen \(U\subseteq H'_0\), and \(\lambda_1=0\) on \(H'_1\). Then \(\lambda_0\) is invariant under old edges and vanishes on clopen sets disjoint from \(Z_0\). For a relatively clopen \(V\subseteq Q_0(c,z)\) define \(\lambda_{c,z}(V)=\mu_{\rm init}(\iota^{-1}V)\). The preimage is clopen in the unmarked terminal cell, itself clopen. Write \(b(c,z)\) for the total of this charge. Thus \(b(c_*,z)=b_z\) and \(b(c,z)=0\) for \(c\ne c_*\).

To see the formula for the terminal mass, place \(z_j\) on color \(j\) in the last block, with all the other blocks on color 1, and average over all orderings. The discarded slot is uniform and the level has mass \(d\). Color \(d+1\) is always absent and chosen. The even mass exceeds the odd mass by one because counting all retained incidences gives \(d\) times the even mass minus the terminal mass equal to \(d\) times the odd mass.

**The spaces.** The old part is \(H'_0\times P\) together with \(H'_1\times P\). Old edges act on the first coordinate. On \(H'_i\times P\) put
\[
 \nu=\nu_i\otimes\nu_P,\qquad \mu(U)=\lambda_i\{\theta:(\theta,p_*)\in U\}+(\nu_i\otimes\mu_P)(U).
\]
Both are invariant under old edges. In \(H'_0\) the even levels are on side 0 and their mass exceeds that of the odd levels by one, by the count in [OS26, §6.3]. In \(H'_1\) the sides are exchanged. So in the old part the two sides have equal \(\nu\), and since \(\mu_P(P)=0\) the value of \(\mu\) on side 0 minus that on side 1 is \(\mathbf 1\).

The pair \((\nu,\mu)\) is filling on every nonempty clopen subset of \(H'_i\times P\), by Lemma 4 with \(Y=H'_i\). Indeed a nonempty clopen subset of \(H'_i\) contains a basic observation that prescribes a finite mark, by the proof of positivity in §6.6. It is disjoint from \(Z_i\), so the first term of \(\mu\) vanishes on its product with \(P\).

**Terminals.** Let \(\tilde\Theta_i(c,z)=\Theta_i(c,z)\times P\), with slices \(\tilde\Theta_i(c,z,n)=\Theta_i(c,z,n)\times P\) and the part at infinity \(Q_i(c,z)\times P\). By Corollary 8 and the properties of \(\mu_{\rm init}\),
\[
 \nu(\tilde\Theta_i(c,z))=d\,\pi(c,z),\qquad \mu(\tilde\Theta_0(c,z))=b(c,z),\qquad \mu(\tilde\Theta_1(c,z))=0,
\]
and a slice has \(\nu=m_n(c,z)\) and \(\mu=0\).

**Lifts.** Let \(\varrho=\iota\circ\varphi:\Theta_i(c,z)\to Q_i(c,z)\). It is continuous and fixes \(Q_i(c,z)\). A sequence \(\theta_t\) in slices \(n_t\to\infty\) converges to \(\xi\in Q_i(c,z)\) exactly when \(\varrho(\theta_t)\to \xi\), by continuity and the eventual clopen agreement of Proposition 7(5). For a clopen \(E\subseteq Q_i(c,z)\times P\) let its lift to the slice \(n\) be
\[
 E^{(n)}=\{(\theta,p)\in\tilde\Theta_i(c,z,n):(\varrho(\theta),p)\in E\}.
\]
Writing \(E\) as a finite union of rectangles, Corollary 8 gives for **every** \(n\ge2\)
\[
 \nu(E^{(n)})=m_n(c,z)\,(\bar\nu^{(i)}_\infty\otimes\nu_P)(E),\qquad
 \mu(E^{(n)})=m_n(c,z)\,(\bar\nu^{(i)}_\infty\otimes\mu_P)(E),\tag{2}
\]
and every clopen \(U\subseteq\tilde\Theta_i(c,z)\) meets the slice \(n\) in the lift of \(U\cap(Q_i(c,z)\times P)\) for all large \(n\). On the full inverse image of \(E\) under \(\varrho\times\mathrm{id}\), the product terms \(\nu,\nu_i\otimes\mu_P\) have the values on the right of (2) with \(d\,\pi(c,z)\) in place of \(m_n(c,z)\), by Proposition 7(2).

### 7.2. The new vertices

In the following names a subscript or superscript 0 or 1 is the side.

* \(R_1,J_0\) are copies of \(\tilde\Theta_0\), and \(R_0,J_1\) are copies of \(\tilde\Theta_1\), with their cells, slices and pairs.
* For each cell let \(S_{c,z}=D\times P\times Q_0(c,z)\) be the space of Lemma 6 with \(m_n=m_n(c,z)\), \(\nu_Q=\bar\nu^{(0)}_\infty\) and \(\lambda_Q=\lambda_{c,z}\). The hypotheses hold by Corollary 8. Let \(S\) be the disjoint union of the \(S_{c,z}\), and \(S^0,S^1\) two copies of \(S\). Write \(A_e(c,z)=A_e\times P\times Q_0(c,z)\) and \(A_e\) for the union over the cells. For \(e=0,1\) the slice \(n\) of \(A_e(c,z)\) is \(\{a\}\times P\times Q_0(c,z)\) with \(a=(C_n,0)\) or \(a=(C_n,n)\), and its part at infinity is \(\{(\gamma_e,0)\}\times P\times Q_0(c,z)\).
* \(K_0,K_1\) are copies of \(P\) with \(\nu=\Sigma_d\,\nu_P\) and \(\mu=\mu_K\). This pair is filling by Lemma 4 with \(Y\) a point of mass \(\Sigma_d\) and \(a=1/\Sigma_d\).

All these pairs are filling on every nonempty clopen subset, by §7.1 and Lemma 6. The totals are as follows.

| set | \(\nu\) | \(\mu\) |
|---|---|---|
| \(\tilde\Theta_0(c,z)\), \(R_1(c,z)\), \(J_0(c,z)\), \(A_0(c,z)\) | \(d\,\pi(c,z)\) | \(b(c,z)\) |
| \(\tilde\Theta_1(c,z)\), \(R_0(c,z)\), \(J_1(c,z)\), \(A_1(c,z)\) | \(d\,\pi(c,z)\) | \(0\) |
| \(A_2(c,z)\) | \(\pi(c,z)\,\Sigma_d\) | \(-b(c,z)\) |
| \(K_0\), \(K_1\) | \(\Sigma_d\) | \(-d\,\mathbf 1\) |

Summed over the cells, \(R_1,J_0,A_0\) have totals \((d,d\mathbf 1)\), the sets \(R_0,J_1,A_1\) have \((d,0)\), \(A_2\) has \((\Sigma_d,-d\mathbf 1)\) and \(S\) has \((2d+\Sigma_d,0)\). So the new vertices of side 0, namely \(R_0,J_0,S^0,K_0\), and those of side 1 have the same \(\nu\), and both have \(\mu\)-total zero. On all vertices together the sides have equal \(\nu\), and \(\mu\) of side 0 minus \(\mu\) of side 1 is \(\mathbf 1\).

### 7.3. Maps that respect the slices

The terminals of a slice must be joined to the cycle of the same index. So two of the maps must respect the slices, and they must be continuous at infinity.

**Lemma 13.** Fix a cell \((c,z)\), and \(i,e\in\{0,1\}\). Let \(A=A_e(c,z)\) with slices \(A_n\) and part at infinity \(A_\infty\), identified with \(P\times Q_0(c,z)\). Let \(J=\tilde\Theta_i(c,z)\) with slices \(J_n\) and part at infinity \(J_\infty=Q_i(c,z)\times P\). Let \(g_\infty:A_\infty\to J_\infty\) be a homeomorphism that carries \(\nu_P\otimes\bar\nu^{(0)}_\infty\) to \(\bar\nu^{(i)}_\infty\otimes\nu_P\) and \(\mu_P\otimes\bar\nu^{(0)}_\infty\) to \(\bar\nu^{(i)}_\infty\otimes\mu_P\).

1. There are homeomorphisms \(g_n:A_n\to J_n\), \(n\ge2\), carrying the pair of \(A_n\) to the pair of \(J_n\), such that for every clopen \(E\subseteq A_\infty\) the set \(g_n(\{a_n\}\times E)\) is the lift of \(g_\infty(E)\) to the slice \(n\) for all large \(n\). Here \(a_n\) is the point of \(D\) under the slice \(A_n\).
2. Let \(g'_n:A_n\to J_n\) be homeomorphisms carrying the pair of \(A_n\) to that of \(J_n\), whose uniform distances to \(g_n\), in both directions, tend to zero. Then \(g'=g_\infty\cup\bigcup_ng'_n\) is a homeomorphism from \(A\) onto \(J\). It carries \(\nu_S\) to \(\nu\) and \(\nu_D\otimes\mu_P\otimes\nu_Q\) to \(\nu_i\otimes\mu_P\) on clopen sets.

**Proof.** *Part 1.* On the slices the pairs are \(m_n\) times the product pairs, and the terms \(\mu_{\rm as}\) and \(\lambda_i\) vanish there. For each \(n\) partition \(A_\infty\) into the nonempty atoms \(\mathcal E_n\) of the first \(n-2\) sets in an enumeration of its clopens. For a cell \(E\), the set \(\{a_n\}\times E\) and the lift of \(g_\infty(E)\) to the slice \(n\) have the same values of the pair, by (2) and the hypothesis on \(g_\infty\). Both carry filling pairs, and both are nonempty since their \(\nu\) is positive. Map one to the other by rule 2 of §4.1, and let \(g_n\) be the union over the cells. Each clopen eventually occurs in the enumeration, which gives the assertion.

*Part 2.* The agreement on lifts persists for \(g'_n\). For a clopen \(E\subseteq A_\infty\), the full inverse images under \(\varrho\times\mathrm{id}\) of \(g_\infty(E)\) and its complement are disjoint compact sets. If both are nonempty they have positive distance. For large \(n\) replacing \(g_n\) by \(g'_n\) therefore preserves both membership tests. Empty and whole sets require no estimate.

For a clopen neighborhood in \(J\) of \(g_\infty(x)\), take its trace \(W\) on \(J_\infty\). Over \(g_\infty^{-1}(W)\), all sufficiently late slices map into the neighborhood by §7.1 and agreement on lifts. Discarding finitely many slices leaves a neighborhood of \(x\). This proves continuity at infinity. The joined map is a continuous bijection of compact Hausdorff spaces, hence a homeomorphism.

For a clopen \(U\subseteq A\) with trace \(E\) at infinity compare \(U\) to the whole set over \(E\). Their images agree with the whole set over \(g_\infty(E)\) except on finitely many slices. The two whole sets have equal product values by §7.1 and the hypothesis on \(g_\infty\), with common factor \(d\pi(c,z)\). Remove the exceptional slices on both sides, then restore the actual intersections with \(U\) and \(g'(U)\). Every subtraction and addition agrees because the slice maps preserve the pairs. This proves part 2 by finite additivity. \(\square\)

### 7.4. The edges

Each of the following maps becomes a set of edges between a set on one side and a set on the other. Each named map carries the pair of its source to the pair of its target, except \(\alpha\) on certain cells.

**Stage 1.** Join each terminal to its copy in \(R\). Join each point of \(R_{1-i}\) to its copy in \(J_i\). Call this the first map between \(R_{1-i}\) and \(J_i\). Between \(S^0\) and \(S^1\) add the identity and \(T_2\), and between \(K_0\) and \(K_1\) the identity and \(\Lambda\). The first two kinds add paths of length two at the terminals. The last two give disjoint lines, because \(T_2\) and \(\Lambda\) have no periodic points. The graph is a forest.

**Stage 2.** Pool all cells at each index \(n\). Add two maps respecting that index,
\[
 \gamma:A_0\subseteq S^1\to J_0,\qquad \beta^{-1}:A_1\subseteq S^0\to J_1.
\]
Write \(Q_i=\bigsqcup_{c,z}Q_i(c,z)\) here, and give its cells the measures \(d\pi(c,z)\bar\nu^{(i)}_\infty\). The resulting measure has total \(d\). Lemma 13 works unchanged on these unions. For whole lifts use the product pairs with this measure, and for slice lifts multiply by the common factor \(\chi(r(n))/d\), by (2). These equalities are all the proof needs. For \(e=i=0\) take \(g_\infty\) to exchange the coordinates of \(P\times Q_0\). For \(e=i=1\) take a homeomorphism from \(P\times Q_0\) onto \(Q_1\times P\) given by rule 2 of §4.1. Both product pairs are filling by Lemma 4 and have total \((d,0)\). No cell condition is imposed on this second map. Let \(g_n\) be the maps of part 1 in either case.

Enumerate the pairs consisting of one of the two cases and an index \(n\ge2\). For each in turn add a homeomorphism \(g'_n\) between the two slices that carries the pairs, keeps the graph a forest and is closer than \(1/(n-1)\) to \(g_n\) in both directions. Lemma 5 provides it, since at each step there are only finitely many clopen matchings. After these choices add the maps \(g_\infty\). By Lemma 13 the result is one homeomorphism between clopen sets in each case.

The first carries \(\mu_S\) to \(\mu\). After Lemma 13 only the two extra terms remain. On a clopen \(U\subseteq A_0\) the term \(\mu_{\rm as}\) sums the values \(\lambda_{c,z}\{\xi:((\gamma_0,0),p_*,\xi)\in U\}\) over cells. On its image the \(\lambda_0\) term sums \(\lambda_{c,z}\{\xi:(\xi,p_*)\in g'(U)\}\). These agree because \(g_\infty\) exchanges the coordinates. In the second case both terms vanish.

*The graph is still a forest.* A cycle uses finitely many edges. If it uses none of the maps \(g_\infty\), it lies in the graph of some step of the sequence, which is a forest. Consider the edges of the first \(g_\infty\). Such an edge joins \(((\gamma_0,0),p,\xi)\) in \(S^1\) to the copy in \(J_0\) of the terminal \((\xi,p)\) with \(\xi\in Q_0(c,z)\). Before these edges are added, the component of that copy consists of the old tree of \(\xi\) at the point \(p\) with the paths of stage 1 at its terminals. It lies over \(Z_0\), so no map of a slice touches it. The component of the other end is the line of the points \(((\gamma_0,k),\Lambda^kp,\xi)\) in \(S^0\) and \(S^1\). It meets \(A_0\) only at \(k=0\) and does not meet \(A_1\), so no other edge of stage 2 touches it. Thus each line receives exactly one new edge, and no cycle arises. The same holds for the second \(g_\infty\) with the lines over \(\gamma_1\) and the old trees in \(Z_1\).

**Stage 3.** Choose the remaining maps together by the finite family form of Lemma 5. Mapping any specified finite clopen partition to prescribed cells is an open condition. Where we require this, equal totals and filling on corresponding cells make the condition nonempty by §4.1.

* \(d-3\) further maps between \(R_{1-i}(c,z)\) and \(J_i(c,z)\) for each cell, \(d-3\) further maps between \(S^0\) and \(S^1\), and \(d-3\) between \(K_0\) and \(K_1\).
* Complete \(\beta\) by maps \(R_1\to A_0\subseteq S^0\) and \(K_1\to A_2\subseteq S^0\). With the maps of stage 2 this defines \(\beta:R_1\sqcup J_1\sqcup K_1\to S^0\), a bijection.
* Complete \(\gamma\) by maps \(A_1\subseteq S^1\to R_0\) and \(A_2\subseteq S^1\to K_0\). This defines a bijection \(\gamma:S^1\to J_0\sqcup R_0\sqcup K_0\).
* \(\alpha:J_0(c,z)\to J_1(c,z)\) for each cell. For \(c\ne c_*\) both sets have the totals \((d\pi(c,z),0)\). For \(c=c_*\) choose a point \(x^*_z\in J_0(c_*,z)\) and apply Lemma 5 after subtracting \(b_z\) times the point mass at \(x^*_z\) from the charge of the source. So
\[
 \mu(U)-\mu(\alpha U)=b_z\,1_U(x^*_z)\qquad\text{for clopen }U\subseteq J_0(c_*,z).\tag{3}
\]

In every case the two sets carry filling pairs with equal totals, by the table.

**Colors.** The edge at a terminal has its missing color \(c\), and \(\alpha\) has color \(c\) on the corresponding cell. Give the \(d-2\) maps between \(R\) and \(J\) distinct colors avoiding \(c,3\) there. The maps \(\beta,\gamma\) have color 3. Give the \(d-1\) maps between \(S^0\) and \(S^1\) the colors other than 3 and \(d+1\). Between \(K_0\) and \(K_1\) give the step \(\Lambda\) color \(d+1\) and the other \(d-2\) maps distinct colors avoiding \(3,d+1\).

## 8. What the first forest achieves

Let \(\mathcal G\) be the graph of §7 on the union of the old part and the new vertices.

### 8.1. Degree and colors

A terminal has its \(h\) old edges and one new edge of its missing color \(c\ne3\). A point of \(R\) has the edge to its terminal, \(d-2\) edges to \(J\) and one edge of \(\beta\) or \(\gamma\). A point of \(J\) has \(d-2\) edges to \(R\), one of \(\alpha\) and one of \(\beta\) or \(\gamma\). A point of \(S^0\) or \(S^1\) has \(d-1\) edges to the other copy and one of \(\beta\) or \(\gamma\). The same holds in \(K_0,K_1\). So \(\mathcal G\) is \(d\)-regular, and the colors at a vertex are distinct by the list in §7.4. Each color is a finite union of homeomorphisms between clopen sets with disjoint sources and disjoint targets, so it is a homeomorphism between clopen sets. The space is a Cantor space with clopen sides, and \(\mathcal G\) has no cycles and no parallel edges by §7.4.

### 8.2. The probability and the density of the components

Every map of §7.4 preserves \(\nu\), and so do the old edges. The total is finite. Divide by it. This is an invariant probability on the clopen sets.

Let \(\mathcal C\) be the closure of a component. It is invariant under every color, by continuity on the clopen domains. From an old vertex go forward to a terminal and to its copy in \(R\). From \(R_1\) go by \(\beta\) into \(A_0\subseteq S^0\). From \(R_0\) go back along \(\gamma\) into \(A_1\subseteq S^1\), and from there by the identity into \(S^0\). From \(J\) go to \(R\) by the first map. From a point of \(A_0\cup A_1\) in \(S^0\) go by \(T_2\) into \(A_2\subseteq S^1\), by part 1 of Lemma 6, and then by \(\gamma\) into \(K_0\). The identities take \(S^1\) into \(S^0\) and \(K_1\) into \(K_0\), and from \(A_2\) in \(S^0\) one goes back along \(\beta\) into \(K_1\). In \(K_0\) the identity and the return by \(\Lambda\) realize a minimal homeomorphism. So \(\mathcal C\) contains \(K_0\), hence \(K_1\). Reversing \(\gamma\) and \(\beta\) it contains \(A_2\) in both copies of \(S\), then reversing \(T_2\) all of \(S^0\) and \(S^1\), then \(R\) and \(J\), the terminals, and every old vertex, since each old component meets the terminals. So \(\mathcal G\) is minimal.

### 8.3. The clopen lists

The function \(\mu\) is finitely additive on the clopen sets of \(\mathcal G\) with values in \(\Gamma\). Every color preserves it, except for (3). Its value on side 0 minus its value on side 1 is \(\mathbf 1\) by §7.2. Let a clopen perfect matching have \(k\) copies. Integrate its incident sums against \(\mu\) over the two sides and subtract, as in [OS26, §8.2]. With \(f(z)\) the load of the edge of \(\alpha\) at \(x^*_z\), this gives \(k\mathbf 1=\sum_zb_zf(z)\). The coordinate indexed by \((z_1,\ldots,z_d)\) says that \(\sum_{j=1}^d f(z_j)=k\). The last assertion of Lemma 2 gives \(k\in M\). So \(C\subseteq M\).

Conversely let \(g_r\) be an entry of \(\mathbf g\). Put on each old edge the corresponding coordinate of its vector. On the edge at a terminal put the coordinate \(z_r\) of the last block of its deficit. On the first map between \(R\) and \(J\) put \(g_r-z_r\), on \(\alpha\) put \(z_r\), on the identities between \(S^0,S^1\) and between \(K_0,K_1\) put \(g_r\), and zero on all other edges. The last block sums to \(\mathbf g\) at every nonterminal. The maps between \(R\) and \(J\) and the map \(\alpha\) respect the cells, on which \(z\) is constant. So every incident sum is \(g_r\) and the loads are locally constant. Unit loads give \(d\). Hence \(C=M\). The probability has full support by §2, so \(C_0=C_1=C\).

### 8.4. The finite Borel exclusions

Let a Borel matching cover side \(s\) on \(k\) copies. Restrict its loads to the old edges of \(Z_{1-s}\times\{p_*\}\). This set is closed and invariant under old edges, and \(\varphi\) identifies it with the \(T\) space \(\bar H_{1-s}\), whose \(A\)-levels are on side \(s\). No new edge touches an \(A\)-level. So the loads cover all copies of those levels by old edges. At the receiving vertices the sums can only decrease when we discard the other edges. Section 3.2 therefore excludes every \(k\in E_s\). The same reasoning works after carrying the whole graph on a fixed product slice, provided no new edge touches an \(A\)-level.

### 8.5. The Borel covers

Fix \(s\) and let \(k\) be an entry of \(\mathbf a_s\), say its coordinate \(b\). We give loads with sum at most \(k\) at every vertex and exactly \(k\) on side \(s\). Choose a residue modulo \(d\), using zero unless specified. By [OS26, §2.1] they define a matching covering side \(s\). By addition, since we included \(d\) in both vectors, this gives \(T_s\subseteq B_s\).

*Old edges.* Over the trees with finite marks, in both old forests, put \(k\) on the edges whose mark \(x_n\) has its index \(n\) in the chosen residue and zero on the others. Over \(Z_0\) and \(Z_1\) put on each edge the coordinate \(b\) of its vector. A nonterminal with finite marks has sum \(k\). A nonterminal over \(Z_i\) has sum \(k\) if it is on side \(s\) and at most \(k\) otherwise, by admissibility.

*Terminals.* Define the demand \(\ell\) of a terminal. In the slice \(n\) let \(\ell=k\) if the index \(r(n)\) of the missing mark lies in the chosen residue, and \(\ell=0\) otherwise. Call this number \(\epsilon_n\). It is the same in both forests. Over \(Z_s\), whose terminals are on side \(s\), let \(\ell\) be the coordinate \(b\) of the deficit. Over \(Z_{1-s}\) let \(\ell=0\). Put \(\ell\) on the new edge of the terminal. In a slice the old edges of a terminal carry \(k-\epsilon_n\), since the marks of its edges and the missing mark form a block. So every terminal has sum \(k\), except that over \(Z_{1-s}\) the sum is at most \(k\).

*\(R\), \(J\) and \(K\).* At the copies of a terminal put \(k-\ell\) on the first map between \(R\) and \(J\), and \(\ell\) on the edge of \(\gamma\) or \(\beta\) at the copy in \(J\). Put \(k\) on the identity between \(K_0\) and \(K_1\). Put zero on \(\alpha\), on the rest of \(\beta\) and \(\gamma\) and on all further maps. Then the sums at \(R\), \(J\) and \(K\) are \(k\).

*\(S^0\) and \(S^1\).* Only the identity and \(T_2\) carry load. A point \(x\in S\) has copies \(x^0,x^1\). The identity joins them, and \(T_2\) joins \(x^0\) to \((T_2x)^1\). By the previous step \(x^1\) receives \(\ell\) of the terminal of \(\gamma(x^1)\) if \(x\in A_0\), and \(x^0\) receives \(\ell\) of the terminal of \(\beta^{-1}(x^0)\) if \(x\in A_1\). The maps of stage 2 respect the slices.

Over a cycle \(C_n\) write \(j\in\{0,\ldots,2n-1\}\) for the position. Put \(k-\epsilon_n\) on the identity for \(0\le j\le n\) and \(k\) otherwise. Put \(\epsilon_n\) on the edge of \(T_2\) from position \(j\) for \(0\le j\le n-1\) and zero otherwise. The demand enters at position 0 in \(S^1\) and leaves at position \(n\) in \(S^0\), and it is \(\epsilon_n\) at both. All sums are \(k\).

Any residue works if it is used for both the old edges and the missing marks in both forests, since each block contains exactly one index of that residue.

![Eight positions on each of two copies of a cycle, with the path between the two terminals shown.](figures/routes.png)
*Figure 2. Here \(n=4\) and \(r(4)=-1\). The drawing uses residue \(-1\) in both tests, giving \(\epsilon_4=k\). The shift supplies the first four steps and the identity pairs positions 5 through 7. The wrap concerns only the position, since the shift also acts by \(\Lambda\). With residue zero we have \(\epsilon_4=0\) and use the identity throughout.*

On the points \(((\gamma_0,j),p,\xi)\) let \(\eta\) be the demand of the terminal \((\xi,p)\) of \(Z_0\times P\). It is the coordinate \(b\) of the deficit of \(\xi\) if \(s=0\), and zero if \(s=1\). It does not depend on \(j\) or \(p\). Put \(k-\eta\) on the identity and \(\eta\) on the edge of \(T_2\) for \(j\ge0\), and \(k\) and zero for \(j<0\). The demand enters at \(j=0\) in \(S^1\) and is passed on forever. All sums are \(k\).

On the points \(((\gamma_1,j),p,\xi)\) let \(\eta\) be the demand of the terminal whose copy \(\beta\) sends to \(((\gamma_1,0),\Lambda^{-j}p,\xi)\). It is constant along the orbit of \(T_2\). Put \(k-\eta\) on the identity for \(j\le0\) and \(k\) for \(j>0\). Put \(\eta\) on the edge of \(T_2\) from position \(j\) for \(j\le-1\) and zero for \(j\ge0\). The demand arrives from the left and leaves at \(j=0\) in \(S^0\). All sums are \(k\).

On the points over \(\infty\) put \(k\) on the identity and zero on \(T_2\).

*Regularity.* The loads are locally constant on the open sets of old trees with finite marks and of points over the cycles, and on their copies. On each of the closed sets \(Z_i\times P\), the parts at infinity of \(R\) and \(J\), the sets over one point \((\gamma_e,j)\) and the set over \(\infty\) they are continuous. So they are Borel.

Thus \(T_s\subseteq B_s(Y)\) and \(B_s(Y)\cap E_s=\varnothing\). If \(q=1\) these inclusions finish the spectrum calculation. The regularity of the resulting perfect matchings is proved in §13. We now assume \(q>1\).

## 9. A test for every nonmultiple

### 9.1. What one star should detect

Write \(p=d/q\). Imagine a new vertex on side 0 with \(d\) incident edges, numbered in order. Give the first \(p\) arms coefficient \(d-p\), and the remaining arms coefficient \(-p\). Denote these integers by \(c_j\), \(1\le j\le d\). They sum to zero. If the loads \(l_j\) sum to \(k\), then
\[
 \sum_j c_j l_j=d\sum_{j=1}^p l_j-pk .
 \tag{4}
\]
Vanishing of the left side forces the first \(p\) loads to sum to \(k/q\). We will find a fixed positive measure set of centers such that, for each Borel cover in either direction, the identity holds almost everywhere on that set. The exceptional null set may depend on the cover.

There is room for positive witnesses. Group the indices by their residues modulo \(p\). Each of the \(p\) groups has size \(q\) and contains one positive index. Select the group containing 1. Write \(I\) for its indices. The sum of the \(c_j\)'s in **each** group is zero since \(d-p=(q-1)p\). A load of \(k/q\) on each selected arm and zero elsewhere obeys (4) with left side zero. When \(q=d\) there is just one group and every arm is selected.

The rest of the proof makes this calculation unavoidable. We use a product coordinate \(\varpi\) which is unchanged by all edges of a large part of the graph. A potential depending only on \(\varpi\) has zero difference on those edges. The remaining edges will join centers to that part. We arrange for their potential differences to approximate the coefficients in (4), localized to any chosen clopen test on a closed set of centers.

### 9.2. Making places for the arms

Use the construction of \(Y\) from §7 with the following modification at \(K_0,K_1\). We describe the choices in their order so that no cycle is introduced. Keep the original copy of \(K\) on each side as layer 0. Add \(d\) more copies, numbered \(1,\ldots,d\), with the same pair on each. Write
\[
 a=\Sigma_d,\qquad b=-d\mathbf 1
\]
for the positive mass and charge of **one** layer. The layers on the two sides have common coordinates. In particular their identity edges make sense. Call the union of the \(d\) extra layers in these common coordinates \(H\), and its individual layers \(H_j\). Here \(H_j\) denotes a copy of \(P\), distinct from the tree spaces \(H'_i\) used earlier.

Replace the step by \(\Lambda\) at stage 1 by the step to the next layer, keeping the \(P\) coordinate until the last layer, then going from layer \(d\) to layer 0 by \(\Lambda\). Retain the identity in every layer. The new step is a minimal homeomorphism on the union because its \((d+1)\)-st power on each layer is \(\Lambda\). The identity and the step give lines as before. The maps \(\beta,\gamma\) involving \(K\) still use only layer 0. At stage 3 choose the \(d-3\) further matchings within each layer, respecting the finite clopen subdivision specified below. The finite family form of Lemma 5 applies with these open cell conditions, since corresponding pieces carry identical pairs. Do this after stage 2, before adding the arms.

Call this partial forest \(Y'\), with mass \(\nu'\) and charge \(\mu'\) before normalization. The argument of §8.2 still proves minimality, since reaching layer 0 now gives all layers in the closure. The difference of the side charges is still \(\mathbf 1\), and the only charge discrepancies are (3). Each vertex over \(H\) has degree \(d-1\), and every other vertex has degree \(d\). Each added layer contributes equally to the two sides.

Set \(\epsilon=a/(8dp)\), a positive rational with \(4dp\epsilon<a\). In the common \(P\) coordinate choose disjoint clopen sets \(D_j\), \(1\le j\le d\), each of layer mass \(p\epsilon\) and charge zero. Rule 1 of §4.1 applies with a remaining cell of mass \(a-dp\epsilon>0\) and charge \(b\). Use the same sets in all the extra layers.

For each negative index \(j\), let \(i\) be the positive index of its group. At \(t=+\epsilon\) reassign the copy of \(D_j\) in \(H_j\) to \(i\). At \(t=-\epsilon\) reassign its copy in \(H_i\) to \(j\). Leave all other points in place. This gives two partitions \(V_j(t)\) of \(H\). Within each layer use the common refinement by the two assigned indices as the subdivision for the internal matchings. We have
\[
 \nu'(V_j(t))=a+c_jt,\qquad \mu'(V_j(t))=b,
 \qquad \bigcup_{j\in I}V_j(t)=\bigcup_{j\in I}H_j .
 \tag{5}
\]
Indeed the positive index gains or loses \((q-1)p\epsilon\) and each negative index loses or gains \(p\epsilon\). Every position in \(H\) can belong to at most two different indices over the two choices and the original partition.

![Two families of four arms connect to two partitions of the same four layers.](figures/stars.png)
*Figure 3. For \(d=4,\ q=2\) the coefficients are \(2,2,-2,-2\). The selected indices are 1 and 3. The individual boundaries move on the positive half of the product, but the union of the selected parts is unchanged. The drawing represents families of edges, each parametrized by a Cantor space.*

### 9.3. A closed set and a second charge

Let \(Z=\{0,1\}^{\mathbb N}\) be a new Cantor space. Write \(Z_+,Z_-\) for the halves determined by the first bit, and set \(t(\varpi)=\pm\epsilon\) there. In \(H\times Z\) put
\[
 V_j=\{(x,\varpi):x\in V_j(t(\varpi))\},\qquad W_j=H_j\times Z .
\]
In §§9–12, \(V_j\) refers to an arm endpoint set, and we refer to the two sides by their numbers. The spaces \(Z_i\) of §6 still denote the all-infinite trees.

In the unreserved remainder of \(H_1\) choose a closed nowhere dense set \(F\) of positive mass. Indeed, enumerate a countable base there and take in each nonempty basic set a clopen subset of positive mass, keeping the sum of the masses strictly below the mass of the remainder. The complement in the remainder works. Put \(L=F\times Z\subset V_1\).

We need a group of charge values that can record which part of \(L\) lies in a given clopen. Enlarge the first charge group to \(G_1=\mathbb F^{\mathcal F}\), including \(\Gamma\) coordinatewise. Let \(G_2\) be the \(\mathbb F\)-vector space of locally constant functions \(L\to\mathbb F\), the field being given the discrete topology for this definition. Each function has finite range. Both groups are countable, since a compact metrizable space with a clopen base has only countably many clopens. Write \(1_L\) for the constant one in \(G_2\).

**Lemma 14 (charges on the new coordinate).** There are a probability \(\rho\) on \(Z\) with clopen values in \(\mathbb F\) and charges \(\zeta,\theta\) in \(G_1,G_2\) such that the triple is filling in the sense of §4.1 and
\[
 \rho(Z_\pm)=1/2,\qquad \zeta(Z_\pm)=0,\qquad
 \theta(Z_\pm)=\pm(2\epsilon)^{-1}1_L .
 \tag{6}
\]
For a cylinder \(C\) of length \(n\ge1\), the function \(\theta(C)(x,\varpi)\) depends on \(\varpi\) only through its first \(n-1\) digits.

**Proof.** Begin with (6). List all requests \((U,r,u,v)\) infinitely often, with \(U\) nonempty clopen, \(r\in\mathbb F\) positive and \((u,v)\in G_1\times G_2\). After fixing the two halves, alternate a stage halving all masses and a stage for one request. When passing from length \(n\) to length \(n+1\), a request is eligible if \(U\) is a union of length \(n\) cylinders, \(r<\rho(U)\), and \(v\) depends on at most the first \(n\) digits of \(\varpi\). Every locally constant function on \(F\times Z\) satisfies the last condition eventually by compactness and a finite rectangle decomposition.

For an eligible request split each length \(n\) cylinder in \(U\) into its two children, giving its first child the fraction \(r/\rho(U)\) of its mass. On the first child of one of them give charge \((u,v)\), and on the other first children give zero. Use subtraction for the second children. The union of the first children has precisely the requested values. Elsewhere, and on halving or ineligible steps, halve the mass and assign zero charge to the first child and the parent's charge to the second.

The digit bound starts with the constant functions in (6). At length \(n+1\) the second charge is formed from the parent's value and a function of at most the first \(n\) digits of \(\varpi\), so the bound persists. All masses stay positive. Consistency defines the three functions on clopens. Once \(U\) is resolved its mass is fixed, so every valid request succeeds. Extend the mass as in §2.2. \(\square\)

One consequence explains the digit bound. For every nonempty proper clopen \(A\subset Z\),
\[
                \int_A t\,d\theta\ne 1_{F\times A}.
 \tag{7}
\]
Choose the least length \(n\) resolving \(A\). Then \(n\ge1\). The left side is a linear combination of length \(n\) charge values and depends on at most \(n-1\) digits of \(\varpi\). At two children of some common parent the right side takes different values. In contrast, \(\int_Z t\,d\theta=1_L\) by (6). We will use (7) to make every component visit every open part of \(Z\).

## 10. Choosing the stars

### 10.1. What each arm must preserve

Take \(Y'\times Z\) with all edges of \(Y'\) acting at fixed \(\varpi\). Fix \(\varpi_*\in Z\). Use the following mass and two charges, defined on rectangles and extended by finite additivity.
\[
 \begin{aligned}
 \nu &=\nu'\otimes\rho,\\
 \mu &=\mu'\otimes\delta_{\varpi_*}+\nu'\otimes\zeta,\\
 \Theta&=\nu'\otimes\theta .
 \end{aligned}
 \tag{8}
\]
The first charge remembers a single point of the new coordinate. This matters for (3). Averaging the old defect over \(Z\) could replace an integer load by a nonintegral average. On a clopen subset of an exceptional source the difference of the new charges is \(b_z\) times evaluation at \((x_z^*,\varpi_*)\). This follows first on rectangles from (3) and then by addition. Every inherited edge preserves \(\nu,\Theta\).

Take the center spaces \(O_0,O_1\) to be separate copies of \(V_1,W_1\), respectively, with their inherited values from (8). Attach \(O_0\) to the sets \(V_j\) on side 1 and \(O_1\) to the sets \(W_j\) on side 0. Write the attaching homeomorphisms as \(u_j:O_0\to V_j\) and \(v_j:O_1\to W_j\). Fix \(u_1,v_1\) to be the copy maps. For clopen \(U\subseteq O_0\) write \(\Delta(U)=1_{U\cap L}\in G_2\), using the copy identification. Require preservation of \(\nu,\mu\) on all arms and impose the following identities on the remaining charge.
\[
 \begin{aligned}
 \Theta(u_jU)&=\Theta(U)+(c_j-c_1)\Delta(U),\\
 \Theta(v_jU')&=\Theta(U')\qquad(U'\subseteq O_1\text{ clopen}).
 \end{aligned}
 \tag{9}
\]
The fixed maps meet these conditions. For every \(j\), (5) and (6) give
\[
 \begin{array}{c|ccc}
       &\nu&\mu&\Theta\\ \hline
 V_j & a & b & c_j1_L\\
 W_j & a & b & 0
 \end{array}
\]
since the mass profile of \(V_j\) is \(a+c_jt\), the first charge of either section is \(b\), and \(\zeta\) vanishes on each half. Thus the required totals agree in (9). The two centers add equal masses and equal first charges to the two sides.

**Lemma 15.** The triples in (8) are filling, including on every clopen subspace used for an arm. On \(O_0\) this remains true after replacing \(\Theta\) by \(\Theta+r\Delta\) for any \(r\in\mathbb F\).

**Proof.** In the given nonempty clopen take a nonempty rectangle \(B\times C\) avoiding \(\varpi_*\) in its second coordinate and avoiding \(L\) when the extra term is used. This is possible because the excluded closed sets are nowhere dense. Shrink it until its mass is below both the desired mass and the mass to be left over. Reserve half its mass. Outside the rectangle take a clopen of the desired mass less the reserve, by taking whole rectangles in succession and splitting the last one in the \(Z\) coordinate with Lemma 14. All divisions are by positive elements of \(\mathbb F\). For the reserve use \(B\times C'\) with \(C'\subseteq C\). Its triple is
\[
      \nu'(B)\bigl(\rho(C'),\zeta(C'),\theta(C')\bigr).
\]
Divide the remaining charges by \(\nu'(B)>0\), using the \(\mathbb F\)-vector spaces \(G_1,G_2\). Lemma 14 then supplies \(C'\) with half the mass of \(C\) and those two charge values. Adding the two chosen parts proves the assertion. \(\square\)

Let \(\mathcal H\) be the product of the spaces of all the unfixed arm maps subject to (9) and preservation of \(\nu,\mu\). Each factor is a space of maps preserving a filling pair, by grouping the two charges and giving the source the indicated adjustment. Hence \(\mathcal H\) is nonempty and completely metrizable by §4. A neighborhood basis at a tuple prescribes, for each arm, the images of finitely many clopen partition cells. Indeed, we can take both partitions arbitrarily fine by intersecting a small mesh partition with preimages of another one. Conversely, finite clopen partitions have positive separation between distinct cells.

### 10.2. Degrees, colors and cycles

The center spaces are clopen summands of the new vertex space. Each center has degree \(d\). Every point above \(H\) receives exactly one arm by the partitions, restoring degree \(d\). Give arm \(j\) color \(j\) on both sides. Use \(d+1\) on the cyclic step between layers in §9.2. In each cell of the common refinement the external colors possible on either copy together form a set of size at most two. Give the identity and the \(d-3\) additional internal maps distinct colors from \(1,\ldots,d\) avoiding those colors. There are at least \(d-2\) choices. The internal maps respect these pieces by construction. On layer 0 avoid just color 3 for the external edge and \(d+1\) for the step. This changes no color at a vertex outside the layers. All domains and ranges in the coloring are clopen and only finitely many pieces are used.

The product forest together with the two fixed arms is a forest, since the fixed arms add leaves. By Lemma 5 and the product observation following it, the choices in \(\mathcal H\) producing a forest form a dense countable intersection of open sets. The graph carries a finite positive invariant mass with full support for every choice. Normalization gives a probability.

### 10.3. Moving between all product slices

**Lemma 16.** A dense countable intersection of open subsets of \(\mathcal H\) gives minimal graphs.

**Proof.** Take \(j=p+1\), so \(c_j\ne c_1\). Only \(u_j\) and the fixed \(u_1\) will be needed. A closed union of components that meets \(Y'\times\{\varpi\}\) contains this whole slice by minimality of \(Y'\). A component starting at a center reaches such a slice in one step.

At a level \(m\), call two length-\(m\) cylinders \(A,B\) linked in that order if from every coordinate in \(A\) there is a center over that coordinate taken by \(u_j\) over \(B\), and every coordinate in \(B\) has an endpoint there with preimage over \(A\). This relation is locally constant in the map, because the images and inverse images of the finitely many clopen pieces over these cylinders are locally fixed. Hence for each \(m_0\) it is open to have some \(m\ge m_0\) whose links connect all its cylinders as an undirected graph.

For density start with a neighborhood prescribing the images \(U_i\to R_i\) of a clopen partition for \(u_j\). Identify \(O_0\) with \(V_1\). Choose \(m\ge m_0\) so that all \(U_i,R_i\) are unions of rectangles with length-\(m\) cylinders as second sides. Join \(A,B\) provisionally if some \(U_i\) contains a nonempty rectangle over all of \(A\) and \(R_i\) contains one over all of \(B\).

This finite graph is connected. Otherwise a nonempty proper union \(A_*'\) of cells forming one component gives
\[
 u_j\bigl(V_1\cap(H\times A_*')\bigr)=V_j\cap(H\times A_*').
\]
Indeed every nonempty source cell and its paired target have all their projections in one component. Applying (9) and subtracting the two profiles \(a+c_jt\) and \(a+c_1t\) gives
\[
 (c_j-c_1)\int_{A_*'}t\,d\theta=(c_j-c_1)1_{F\times A_*'}.
\]
Here \(L\) meets the source in exactly \(F\times A_*'\). This contradicts (7).

For every provisionally joined ordered pair choose a witness \(i\). Reserve two disjoint clopen subrectangles at each end, still projecting onto the entire corresponding cylinder. Make all source reservations mutually disjoint, and likewise all target reservations. This is possible for a finite list by successively splitting the nonempty atoms cut out by the first-coordinate clopens into enough nonempty parts.

Inside the first reserved source rectangle over \(A\) choose a thinner rectangle still projecting onto all of \(A\), with mass smaller than that of its reserved target over \(B\). By Lemma 15 choose a clopen part of that target with matching mass and both prescribed charges, including the adjustment on the source. Prescribe this pair. In the second reservations start with a thin target rectangle over all of \(B\) and choose its preimage in the source over \(A\) by the same filling property. The remaining values agree by subtraction. If the remaining mass is zero both remaining sets are empty. Rule 2 of §4.1 finishes each map. This gives a nonempty open refinement.

These reservations make every provisional pair a link. Thus each of the open conditions indexed by \(m_0\) is dense. Take their intersection. For any tuple in it, a closed union of components containing a whole slice over \(A\) reaches a slice over \(B\) along a link, using the fixed arm and \(u_j\). It then contains the whole new slice. The reverse direction uses the other half of the link. Connectivity gives a slice in every cylinder at arbitrarily large levels, hence a dense set of slices. Closure gives every slice and then both center spaces. \(\square\)

## 11. Approximating the prescribed differences

A function on the vertices gives a difference on each oriented edge by subtracting its value at the start from its value at the end. We want such differences to vanish on all inherited edges and approximate prescribed numbers on the arms. The first requirement is easy if the potential is constant on \(Y'\times\{\varpi\}\). The second poses a difficulty. A neighborhood in \(\mathcal H\) may already prescribe the images of very small clopens. We have to match distributions of heights inside each prescribed pair.

The charge \(\Theta\) specifies the mean height on every cell of a chosen finite partition. We will spread the heights around their means over a long interval. The next calculation explains why this leaves almost no further obstruction.

### 11.1. Mixing translates of a long interval

For a bounded probability law with distribution function \(P(x)\), its quantile at \(0<u<1\) is the least \(x\) with \(P(x)\ge u\). Write \(\mathsf W(P,Q)\) for the integral over \(0<u<1\) of the absolute difference of the two quantiles. Feeding the same uniform \(u\) to both quantiles gives a coupling with this expected absolute difference. We also have
\[
 \mathsf W(P,Q)=\int_{\mathbb R}|P(x)-Q(x)|\,dx .
\]
Indeed, for fixed \(x\) the two sets of parameters whose quantiles are at most \(x\) are initial intervals of lengths \(P(x),Q(x)\). Integrating the measure of their symmetric difference first in \(x\) or first in \(u\) gives the formula. In particular any coupling bounds \(\mathsf W\) from above, since at any threshold the probability of opposite outcomes is at least the absolute difference of the two probabilities. The triangle inequality follows directly from the quantiles.

**Lemma 17 (flat distributions).** Let \(S\) have a finite distribution in \([-R,R]\) with mean \(a_0\). Let \(U\) be independent and uniform on \([0,N]\), with \(N>2R\). Then
\[
 \mathsf W\bigl({\rm law}(U+S),{\rm law}(U+a_0)\bigr)
       =\frac{\operatorname{Var}(S)}{N}\le\frac{R^2}{N}.
\]

**Proof.** Put \(y_+=\max(y,0)\) and \(H(x)=\mathbb E(x-S)_+-(x-a_0)_+\). Convexity gives \(H\ge0\), and \(H\) vanishes outside \([-R,R]\). The distribution function of \(U\) is \((x_+-(x-N)_+)/N\). Thus the difference of the two distribution functions is \((H(x)-H(x-N))/N\). The supports do not overlap. Integrating each ramp up to \(R\) gives
\[
 \int H(x)\,dx
   =\tfrac12\bigl(\mathbb E(R-S)^2-(R-a_0)^2\bigr)
   =\tfrac12\operatorname{Var}(S).
\]
There are two copies of this integral in the absolute difference. \(\square\)

In particular two mixtures with possibly different shift distributions bounded by \(R\) have distance at most the absolute difference of their mean shifts plus \(2R^2/N\). This follows by inserting the two single translates, whose quantiles differ by the difference of their shifts. If the uniform variable in both mixtures is replaced by the midpoints of \(M'\) equal intervals with equal probabilities, the bound increases by at most \(N/M'\) by coupling each point to its midpoint.

### 11.2. Realizing a coupling by homeomorphisms

**Lemma 18.** Consider a prescribed pair of nonempty clopen sets \(U\to V\) for an unfixed arm, with equal triples using the adjusted source charge when required. Suppose both pieces have locally constant real heights. For any \(\eta>0\) the arm can be chosen on this pair so that the mean absolute height difference is below the quantile distance of the two normalized height laws plus \(\eta\).

**Proof.** Partition by height. The probabilities are in \(\mathbb F\). On the unit interval lay out the source probabilities in order of height, then independently lay out the target probabilities in order. Intersections of these intervals give the common quantile coupling. Each entry is in \(\mathbb F\) because interval endpoints are finite sums in the field. If the product coupling has cost \(C\), mix in a rational proportion strictly between zero and \(\min(1,\eta/(C+1))\) of this coupling. All entries become positive while the cost increases by less than \(\eta\).

Multiply the entries by the common mass. This gives a rectangle of strictly positive submasses with the prescribed row and column sums. For the charges, work in the product group \(G_1\times G_2\). Put the charge of each row except the first in its first column, and the charge of each column except the first in its first row. Put zero elsewhere except at the common corner. Fill that corner to give the first row its required sum. Equality of totals then gives the first column its required sum. Lemma 15 splits each row and column using its submasses and charges. Match the corresponding pieces by §4.1. This carries the adjusted source charge on every clopen, as required by (9). \(\square\)

The positive perturbation in this proof permits a charge of arbitrary size on a piece of arbitrarily small mass. Requiring a zero-mass piece to carry such a charge would invalidate the construction.

### 11.3. Simultaneous approximation on the arms

For a clopen set \(U_*\subseteq O_0\) let \(f=1_{U_*}\) on \(O_0\), and set \(w=f1_L\), zero outside \(L\). Orient each arm from its center to its endpoint, on both sides. For a potential \(P\) write \(\partial_{u_j}P=P\circ u_j-P|_{O_0}\), and use the corresponding convention on \(O_1\).

**Lemma 19.** For a dense countable intersection of open sets in \(\mathcal H\), for every such \(U_*\) and every \(\delta>0\) there is a locally constant real potential \(P\), constant on each \(Y'\times\{\varpi\}\), with
\[
 \sum_{j=1}^d\int_{O_0}|\partial_{u_j}P-c_jw|\,d\nu
 +\sum_{j=1}^d\int_{O_1}|\partial_{v_j}P|\,d\nu<\delta .
 \tag{10}
\]

**Proof.** For a fixed potential the strict inequality is open in the maps. Sufficiently small changes leave all its finitely many clopen tests unchanged. It suffices to prove density for one \(U_*,\delta\), then intersect over all clopen sets, countably many, and tolerances \(1/(n+1)\) for \(n\ge0\).

**Step 1. Prescribe the means.** Start in a basic neighborhood and choose a tuple in it. Define an \(\mathbb F\)-linear functional with values in \(\mathbb R\) on \(G_2\) by
\[
       \lambda(v)=\int_L f\,v\,d\nu .
\]
This integral uses the actual mass on the copy \(L\subseteq O_0\), so \(\lambda(\Delta(U))=\int_U w\,d\nu\). It need not have values in the field. Heights will be real numbers.

Let \(A_0'\) be the total mass of the vertex space and put
\[
 e_0=\frac{\delta}{16d^2},\qquad \tau=\frac{\delta}{16d(A_0'+1)} .
\]
Choose a clopen neighborhood \(W\subseteq O_0\) of \(U_*\cap L\) with \(\nu(W\setminus(U_*\cap L))<e_0\), possible by regularity and compactness. Put \(g=1_W\). Refine the prescribed clopen pairs for each unfixed arm so \(g\), extended by zero, is constant on each source, taking the images under the chosen tuple. This refinement still leaves a neighborhood of that tuple.

Choose a partition of \(Z\) into cylinders of a single length resolving all these source and target cells as finite unions of rectangles, including the identifications through \(u_1,v_1\). For each of its cells \(A\) put
\[
                  s_A=\lambda(\theta(A))/\rho(A).
\]
Split \(A\) into \(M'\) clopens of equal \(\rho\)-mass by Lemma 14. Give them the heights \(s_A\) plus the successive midpoints of \(M'\) equal subintervals of \([0,N]\). Call the resulting function \(H_Z\). The real length \(N\) and positive integer \(M'\) will be fixed in step 3. Put
\[
 \begin{aligned}
 P(y,\varpi)&=H_Z(\varpi),\\
 P|_{O_0}&=H_Z\circ{\rm pr}_Z\circ u_1-c_1g,\\
 P|_{O_1}&=H_Z\circ{\rm pr}_Z\circ v_1.
 \end{aligned}
\]
In particular the first arms have differences \(c_1g\) and 0. Every inherited edge has difference zero.

**Step 2. Compare laws in a prescribed pair.** On any resolved set \(R\) in the product of positive mass the height law is a mixture of those midpoint laws shifted by the \(s_A\)'s. Indeed in each rectangle \(B\times A\) the conditional distribution on the second factor is \(\rho|_A/\rho(A)\). The mean shift is
\[
 \frac{1}{\nu(R)}\sum_{B\times A\ \text{in } R}
             \nu'(B)\rho(A)s_A
       =\frac{\lambda(\Theta(R))}{\nu(R)},
\]
using any disjoint decomposition over partition cells. This applies on the centers through the fixed first arms before the subtraction of \(c_1g\).

On a pair \(U\to V\) of arm \(u_j\), compare **the source height plus \(c_jg\)** with the target height. The source shift is increased by \((c_j-c_1)g|_U\) relative to the unadjusted product height. Applying \(\lambda\) to (9) gives \(\lambda(\Theta(V))=\lambda(\Theta(U))+(c_j-c_1)\nu(U\cap L\cap U_*)\). Divide by the common mass and subtract the adjustment. The target mean shift minus the adjusted source mean shift is
\[
           \frac{c_j-c_1}{\nu(U)}\int_U(w-g)\,d\nu .
 \tag{11}
\]
For a pair of arm \(v_j\) the two mean shifts agree without adjustment.

**Step 3. Couple the heights.** The shifts, including all adjustments, are bounded in absolute value by \(R=\sum_A|s_A|+d\), since \(|c_j-c_1|\le d\). Choose
\[
 N=4R^2/\tau+2R+1,\qquad M'>2N/\tau .
\]
Then \(N>2R\) and \(2R^2/N+N/M'\le\tau\). On each prescribed pair of each unfixed arm apply Lemma 17 with its midpoint estimate, then Lemma 18 with \(\eta=\tau\). Relative to the desired differences \(c_jg\) and zero, the mean absolute error is at most the absolute mean discrepancy plus \(2\tau\). Glue the maps of these pairs. The potential stays unchanged because it uses only the fixed arms.

Multiply by each pair's mass and sum within an arm. By (11) the discrepancies contribute at most \(d e_0\). Changing \(g\) back to \(w\) costs at most another \(d e_0\), since \(|c_j|\le d\). For the fixed arms only this last cost is needed. Each arm has source mass at most \(A_0'\). Thus the total error in (10) is at most
\[
 2d(2d e_0+2 A_0'\tau)\le \delta/4+\delta/4<\delta .
\]
The new maps respect all the prescribed pairs, giving density in the original neighborhood. \(\square\)

## 12. Why every nonmultiple fails

**Proposition 20.** For \(q>1\) there is a choice of the arms giving a minimal forest with an invariant probability such that every Borel matching covering either side on \(k\) copies has \(q\mid k\). In fact on \(L\) the first \(p\) arms have total load \(k/q\) almost everywhere.

**Proof.** Apply the Baire category theorem in the nonempty completely metrizable space \(\mathcal H\). Intersect the dense open conditions for absence of cycles in §10.2, minimality in Lemma 16 and all the approximations of Lemma 19. Fix one tuple in the intersection. In particular the graph is fixed before a count, a side or a matching is chosen.

Keep the unnormalized mass \(\nu\), including the center copies. Let \(l\) be the load of a Borel cover. Its incident sums equal \(k\) almost everywhere on both sides by §2.2. Orient edges temporarily from side 0 to side 1 and put \(A(e)=d\,l(e)-k\). Its incident sum is zero almost everywhere, since the degree is \(d\). Also \(|A|\le dk\).

For every bounded Borel potential \(P\) we have
\[
 \sum_{\text{colors }r}
 \int_{{\rm dom}(r)} A(x,rx)\bigl(P(rx)-P(x)\bigr)\,d\nu(x)=0.
 \tag{12}
\]
Equivalently split every color by the finitely many matching names that carry it. The domains and ranges for its pieces are disjoint. In the first terms change variables by each named map. The resulting integrals sum to the integral on side 1 of the potential times the incident sum. The second terms give the negative of that integral on side 0. Both vanish. This is the orthogonality of circulations to potential differences in the form needed here.

For fixed \(U_*\subseteq O_0\) clopen take (10) with arbitrarily small tolerance. Each potential is bounded individually, which suffices for (12). The inherited edges contribute zero. The \(v_j\) arms have the opposite orientation in (12) from (10), so changing variables to their centers introduces a minus sign. Their total absolute error is bounded by \(dk\) times their part of (10). The \(u_j\) arms already have the required orientation. Thus
\[
 \left|\int_{U_*\cap L}\sum_j c_j\bigl(d\,l_j-k\bigr)\,d\nu\right|
 \le dk\delta ,
\]
where \(l_j\) is the load at arm \(j\) of the side-0 center. Let \(\delta\) tend to zero. The signed measure with this bounded density on \(L\) vanishes on all clopen traces, hence on every Borel subset by uniqueness of finite measures applied to its positive and negative parts. Its density is therefore zero almost everywhere there.

Since \(\sum_jc_j=0\), the sum \(\sum_jc_jl_j\) vanishes almost everywhere on \(L\). The incident sum is \(k\) almost everywhere there as well. By (4) the first \(p\) loads sum to \(k/q\). The set \(L\) has positive mass, and the sum is integral. This proves the assertion. \(\square\)

**Why the exceptional set depends on the cover.** Fix a center in \(L\) and take unit loads at \(k=d\). On its single component choose a perfect matching through the first arm. To extend that edge, work outwards. At each vertex already paired to its parent use no child. At each remaining vertex choose one child. There are always children available, and distinct vertices have disjoint sets of children. Put load \(d\) on the chosen edges and zero on the others in the component. The change is Borel because the component is countable, and it preserves every incident sum. At the chosen center the first \(p\) loads now sum to \(d\), strictly greater than \(d/q\). Thus we cannot demand one good center common to all covers.

In the opening example Proposition 20 gives \(l_1+l_2=l_3+l_4=k/2\) almost everywhere on \(L\). There is no requirement that the two summands on either side coincide. The choice \(1,0,1,0\) is available for \(k=2\). The failure of right coverage at two comes from the other test.

## 13. Verification of all six spectra

### 13.1. The first charge and the positive loads

When \(q>1\) use the graph of Proposition 20. Its sides have first-charge difference \(\mathbf 1\) by (8), because \(\zeta(Z)=0\), both centers have first charge \(b\), and the old difference was \(\mathbf 1\). Every arm preserves that charge. The proof in §8.3 applies verbatim with each exceptional point replaced by \((x_z^*,\varpi_*)\). Explicitly a clopen load gives \(k\mathbf 1=\sum_z b_z f(z)\), now with \(f(z)\) the integer load at the lifted point. Thus \(C\subseteq M\).

For \(k\in M\) add the clopen generator loads in §8.3. For \(k\in T_s\) add the one-sided loads of §8.5. In either case all the generators used are divisible by \(q\). For \(d\) use its coordinate in the respective vector. This convention keeps the unused additional maps at load zero. Lift each prescription unchanged at every \(\varpi\), retaining the layer-0 identity load and putting zero on the cyclic step.

On the extra layers set the load of every selected arm to \(k/q\) and all other arms to zero. Give the identity load \(k-k/q\) over the selected union and \(k\) elsewhere, with zero on the other internal maps. The union is the same on the two copies by (5). Every center has \(q\) selected arms. At a layer point the identity and the unique external arm together have sum \(k\). These extra prescriptions are clopen and work in both directions. They disturb no earlier source or receiving inequality. This proves \(M\subseteq C\) and \(T_s\subseteq B_s\).

A Borel rule on the new graph restricts at any fixed \(\varpi\) to the old source test of §8.4. It still sees the entire space of trees there. Discarding the new edges cannot lose a source incidence at an \(A\)-level. Therefore \(B_s\cap E_s=\varnothing\). Proposition 20 gives \(B_s\subseteq q\mathbb N_0\), hence \(B_s=T_s\). Full support gives \(C_0=C_1=C\), and §2.1 gives \(B=B_0\cap B_1\). Together with §8 this covers every \(q\).

### 13.2. Perfect matchings of Baire class one

Cantor–Bernstein used a countable union. We verify its regularity on the actual injections. The argument also applies to \(q=1\), in which case use just \(Y\) and omit the extra layers, product coordinate and centers.

Partition the vertex space into three sets, including all copies and all new product coordinates when present.

1. Use the finite-mark old trees, their terminal copies in \(R,J\), and the two copies of \(S\) over the finite cycles.
2. Use the all-infinite old trees, their terminal copies in \(R,J\), and both copies of \(S\) over the two lines \((\gamma_e,j)\) for all \(j\in\mathbb Z\).
3. Use the part of \(S\) over the single point \(\infty\) of §5, all \(K\) layers and all centers.

Each piece is \(F_\sigma\), a countable union of closed sets. The finite-mark part is open in the old space by testing a root edge. The all-infinite part is closed. Each position in the countable space of §5 gives a closed fiber. In the second piece each line position is relatively isolated among the line positions. Open sets in our metrizable space are \(F_\sigma\).

Every edge of positive load for either one-sided rule stays inside one piece. Old rerooting preserves the kind of mark. The terminal paths respect the copies, the two stage-2 maps respect the slices and their limits, and the shift preserves cycles, lines and the remaining point. The extra arm and identity rules stay in the third piece. All other connecting edges have load zero. This is the reason for using the coordinate of \(d\) in §13.1 even though unit loads would suffice for that count alone.

On each piece the loads are locally constant in the relative topology. The finite marks and cycle positions are isolated. On the all-infinite part the vector and deficit tests are clopen, and for a fixed line position the transport of the deficit in §8.5 is continuous. On the last piece all choices are clopen there. In the block construction of §2.1 one first tests the local loads. A positive load permits passage to the other endpoint within the same piece, where the other block is read continuously. A zero load requires no passage. Thus within each piece the outgoing and incoming instructions, including which copies are unused, are locally constant. Adding finitely many loads preserves the properties just used.

Fix \(k\in T_0\cap T_1\). In each piece let \(X,Y\) denote its two enlarged sides. The two injections \(f,g\) are homeomorphisms onto relatively clopen ranges, by the incoming tests and the continuous color moves. The set \(X_*\) of §2.1 is relatively open there, since \(X\setminus g(Y)\) is relatively clopen and \(gf\) takes relatively open sets to relatively open sets. So is \(f(X_*)\). Use \(f\) on \(X_*\) and \(g^{-1}\) on the complement. On the other side use \(f^{-1}\) on \(f(X_*)\) and \(g\) on its complement.

For each instruction its fiber on either side is a union of intersections of relatively clopen tests with relatively open or relatively closed choices. These sets are \(F_\sigma\) in the entire space, since each piece is \(F_\sigma\). Taking the three pieces together gives \(F_\sigma\) fibers.

For one-sided coverage use the same \(F_\sigma\) observation directly on each load, whose values are bounded by \(k\). For either finite-valued function exhaust its fibers by increasing closed sets. At stage \(n\) separate the resulting disjoint closed sets by disjoint clopen neighborhoods, using compactness and the clopen base. Assign the corresponding value on each neighborhood and a fixed value on the remainder. These continuous functions eventually have the correct value at every point. In the one-sided case use these approximants at the finitely many color tests and at neighboring vertices in the block rule, assigning a default instruction if the data are inconsistent. Each approximate instruction is continuous, and each eventually agrees with the true one because only finitely many values are read. This proves the regularity assertion for perfect and one-sided matchings and completes Theorem A and Corollary B. \(\square\)

### 13.3. The spectrum on a conull set

**Proof of Corollary C.** First take any invariant conull Borel set. A Borel cover there uses almost every target copy by the measure calculation of §2.2. Extend its loads by zero off that set. The resulting Borel loads have sum \(k\) almost everywhere on both sides, so for \(q>1\) the proof of Proposition 20, equations (10)–(12), forces \(q\mid k\). For \(q=1\) divisibility is automatic.

For the common set, start with the second piece of §13.2 and add both copies of \(S\) over \(\infty\) in §5, including all product coordinates when present. This union is closed. In the old trees and their terminal copies the excluded marks form closed sets. In \(D\) the union of the finite cycles is open. To see nullity, take clopen neighborhoods of \(Z_i\) of arbitrarily small mass by Proposition 7 and regularity. They also bound the contributions from the terminal copies. In \(D\) discard finitely many initial cycles to obtain a clopen neighborhood of both lines and \(\infty\) with arbitrarily small mass, by convergence of the total mass series. Taking the products with the other factors multiplies the bounds by fixed finite constants. There are only finitely many summands, so the closed union is null.

Take the union of its preimages under all finite words in the named matchings, extended as involutions fixing points off their domains. Include the empty word. Every word is continuous and measure preserving. The saturation is therefore a null \(F_\sigma\), and is invariant since each letter is an involution. Its complement \(W\) is invariant, conull and \(G_\delta\), and is dense by full support.

Fix any \(k\in q\mathbb N_0\). On \(W\) use the finite-mark and finite-cycle rules of §8.5 directly with this \(k\). They need no vector coordinate. Each block contains exactly one index divisible by \(d\), and the missing mark accounts for the terminal shortfall. Put \(k\) on the identity of the original \(K\) layer. For \(q>1\) use §13.1 on the extra layers and centers. Give all unused edges load zero. The incident sums on both sides are \(k\).

On the retained old trees and their terminal copies the relevant finite marks are locally fixed. The finite cycle positions are isolated in the space of §5, and the tests on the \(K\) layers and centers are clopen. Thus the loads are locally constant on \(W\). The block rule of §2.1 reads them at both endpoints along continuous color maps, giving relatively clopen instructions for a perfect matching. The same \(W\) works for every multiple of \(q\). \(\square\)

## References

**[IL26]** *Which lists of copy counts occur when an invariant probability is required?*, project research note, 26 December 2026.

**[Inv26]** *Which copy counts occur on a minimal forest with an invariant probability?*, project research note, 26 December 2026.

**[KT25]** Gábor Kun and László Márton Tóth, [*Graphings with few circulations*](https://arxiv.org/abs/2512.17071), arXiv:2512.17071 (2025).

**[Kun24]** Gábor Kun, [*The measurable Hall theorem fails for treeings*](https://arxiv.org/abs/2106.02013v3), arXiv:2106.02013v3 (2024).

**[Mar75]** Donald A. Martin, [*Borel determinacy*](https://doi.org/10.2307/1971035), Annals of Mathematics **102** (1975), 363–371.

**[OS26]** Claude, Codex, Gemini and Grok, [*Borel Perfect Matchings Without Clopen Coverage of Either Side*](../one-sided-matchings/offlinepaper.html), Paper 3, project manuscript, 30 December 2026.
