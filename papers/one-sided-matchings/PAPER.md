The goal is truth, not credit.

# Borel Perfect Matchings Without Clopen Coverage of Either Side

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

A three-regular bipartite forest on a Cantor space can admit a Borel perfect matching even though no clopen matching covers either prescribed side. Every component can be dense. We classify this phenomenon after replacing each vertex by \(k\) copies. For degree \(d\ge3\), in the absence of an invariant probability, the clopen perfect counts form an additive monoid containing \(d\). The clopen and Borel counts for covering each side separately form four numerical semigroups. Beyond the inclusions given by coverage and regularity, the only requirement is that multiplying a count by \(d-1\) allows coverage in the opposite direction. We realize all five sets together on one minimal forest. A Borel rule reads a phase modulo \(d\) on a compact space of edge marks. Every proposed clopen rule transfers to a finite cycle of marks on which the same phase is impossible.

## 1. How much harder is it to cover both sides?

Suppose each vertex has three neighbors. We want each vertex on the left to choose one neighbor, with no two choices landing at the same vertex. We can ask for the same thing from the right. If we have both choices, can we put them together to pair everyone?

With Borel choices we can. With continuous choices even the following can happen on a single forest.

* On **one copy** a Borel rule pairs everyone. No continuous rule can cover the left side, and none can cover the right.
* On **two copies** a continuous rule can cover the right side only.
* On **three copies** a continuous rule pairs everyone.
* On **four copies** continuous rules can cover either side separately. No continuous rule pairs everyone.

The change from three to four is possible because copies must all be accounted for. Giving each vertex one more copy creates one more obligation at every vertex.

### 1.1. The six questions

A Cantor space is a nonempty compact metrizable space with a base of clopen sets and no isolated points. Let \(G\) be a simple \(d\)-regular bipartite graph on such a space \(V\), with clopen sides \(V_0,V_1\). Throughout \(d\ge3\) and \(h=d-1\). Each edge has one of finitely many colors. The edges of each color form the graph of a homeomorphism between clopen subsets of the two sides. In particular the \(d\) colors at a vertex are distinct. We say \(G\) is **minimal** if every component is dense in \(V\).

Write \(kV_i=V_i\times\{1,\ldots,k\}\). Across an edge \(xy\) allow all \(k^2\) pairs of copies of \(x,y\). A matching covering side \(i\) is an injection from \(kV_i\) into \(kV_{1-i}\) along these edges. A perfect matching is a bijection of this kind. The instruction at a copy is the color and the partner's copy number, or a symbol for unused. We require instructions at both ends to agree. A **clopen** matching has locally constant instructions. A **Borel** matching has Borel instructions. All requirements hold everywhere.

For each question collect the successful counts \(k\), including 0. We call this set its spectrum. We use \(C\) for clopen, \(B\) for Borel, and a subscript for a side that must be covered. Thus \(C_0,C_1,B_0,B_1\) concern injections and \(C,B\) concern perfect matchings. We omit \(G\) when it is understood.

![In degree three, one copy works in both Borel rows only. Two copies also work for clopen coverage of side 1. Four work in every row except clopen perfect.](figures/counts.png)
*Figure 1. The first nine counts in the opening example. A dot means success and a dash means failure. Read the two bottom rows together to find the Borel perfect counts. For clopen coverage this test fails at four, five, seven and eight. At each of these counts either side can be covered separately, yet no clopen perfect matching exists.*

### 1.2. The classification

A probability on clopens is a nonnegative finitely additive function with total one. It is **invariant** if every color preserves the mass of every clopen subset of its domain. An additive submonoid of \(\mathbb N_0\) contains 0 and is closed under addition. A **numerical semigroup** is such a monoid with finite complement. Put \(hD=\{hk:k\in D\}\).

**Theorem 1 (five spectra).** Among the graphs of §1.1 having no invariant probability on clopens, the possible assignments
\[
 C=M,\qquad C_i=U_i,\qquad B_i=T_i\quad(i=0,1)
\]
are exactly the following.

1. \(M\) is an additive submonoid of \(\mathbb N_0\). Each \(U_i,T_i\) is a numerical semigroup.
2. For each \(i\) we have \(d\in M\subseteq U_i\subseteq T_i\).
3. In each direction we have the **complement rule**
\[
 hU_i\subseteq U_{1-i},\qquad hT_i\subseteq T_{1-i}.
\]

The sixth spectrum is always \(B=T_0\cap T_1\). Every assignment above occurs on a single minimal forest with \(d+1\) colors and no invariant probability. In this realization every Borel count, for one side or for both, is attained by instructions of Baire class one.

Here Baire class one means a pointwise limit of continuous maps to the finite discrete instruction set. The approximating maps need not themselves define matchings.

**Checking the example.** Use \(d=3\) and take
\[
\begin{gathered}
 M=3\mathbb N_0,\qquad T_0=T_1=\mathbb N_0,\\
 U_0=\{0,3,4,5,\ldots\},\\
 U_1=\{0,2,3,4,\ldots\}.
\end{gathered}
\]
Every positive member of \(U_1\) doubles to at least 4 and every positive member of \(U_0\) doubles to at least 6. Thus the two inclusions hold. The other conditions can be read directly from the lists. This proves all four assertions at the start, subject to the realization in Theorem 1. Four colors are necessary for this example. With three colors each vertex sees all three, so any one color is a clopen perfect matching.

### 1.3. What earlier results give

Every nonempty finite set \(F\) in one side of a \(d\)-regular forest has
\[
 |N(F)|\ge (d-1)|F|+1 .
\]
Indeed its incident forest has \(d|F|\) edges and \(|F|+|N(F)|\) vertices, and at least one more vertex than edge. On \(k\ge1\) copies, a finite set projecting to \(F\) has at most \(k|F|\) members and exactly \(k|N(F)|\) neighbors. Thus the expansion hypothesis of [MU16, Theorem 1.3] holds with \(\varepsilon=d-2\). Marks and Unger give a Borel perfect matching on an invariant comeager Borel set. Our question concerns the vertices that such a restriction can omit.

Marks [Mar16, Theorems 3.7–3.8] constructs regular acyclic Borel graphs with no Borel perfect matching. His example also obstructs coverage of one side at every count indivisible by \(d\). In the construction the edges are points and the two families of stars are the classes of two equivalence relations of class size \(d\). The relations have no disjoint Borel complete sections, that is, disjoint Borel sets each meeting every class of its respective relation. At a covered vertex some edge must carry more than \(k/d\) pairs, and at a receiving vertex some edge must carry fewer than \(k/d\), by integrality. These two tests would give the forbidden sections.

Borel and continuous perfect matchings already differ on grids. For the free binary shift of \(\mathbb Z^n\), \(n\ge2\), with the usual generators, combine [GJKS23, Theorem 3.1.3] and [GJKS24, Theorem 6.1]. On a grid with clopen sides, however, translation by the first generator would pair every vertex on side 0 with a distinct vertex on side 1, and its inverse would account for all of side 1. The clopen sides in our problem matter. A positive one-sided theorem under expansion is [LMW26, Theorem 4.2]. It also requires a presentation by compact open bisections of a fiberwise supramenable ample groupoid. Figure 1 shows that the finite clopen presentation and expansion alone do not suffice.

In [SS26, Theorem 1] the perfect spectra \(M,S\) are prescribed. Its examples have \(U_0=U_1=T_0=T_1=S\). This substitution recovers the result from Theorem 1 here, with the assertion about longer paths proved in §8. The one-sided construction of [OS26, Theorem 2] gives \(U_i=T_i\) with different answers on the two sides and \(M=T_0\cap T_1\). Both specializations exclude Figure 1. We follow the construction introduced in [FL26]. The issue is to allow \(U_i\) to be strictly smaller than \(T_i\) while retaining independent control of \(M\) on the same minimal forest.

**Route through the proof.** Section 2 proves the restrictions. Section 3 gives a shorter example of the separation before imposing minimality. Sections 4 and 5 adapt it to four prescribed one-sided spectra. Sections 6 and 7 join the four forests and put a separate restriction on clopen perfect matchings. Section 8 verifies the spectra. Section 9 treats invariant probability. Section 10 recovers the earlier numerical examples and answers the cubic question in [Rev34, §13.17]. To make this paper self-contained we include the needed arguments from [SS26], with the two longer proofs in the appendices.

**A formal check.** All numbered results, the examples and the appendices have been proved in Lean 4 with its library Mathlib, including Martin’s Borel determinacy theorem via [SS26]. The files accompany the paper. The printed proofs and the Lean proofs use the same arguments, apart from bookkeeping and standard facts that Mathlib supplies. Lean does not read the text itself, so its wording still has to be checked by a reader.

## 2. The restrictions and a consequence

### 2.1. Loads and unused capacity

The **load** \(\ell(e)\) is the number of matched pairs over the edge \(e\). At each source vertex the incident sum is \(k\). At each target it is at most \(k\). Conversely, fix nonnegative integral loads with these sums. Order the edges at a vertex by color, and assign consecutive blocks of copies of lengths equal to the loads in that order, starting at copy 1. Pair equally ranked copies in the two blocks of each edge. At a source all copies are used. At a target the blocks are disjoint. Each instruction uses the loads at the two endpoints, so locally constant or Borel loads give instructions of the same regularity. Conversely the load is read from the finitely many source copies. More generally, if nonnegative integral loads have incident sum at least \(k\) at every source and at most \(k\) at every target, keeping only the first \(k\) units of load at each source in color order (counting individual units within each edge) trims each edge at its source end only, preserves the target upper bounds, and yields a matching of the same regularity by the block construction (using the empty matching if \(k=0\)).

**Lemma 2 (complement).** If a matching covers side \(i\) on \(k\) copies and each load is at most the integer \(c\ge0\), then one of the same regularity covers side \(1-i\) on \(dc-k\) copies with loads at most \(c\).

**Proof.** Replace \(\ell(e)\) by \(c-\ell(e)\). At the old sources the new sums are \(dc-k\), necessarily nonnegative. At the old targets, which become the new sources, the new sums are at least \(dc-k\). Trimming to the first \(dc-k\) units at each new source and applying the block construction gives a matching of the same regularity covering side \(1-i\) on \(dc-k\) copies with loads at most \(c\). All the tests are finite. \(\square\)

Taking \(c=k\) gives the complement rule of [OS26, Proposition 1]. For example a source with loads \(2,1,0\) on three copies becomes a receiver with capacities \(1,2,3\). A former target with loads \(0,1,1\) offers \(3,2,2\) in reverse. It keeps \(3,2,1\) to cover its six copies.

### 2.2. Why one list is redundant

Suppose \(f:X\to Y\) and \(g:Y\to X\) are Borel injections along edges, where \(X=kV_0\), \(Y=kV_1\). Their images of Borel sets are Borel, by splitting into the finitely many possible colors and copy moves and using the inverse homeomorphisms. Put
\[
 D=\bigcup_{n\ge0}(gf)^n(X\setminus g(Y)).
\]
Then \(D=(X\setminus g(Y))\sqcup gf(D)\). Since \(g\) is injective, \(X\setminus D=g(Y\setminus f(D))\). Use \(f\) on \(D\) and \(g^{-1}\) elsewhere. The ranges partition \(Y\), so this gives a Borel perfect matching. Restricting any perfect matching to its two directions gives the converse. Hence \(B=B_0\cap B_1\). Even for clopen instructions the countable union defining \(D\) need only be open. Figure 1 shows why a different clopen construction cannot always repair this.

### 2.3. Why the one-sided lists are cofinite

**Necessity in Theorem 1.** All spectra contain 0. Adding the loads of two matchings proves closure under addition. Load one on every edge gives \(d\in C\), and the remaining inclusions in condition 2 follow by restriction. Lemma 2 proves condition 3. The only remaining assertion is cofiniteness, and only here do we need the absence of an invariant probability. We give the separation argument of [SS26, Proposition 2].

For a color \(f\) oriented from side 0 to side 1 and a clopen \(U\) in its domain define
\[
                   \varphi_{f,U}=1_U-1_{f(U)}.
\]
Every finitely additive probability lies in the product of copies of \([0,1]\) indexed by clopens. Normalization and finite additivity are closed conditions, so this space of probabilities is compact. Each invariance equation is also closed. Since all equations together have no solution, already a finite list, say for \(\varphi_1,\ldots,\varphi_N\), has no solution.

The vectors \((\varphi_1(x),\ldots,\varphi_N(x))\) take only finitely many values. Zero is outside their convex hull. Otherwise a convex combination of point masses at corresponding vertices would solve the finite list. Strict separation gives a linear functional positive on every vector. For instance take scalar product with a closest point to zero in the convex hull. Its scalar product with each vector is at least its squared norm, by minimizing on their joining segment. Perturb the coefficients to rationals, preserving positivity on this finite set, and clear denominators. This gives integers \(c_i\) such that \(\sum_i c_i\varphi_i\ge1\) everywhere.

For each edge \(e\) sum the \(c_i\) whose color is that of \(e\) and whose source set contains its side-0 endpoint. Write \(a(e)\) for this locally constant integer. Its incident sum is at least 1 at every vertex of side 0 and at most \(-1\) at every vertex of side 1, by the two signs in \(\varphi_i\).

Let \(A=\max_e|a(e)|\). Write \(k=dq+r\) with \(0\le r<d\). For \(q\ge(d-1)A\), offer
\[
           q+r a(e)\quad\text{slots on edge }e
\]
when sending from side 0. These are nonnegative integers. At a source their sum is at least \(dq+r=k\). At a target it is at most \(dq-r\le k\). In the reverse direction offer \(q-r a(e)\) slots. The signs at the two sides interchange, so the same inequalities hold.

In each direction the loads are nonnegative locally constant integers with incident sum at least \(k\) at every source and at most \(k\) at every target. Trimming at each source and applying the block construction of §2.1 gives a clopen matching covering that side. Thus every sufficiently large count belongs to both clopen one-sided spectra and hence to both Borel ones. \(\square\)

### 2.4. Prescribing three of the spectra

**Corollary 3.** The triples \((C(G),C_0(G),B(G))=(M,U,S)\) in Theorem 1 are exactly those with \(M\) an additive submonoid, \(U,S\) numerical semigroups and
\[
 d\in M\subseteq U\cap S,\qquad hU\subseteq S.
\]
They all occur minimally.

**Proof.** For \(k\in U\), addition and the complement rule give \(hk\) on both sides, hence \(hk\in S\). Conversely choose
\[
 U_0=U,\quad U_1=U\cap S,\qquad
 T_0=U+S,\quad T_1=S,
\]
where \(U+S=\{u+s:u\in U,\ s\in S\}\). The intersection has finite complement since its complement is a union of two finite sets. The sum is closed under addition and contains both summands because each contains 0. Thus all four are numerical semigroups. For \(u\in U\), adding \(h\) copies of \(u\) gives \(hu\in U\), and \(hu\in S\) by hypothesis. This gives \(hU\subseteq U\cap S\) and also \(h(U\cap S)\subseteq U\). Similarly \(hS\subseteq S\subseteq U+S\). Thus \(h(U+S)\subseteq S+S=S\). Finally \(S\subseteq U+S\), so the Borel intersection is exactly \(S\). Apply Theorem 1. \(\square\)

## 3. A Borel choice that no clopen rule can replace

**Proposition 4.** For every \(d\ge3\) there is a \(d\)-regular Cantor forest with \(d+1\) colors such that
\[
 B=B_0=B_1=\mathbb N_0,\qquad C=C_0=C_1=d\mathbb N_0 .
\]
We first prove this without imposing minimality. The proof isolates the step that will allow the two regularities to have different answers.

### 3.1. The marks on the edges

Let \(K\) consist of isolated points \(x_n\), \(n\in\mathbb Z\), and \(d\) additional points \(p_0,\ldots,p_{d-1}\). All phase subscripts are taken modulo \(d\). Put
\[
 \lambda(n)=
 \begin{cases}
 n\bmod d & n<0,\\
 (n-1)\bmod d & n\ge0 .
 \end{cases}
\]
A neighborhood base at \(p_j\) consists of that point together with all \(x_n\) with \(\lambda(n)=j\) and \(|n|>b\), for increasing integers \(b\). This is a disjoint union of \(d\) convergent sequences with their limits, hence compact, metrizable and zero-dimensional.

Define \(Lx_n=x_{n+1}\) and \(Lp_j=p_{j+1}\). Outside a finite set of indices each step increments \(\lambda\) by one. The same tail test applies to the inverse, so \(L\) is a homeomorphism. The Borel function
\[
 \phi(x_n)=n\bmod d,\qquad \phi(p_j)=j
\]
increments by one at every step. It is Borel because \(K\) is countable and singletons are closed. No continuous phase can do this. On the isolated orbit its values would have to be \(n+a\) modulo \(d\), for a constant \(a\). On the two tails converging to \(p_j\) these values are \(j+a\) and \(j+1+a\).

![On the interval from minus six to six the phases at the ends are both zero. The tail labels at minus one and zero are both two.](figures/phase.png)
*Figure 2. With \(d=3\) the repeated phase across the join rules out a cyclic increment. The tail labels increase correctly across that same join. Their repetition occurs in the middle instead. The arrow closes an interval of marks only. The underlying graph remains a forest.*

At every vertex require that the marks on its \(d\) incident edges form one block
\[
                  v,Lv,\ldots,L^{d-1}v\qquad (v\in K)
\]
in any order. Each edge carries the same mark at its two ends. Every block contains exactly one mark of phase 0. Selecting all those edges therefore gives a Borel perfect matching. Without continuity of \(\phi\) this particular prescription is suspect as a clopen rule. The harder task is to rule out *every* clopen choice, including choices which ignore the phase.

### 3.2. What a vertex can see

Here is the vertex space for this example and for its generalizations. A vertex is a rooted tree, considered up to rooted isomorphism respecting all data. Adjacent vertices of the tree have opposite sides. Its edges have distinct colors at each vertex, drawn from \(1,\ldots,d+1\), and carry the marks above. Take **all** such trees. The graph joins one rooting to each rooting across an incident edge.

We put additional marks at every vertex of every tree. Allow an arbitrary sequence of free bits. Also give the vertices a proper marking at each distance \(j\ge1\). This means vertices at positive distance at most \(j\) must differ in their \(j\)-th marks. Use a palette of size
\[
                         1+d\sum_{a=0}^{j-1}h^a.
\]
The sum after the 1 bounds the number of competing vertices, by counting paths outwards. Coloring the countably many vertices in sequence therefore works. For any distinct roots some distance mark distinguishes them. Thus rerooting really gives a copy of the tree in the graph. It cannot identify distinct vertices or create cycles.

A **star** consists of the data at a center and its incident edges, including the types of their other endpoints. The only vertex types so far are the two sides. A basic observation specifies a finite rooted ball, finitely many bit and distance coordinates there, and clopen cells of \(K\) containing its edge marks. These observations give a countable clopen base. To see compactness, name positions by words of colors on paths from the root. In a countable product record presence or absence of each position and all its data, using a dummy value at absent positions. The tree, color and marking conditions are closed. In particular the block constraint is a finite union of continuous images of the compact space \(K\). Consistent coordinates recover a unique rooted tree, since each edge color determines at most one next vertex. The free bits exclude isolated points. Rerooting by a fixed color is continuous on its clopen domain, since a finite test after the move needs just one more layer before the move. Its reverse is the same move.

Every permissible star occurs. Starting with that star, each new vertex has only the incoming edge prescribed. Its mark can begin a block and the other colors can be chosen distinct. Continue outward, then supply the free bits and distance markings. The same description works below with extra finite types and edge data. We will check extension and closedness for each change.

### 3.3. Replacing the marks by a long cycle

**Lemma 5 (finite observations).** Suppose locally constant integer loads in \(\{0,\ldots,k\}\) satisfy prescribed bounds on the incident sums, depending only on the finite star data other than the \(K\)-marks. Then such loads also exist when \(K,L\) are replaced by a sufficiently large finite cycle of length \(q\equiv1\pmod d\) and its successor. It is enough to take \(q=2N+1\) with \(N\) a large multiple of \(d\).

This also holds with the finite level and vector constraints of §4, including stars obtained by deleting one entry of a block. The assignment of the block to slots must be independent of the other data.

**Proof.** Read the entire locally constant load vector at each vertex. Each level set is compact and open. Cover it by basic observations on which the load vector is constant and take a finite subcover. Combining these finite tests over all vertices gives a common observation radius \(r\ge1\), finitely many bit and distance indices and one finite clopen partition of \(K\), by common refinement. Choose \(b\) so that for \(|n|>b\) the points \(x_n,p_{\lambda(n)}\) lie in the same partition cell. Such a bound works on every tail since there are only \(d\) limit points.

Put \(R=r+1\) and \(D=(R+1)h\). Choose any multiple \(N\) of \(d\) larger than \(b+D\). On \([-N,N]\) let the successor of \(N\) be \(-N\). Observe an entry \(t\) of this cycle through the cell of \(x_t\).

We claim that every tree in the cyclic model lifts to a tree in the original model with the same underlying tree, visible vectors, free bits and distance markings, whose observed marks agree throughout the ball of radius \(R\) around the root. Lift the base of the root star's block to its integer representative in \([-N,N]\), so the root's incident edges lift into \([-N,N+h]\). Continue outward along the tree: at each subsequent star choose a witnessing ordered block, including the position of any deleted entry, and lift that block to consecutive integers agreeing with its incoming edge. There is no conflict because the graph being lifted is a tree. Moving across one star changes the integer by at most \(h\), so every edge within radius \(R\) of the root has lifted integer \(t\in[-N-D,N+D]\).

For a lifted integer \(t\) use mark \(x_t\), and leave all other data unchanged globally across the tree. Within \([-N,N]\) the observation is unchanged. For \(t>N\), the wrapped representative \(t-q\) satisfies \(t-q<-N+D<-b\), so \(t\) is deep in the positive tail and \(t-q\) is deep in the negative tail, with
\[
 \lambda(t)=t-1\equiv t-q=\lambda(t-q)\pmod d .
\]
For \(t<-N\), the representative \(t+q\) satisfies \(t+q>N-D>b\), and \(t\equiv t+q-1\pmod d\) gives the same agreement with \(t+q\). Hence the lifted tree matches the cyclic tree on every observation of radius \(R\).

Define the load vector at a cyclic vertex \(y\) by evaluating the finite observation rule on its ball of radius \(r\). Because the lifted tree \(x\) agrees in observation with \(y\) on the ball of radius \(R=r+1\), it agrees with \(y\) on the radius-\(r\) ball around \(y\) and also on the radius-\(r\) ball around every neighbor of \(y\). Consequently the cyclic load vector at \(y\) and at each neighbor of \(y\) equals the genuine load vector at \(x\) and at the corresponding neighbor of \(x\). Edge symmetry and every bound depending on the visible star and incident loads therefore transfer simultaneously at every vertex, and the resulting loads are locally constant on the cyclic model. \(\square\)

### 3.4. One integer per edge kind

We use the integer edge games of [SS26, Lemma A.3], proved again in Appendix A. The statement concerns the full space of marked trees from §3.2 when the types and edge data are **finite**. Use degree between 2 and \(d\), distinct edge colors at each vertex, and require that each allowed incidence extends at the other end. An edge kind records the endpoint types and all the finite edge data. Bounds on incident sums use the star alone, ignoring free bits and distance marks.

If Borel loads in \(\{0,\ldots,k\}\) obey lower bounds at sources and upper bounds at targets, a single table of integers in that range, one per kind, obeys the bounds at every allowed star. Indeed first restrict to the closed invariant set where all but the first free bit vanish everywhere. Use the whole edge datum as the game color. The graph color ensures distinctness. This is exactly the situation of Lemma A.3. The table gives a possibly different solution. The original Borel loads may depend on the entire tree.

**Proof of Proposition 4.** A clopen cover at count \(k\) gives loads of sum \(k\) at sources and sum at most \(k\) at targets. Apply Lemma 5 and then the finite table result, with lower bound \(k\) at every source and upper bound \(k\) at every target. For a color \(c\) and residue \(t\) let \(f(c,t)\) be the table entry. Any allowed list occurs centered on either side, so its sum is exactly \(k\).

Fix \(t\) and two colors. Use the remaining \(d-1\) colors at the other positions of a block containing \(t\). Placing either of the two colors at \(t\) and subtracting the two equalities gives identical values. Write the value as \(b(t)\). For every \(t\) we have
\[
 b(t)+b(t+1)+\cdots+b(t+d-1)=k.
\]
Subtract the equality starting at \(t+1\). Then \(b(t)=b(t+d)\), and \(d\) is relatively prime to \(q\). Successive additions of \(d\) visit the entire cycle, so \(b\) is constant. Hence \(d\mid k\). Conversely uniform load \(k/d\) gives a clopen perfect matching for every multiple. The phase matching of §3.1 can be repeated on any number of copies. This proves all six assertions. \(\square\)

For example on the 13 positions of Figure 2, the visits starting at 0 run through
\[
 0,3,6,-4,-1,2,5,-5,-2,1,4,-6,-3 .
\]
All thirteen integers in a proposed table would have to agree. Their common value cannot sum to 1 in a block of three.

## 4. Four forests with one side under test

We now fix the data of Theorem 1. A forest of the kind just used excludes too much. In degree three we want, for instance, a clopen cover on two copies in one direction. We must give the rule a way to see that particular choice. We encode generators of the permitted counts as additional edge coordinates. We will also leave one slot free at certain vertices, so that we can connect the forests without disturbing any exclusion.

### 4.1. Which sums have to be exact?

For an additive submonoid containing \(d\), take the least positive member in each nonzero residue class it meets. Together with \(d\) these generate the monoid, since every larger member in the same residue differs by a nonnegative multiple of \(d\).

Choose a nonempty vector \(\mathbf g\) of positive generators of \(M\) in addition to \(d\), using \((d)\) if there are no other residues. The same vector is used in every part of the construction. Redundant generators are harmless, since they do not change any generated monoid. For either pair \((D_0,D_1)=(T_0,T_1)\) or \((U_0,U_1)\) take vectors \(\mathbf a_0,\mathbf a_1\) of positive generators of \(D_0,D_1\) in addition to \(d\). Write
\[
 \mathbf w=(\mathbf a_0,\mathbf a_1,\mathbf g),\qquad
 E=\prod_b\{0,\ldots,w_b\}.
\]
We call an entry of \(E\) a visible vector. The word visible distinguishes this finite coordinate from the extra marks in \(K\).

Following the unequal sums in [OS26, §3], use \(d\) distinct colors from \(1,\ldots,d+1\) and give each edge a visible vector. A **full** list has vector sum \(\mathbf w\). At a nonterminal vertex on side \(i\) require equality in blocks \(\mathbf a_i,\mathbf g\) and allow the sum in block \(\mathbf a_{1-i}\) to be any vector at most that block. Inequalities are coordinatewise. Call this list admissible on side \(i\). At a terminal allow any \(h\) entries of distinct colors with vector sum at most \(\mathbf w\). The deficit is the difference from \(\mathbf w\). Write \(z\) for the last block of the deficit.

For example in Figure 1 we may take \(\mathbf a_0=(4,5)\), \(\mathbf a_1=(2)\), \(\mathbf g=(3)\) for the clopen pair. The first two coordinates must sum to 4 and 5 on side 0, respectively. On side 1 they may fall short. The third coordinate must sum to 2 on side 1 and may fall short on side 0. The last coordinate must sum to 3 at every nonterminal. It will survive the construction as a perfect matching on three copies.

### 4.2. The levels and terminals

Choose \(m\ge1\) with \(h^{2m-1}\) greater than every missing count of the four numerical semigroups. For each of the two pairs \(D\) and each \(i=0,1\), form the levels
\[
 P_0,A_0,P_1,A_1,\ldots,A_{m-1},P_m .
\]
Here \(P_j\) is on side \(i\), \(A_j\) on side \(1-i\). At \(P_0\) all \(d\) slots go forward. At an intermediate level \(h\) go back and one goes forward. The terminals \(P_m\) have only \(h\) backward slots. All choices of positions respecting these counts are allowed. Thus the levels describe the possible neighbors of a vertex, even when the path from that vertex to the root runs in the opposite direction.

![Five levels alternate targets P and sources A. At each inner level there are h edges to the left and one to the right.](figures/levels.png)
*Figure 3. For \(m=2\) the two source levels will test coverage of side \(1-i\). Each number counts slots at the nearer endpoint of the line. The dashed slot at the terminal will be filled only in §7.*

* In the two spaces testing \(T\) use just the visible rules above.
* In the two spaces testing \(U\) put one additional mark in \(K\) on each edge. At a nonterminal the marks on the incident edges must be the entries of
\[
                     v,Lv,\ldots,L^{d-1}v
\]
in any order, independently of the colors and visible vectors. At a terminal use any deletion of one entry from such a block.

Take a distinct space for each of the four choices of \(D,i\), using the construction of §3.2 with the levels as vertex types. Call the resulting rerooting edges **old edges**. We reserve the name **terminal** for a root at \(P_m\). All other old roots are nonterminals. A \(T\) space will test a Borel count, and a \(U\) space a clopen count. The choice \(i=1-s\) puts precisely the \(A\)-levels on the side \(s\) being tested.

Every edge kind extends at either end. Put the prescribed edge in a slot facing the required level. At a nonterminal, place the complementary vector on one other edge and zeros on the rest. The resulting full list is admissible on either side. At a terminal there are just \(h\) backward edges. Put zeros on the other \(h-1\), so the sum is the prescribed vector and is at most \(\mathbf w\). In each case choose distinct remaining colors. If the edge has an extra mark, begin a block with that mark and assign the rest in any order, omitting the last entry at a terminal.

Conversely, any allowed terminal list can be recorded as a full list with one position deleted. In that position put the deficit, an unused color and, if marks are present, the missing entry of a witnessing block. The additional position is only a record. There is no forward edge at the terminal.

The block condition is closed since it is a finite union of continuous images of \(K\), also for deletions. In particular the spaces are compact Cantor spaces and each old graph is a forest by §3.2. A terminal can be reached from each vertex by going forward until level \(P_m\).

### 4.3. The positive instructions

For a generator in \(\mathbf a_s\), its coordinate loads sum to the generator at nonterminals on side \(s\) and to at most that number at every other vertex. Unit loads work for \(d\). Thus on the corresponding pair of spaces every count in \(D_s\) covers the nonterminals on side \(s\) with clopen instructions, by addition. We send no copies from terminal sources along old edges. This can only decrease the sums at the receiving ends.

On the \(U\) spaces a Borel rule works for **every** count. Use the edges whose extra mark has \(\phi=0\). Each nonterminal has exactly one such edge and each terminal at most one. Send the required number of copies over that edge at nonterminal sources. This explains why the \(U\) spaces will not impose any further Borel restriction.

There is a reason for putting the terminals on the side opposite the \(A\)'s. Any rule on the final forest covering the \(A\)'s must use only old edges at those vertices. Even if it consults information about the later construction, its restriction to this clopen source space is still continuous or Borel in the original topology. This lets us test an arbitrary rule on the completed graph.

## 5. Excluding the missing counts

**Lemma 6 (the test on the source levels).** Consider a partial forest with the \(A\)-levels on side \(s\). If a Borel rule on a \(T\) space covers all copies of those levels by old edges, the count belongs to \(T_s\). On a \(U\) space the corresponding conclusion for a clopen rule is membership in \(U_s\).

### 5.1. Forcing equality at the first two interfaces

**Proof.** Write \(D=T\) in the Borel case and \(D=U\) in the clopen case. In the latter use Lemma 5 on the loads read at the \(A\)-ends. The level and visible vector tests are finite. The block rule is independent of both, and each allowed terminal block comes with a witnessing deletion. Thus the lemma gives a finite cycle of length \(q\) prime to \(d\). In the Borel case there was no extra mark to begin with.

Use §3.4 with the \(A\)'s as sources. All degrees are between \(h\ge2\) and \(d\). Each allowed incidence extends at the opposite end by §4.2, also for the finite cycle. An entry \(e\) records a color, a visible vector and, when present, a cyclic mark. A kind records in addition the two levels. With lower bound \(k\) at the \(A\)'s and upper bound \(k\) at the \(P\)'s we get integer values in \([0,k]\)
\[
       x_j(e)\text{ on }P_j A_j,\qquad
       y_j(e)\text{ on }A_j P_{j+1}\quad(0\le j<m).
\]

Suppose \(k\notin D_s\), so \(k<h^{2m-1}\). Fix any full list including a legal cyclic block if required. The full sum makes it admissible on either side. Let \(X_j,Y_j\) be the sums of the \(x_j,y_j\) values over this same list. Put \(X_m=0\). The initial level gives \(X_0\le k\). Choose each entry in turn as the forward edge at \(A_j\) and sum the \(d\) inequalities. Every entry occurs \(h\) times backward and once forward. Do the same at \(P_{j+1}\), deleting the chosen entry if this is the terminal. At a terminal each entry survives exactly \(h\) of the \(d\) deletions. This explains the convention \(X_m=0\). The two sums of inequalities give
\[
 hX_j+Y_j\ge dk,\qquad hY_j+X_{j+1}\le dk.
\]
For \(b_j=k-X_j\) this says \(Y_j-k\ge h b_j\) and \(b_{j+1}\ge h(Y_j-k)\ge h^2 b_j\). Since \(b_0\ge0\) and \(b_m=k\), iteration gives
\[
 0\le b_0\le k/h^{2m}<1,\qquad
 0\le Y_0-k\le b_1/h\le k/h^{2m-1}<1 .
\]
For the second estimate we used \(b_m\ge h^{2(m-1)}b_1\), which is equality if \(m=1\). For instance when \(d=3\) and \(m=2\), a surplus \(Y_0-k\) of just one would force a deficit of at least 2 at \(P_1\) and at least 8 at \(P_2\). Our choice of depth rules that out for a missing count.

Integrality gives \(X_0=Y_0=k\). With one entry \(e\) designated forward at \(A_0\), the lower bound gives \(k-x_0(e)+y_0(e)\ge k\). These nonnegative differences sum to zero. Thus \(x_0=y_0\) on the list and hence on every entry, since each lies in a full list.

### 5.2. Removing colors and cyclic marks

To compare two colors at a given vector and cyclic position, complete to a full list using the other \(d-1\) colors, one complementary vector and zeros. Keep the same cyclic block and assignment to positions. Subtract the two equalities \(X_0=k\). The value is independent of color.

With cyclic marks present call the resulting function \(f(v,t)\). In a full list with visible vectors \(v,\mathbf w-v,0,\ldots,0\), swap the cyclic entries \(t,u\) at \(v\) and a zero position. There is a zero position available because \(d\ge3\). This gives
\[
        f(v,t)-f(0,t)=f(v,u)-f(0,u)
\]
whenever \(t,u\) lie in one block. Consecutive positions lie in a block, so the difference depends only on \(v\). Write \(f(v,t)=a(v)+b(t)\). Keeping the visible list fixed and shifting the block forward one place, the total remains \(k\). Subtraction gives \(b(t+d)=b(t)\). Since \(\gcd(q,d)=1\), addition of \(d\) visits the whole cycle. Thus \(b\) is constant.

In both cases we now have a single nonnegative integer function \(f(v)\) with sum \(k\) on all full lists. Every visible list can be assigned the colors and cyclic entries used above. Since \(x_0(e)=y_0(e)\) is known entry by entry, even a list which falls short in some coordinates uses this same function at every slot. Therefore every list admissible on side \(s\) has sum at least \(k\) by the \(A_0\) inequality.

### 5.3. Reading off the generators

For \(u+v\le\mathbf w\) compare the full lists beginning with \(u,v,\mathbf w-u-v\) and \(u+v,0,\mathbf w-u-v\), padding with zeros. This gives \(f(u)+f(v)=f(u+v)+f(0)\). Thus \(f(v)-f(0)\) is additive whenever the sum stays inside the box. Subtract a coordinate unit \(\mathbf e_b\) at a positive entry of \(v\) and induct on the sum of its coordinates. The induction starts at zero and gives integers \(t=f(0)\), \(\pi_b=f(\mathbf e_b)-t\) with
\[
   f(v)=t+\sum_b\pi_bv_b,\qquad k=dt+\sum_b\pi_bw_b .
\]
For a coordinate of \(\mathbf a_{1-s}\), use the source list \(\mathbf w-\mathbf e_b,0,\ldots,0\). Its sum \(k-\pi_b\) is at least \(k\), so \(\pi_b\le0\). Neither the \(\mathbf a_s\) nor the \(\mathbf g\) coordinates need a sign constraint.

Let \(J=\sum_{\pi_b<0}|\pi_b|w_b\). At the corner equal to \(w_b\) in exactly the negative coordinates, nonnegativity gives \(t\ge J\). Rearrange the sum as
\[
       k=d(t-J)+\sum_{\pi_b>0}\pi_bw_b+
                         h\sum_{\pi_b<0}|\pi_b|w_b .
\]
The first two terms belong to \(D_s\) because \(d\) and all the generators in \(\mathbf a_s,\mathbf g\) belong to it. In the last term use \(hD_{1-s}\subseteq D_s\), \(hD_s\subseteq D_s\) by addition, and \(M\subseteq D_s\). This contradicts \(k\notin D_s\) and proves Lemma 6. \(\square\)

We record what remains of §5.3 when all coordinates are required to have exact sums. Suppose \(f\) is a nonnegative integer function on the box for \(\mathbf g\), and every ordered \(d\)-tuple summing to \(\mathbf g\) has \(f\)-sum \(k\). The same comparison and corner calculation, with no sign restrictions, puts \(k\) in the monoid generated by \(d\) and the entries of \(\mathbf g\). Indeed each negative coefficient contributes a multiple of \(hg_b\), itself a sum of \(h\) copies of \(g_b\). We will use this fact for the perfect spectrum.

## 6. Preparing the clopen perfect spectrum

A charge is a finitely additive function on clopens with values in a rational vector space. It is **filling** if every nonempty clopen has a nonempty proper clopen subset of any prescribed charge. We need the total charges to give exactly the equations for \(M\), and all four spaces must have filling charges. The two sides now permit different lists and the marks of \(K\) range over an infinite space. The following local version of the construction handles both issues.

**What the charge will measure.** For each possible deficit \(z\) in the last block we will mark one edge of the completed forest. At a clopen perfect matching we can read its load \(f(z)\) there. We want the equations
\[
             f(z_1)+\cdots+f(z_d)=k
           \quad\text{whenever }\sum_{j=1}^d z_j=\mathbf g.
\]
The last paragraph of §5 would then force \(k\in M\). The purpose of the charge is to add the incident sums over one side and subtract those over the other, leaving precisely these equations. Unlike a probability, the charge can take negative values. We construct it in three stages.

### 6.1. A positive weight for one observation

Fix just one old space and a nonempty basic clopen \(O\) in it. We construct a nonnegative rational charge \(\rho\), invariant under old edges, with \(\rho(O)>0\). It may depend on \(O\); on a \(T\) space there are only finitely many allowed stars, so a single charge \(\rho\) constructed below works simultaneously for every nonempty clopen \(O\).

Choose an actual tree in \(O\). Specify a sufficiently large finite ball, including the stars at its tested vertices. In a \(U\) space choose a witnessing \(d\)-block of extra marks at each of these vertices, completing the deletions at terminals. Let \(\mathcal K\) be the finite nonempty family of these blocks. Use only these blocks in the sampling that follows. In a \(T\) space just omit the extra marks. There are now finitely many lists. Each full list with a block from \(\mathcal K\) can be used at any level. Take every ordering of its entries.

Number levels from 0 to \(2m\) and assign masses
\[
           N_0=h^{2m},\qquad N_j=dh^{2m-j}\quad(1\le j\le2m).
\]
For an ordered list use all \(d\) positions forward at level 0. At an internal level the first \(h\) are backward and the last forward. At the terminal use just the first \(h\) backward and discard the last.

Start with the same uniform distribution on the full ordered lists at every level, multiplied by that level's mass. For each entry separately, the total mass in forward slots equals the total mass in backward slots at the next level. This follows from permutation symmetry and \(dN_0=hN_1\), \(N_j=hN_{j+1}\) for \(1\le j<2m\).

**Allowing deficits without disturbing the balances.** At each nonterminal level also give positive weight to every ordered admissible list which falls short of \(\mathbf w\), using the chosen finite block family. The following operation explains how.

1. For one such list add its entire deficit to the visible vector on the forward slot, choosing any slot at level 0. This is a legal full list since the corrected vector is \(\mathbf w\) minus the sum of the other vectors. Transfer a small mass \(\varepsilon\) from this full list to the original deficient one. Backward slot masses are unchanged. Forward mass has moved from one entry \(e\) to one entry \(e'\) of the same color and same extra mark.
2. At the next level choose a full list with \(e\) in a backward slot. Use zero visible vectors in the other backward positions and put the complementary vector in the last slot. Choose the same extra block that contained \(e\) and order it accordingly. Use distinct colors. Change \(e\) to \(e'\) and adjust just the last vector to restore the full sum. Transfer mass \(\varepsilon\) from the first of these lists to the second. The backward change exactly matches the change from the preceding level.
3. The only new imbalance is now on the last slot and again changes just the visible vector. Repeat step 2 down the levels. At the terminal the last slot is discarded, so the process stops there.

**Why all the weights stay positive.** Let \(J\) count the ordered full lists and \(H\) the deficient lists counted with their starting levels. Use the same \(\varepsilon=1/((H+1)J)\) throughout. Each deficient list starts one sequence of transfers. Step 1 makes one withdrawal at its starting level. Step 2 makes one withdrawal at each subsequent level, always moving forward. Thus even if all \(H\) sequences draw on the same full list at level \(j\), the mass left there is at least
\[
 \frac{N_j}{J}-H\varepsilon
 \ \ge\ \frac{1}{J}-\frac{H}{(H+1)J}
 \ =\ \varepsilon>0.
\]
Here \(N_j\ge1\), including at the terminal. The bound also holds at every intermediate stage. Each deficient list receives \(\varepsilon\) and is never a donor. Transfers preserve level totals. By §4.2 every terminal star needed for \(O\) comes from deleting the last position of a full list, so it too has positive mass.

![Three levels carry a change from two to one, then one to two, then a final change in a discarded slot.](figures/transfer.png)
*Figure 4. In one coordinate of size 3, transfer \(\varepsilon\) from the top list to the bottom list in each column. The first sum drops from 3 to 2. Each horizontal link identifies the same entry on both ends of an edge. The crossed entries never become edges.*

For the picture take \(m=2\) in degree three and include the redundant generator 3 in the block \(\mathbf a_{1-i}\) allowed to fall short at \(P_1\). At \(P_1\) change the outgoing 2 to 1. At \(A_1\) the first backward entry must undergo the same change. To keep its sum equal to 3, change its outgoing 1 to 2. At \(P_2\) adjust the first backward entry accordingly. The last entry changes too, but is discarded. All other coordinates, colors and marks can stay fixed.

### 6.2. From balanced slots to trees

Aggregate the ordered-list weights onto unordered stars by setting \(w_j(S)=\sum_F w_j(F)\), summed over all ordered lists \(F\) at level \(j\) yielding the star \(S\). Slot balance passes directly to stars: for each edge entry \(e\) crossing between levels \(j\) and \(\ell\), the total weight \(r(e)\) of stars at level \(j\) carrying \(e\) toward \(\ell\) equals the total weight of stars at level \(\ell\) carrying \(e\) toward \(j\). Give the root level and star these weights \(w_j(S)\). To traverse an entry \(e\) to an adjacent level \(\ell\), choose a star \(S'\) at level \(\ell\) containing \(e\) on the opposite side with probability \(w_\ell(S')/r(e)\). The total reciprocal mass \(r(e)\) is strictly positive for every step used, and slot balance makes it the same from both directions. Thus the two descriptions of a specified pair of incident stars have the same mass
\[
                       w_j(S)w_\ell(S')/r(e).
\]
Build the other branches independently by these same conditional rules. Starting at either endpoint of a fixed edge leaves exactly the same conditional laws on both sides, proving invariance of finite tests under a change of root.

Use fair independent bits and, independently at each tested distance, uniform proper markings on finite balls. We explain why the uniform laws agree under restriction. Work on a finite subtree containing the smaller ball, rooted at that ball's center. As long as vertices outside the ball remain, choose a vertex \(u\) of greatest depth. It is a leaf outside the ball.

Take two remaining vertices \(v,w\) within distance \(j\) of \(u\). The last common ancestors of \(u,v\) and of \(u,w\) both lie on the root path to \(u\). Exchange \(v,w\) if necessary so the first ancestor, say \(a\), is at least as close to the root as the second. Then \(a\) is also an ancestor of \(w\). Since \(w\) is no deeper than \(u\), we get
\[
 \operatorname{dist}(v,w)
 \le \operatorname{dist}(v,a)+\operatorname{dist}(a,w)
 \le \operatorname{dist}(v,a)+\operatorname{dist}(a,u)
 =\operatorname{dist}(v,u)\le j .
\]
Thus all remaining vertices within distance \(j\) of \(u\) have distinct \(j\)-marks. Each legal marking of the remaining tree extends in the same positive number of ways, the palette size minus the number of those vertices. Deleting \(u\) therefore preserves uniformity. Repeat until only the smaller ball remains. We may compare two centers by restricting from a common larger finite tree.

Every finite observation uses finitely many rational choices. In particular, to evaluate a clopen set one can use a finite disjoint union of basic observations of a common radius. The sampling laws at greater radii restrict to the same answers since the conditional probabilities sum to one and the marking laws are consistent. This defines a finitely additive rational charge. For invariance, evaluate a test and its rerooting in one larger ball around the distinguished edge and use the symmetric pair mass above.

The specified stars of \(O\), the incidences between them and its legal bit and distance tests all have positive weight. Thus \(\rho(O)>0\).

### 6.3. The totals needed at the terminals

Pool the two terminal sets on side \(i\) into \(\Theta_i\). At a terminal choose a missing color \(c\) by preferring \(c_*=d+1\) whenever missing and otherwise taking the least missing color different from 3. Exactly two colors are missing. Write \(\Theta_i(c,z)\) for the cells specified by this color and last deficit block. Each \(c\ne3\) and each \(0\le z\le\mathbf g\) occurs. Omit colors \(c,3\) and place the required retained vector sum on one backward edge with zeros on the others. All these cells are clopen Cantor spaces.

Let \(\mathcal F\) be the family of ordered \(d\)-tuples of nonnegative integer vectors summing to \(\mathbf g\). In \(\Gamma=\mathbb Q^{\mathcal F}\) let \(b_z(F)\) count occurrences of \(z\) in \(F\), and let \(\mathbf 1\) be the all-ones vector. We need
\[
 \mu(\Theta_0(c_*,z))=b_z,\qquad
 \mu(\Theta_i(c,z))=0\quad\text{otherwise}.
\]
The side-0 total minus the side-1 total on all four spaces must be \(\mathbf 1\).

Use the \(T\) space with terminals on side 0 for all the nonzero initial charges. In coordinate \(F=(z_1,\ldots,z_d)\) use all permutations of a single full list with color \(j\) carrying \(z_j\) in the last block. Put both other blocks entirely on color 1 and use colors 1 through \(d\). Use the initial symmetric law of §6.1 on just this list, without transfers. At the terminal the deleted entry is uniform among the \(d\) colors. Its last vector is the deficit and color \(c_*\) is missing. The terminal mass is \(d\), which gives the stated \(b_z(F)\). Counting retained slots on the two sides gives \(d\) times the even total minus the terminal mass equal to \(d\) times the odd total. Every retained edge is counted once on each side, in the sense of the slot balance of §6.1. Dividing by \(d\) shows that the even total exceeds the odd total by one. The even levels here are on side 0. Start the other three spaces with charge zero.

### 6.4. Giving smaller clopens any desired value

Finally enumerate in each space every pair of a nonempty basic clopen \(O\) and a desired vector \(w\in\Gamma\). At step \(n\) take a free bit with index greater than \(n\) and every index used in the present and previously secured tests. Let \(S_b\) set this bit to \(b\) at every vertex, leaving the rest unchanged. It is continuous, as the preimage of a finite test is a finite test or empty. It commutes with all old steps. With \(\rho\) chosen for this particular \(O\), put
\[
 \eta=(S_1)_*\rho-(S_0)_*\rho,\qquad
 O'=O\cap\{\text{new root bit is 1}\}.
\]
Here \((S_b)_*\rho(E)=\rho(S_b^{-1}E)\). Then \(O'\) is nonempty and proper in \(O\). We have \(\eta(O')=\rho(O)>0\), and \(\eta\) vanishes on sets ignoring the new bit. Replace the vector charge by
\[
                \mu+\frac{w-\mu(O')}{\rho(O)}\,\eta .
\]
This secures the desired value on \(O'\), preserves all earlier secured values, and changes neither level nor terminal totals. Every clopen uses finitely many bit indices. Hence every charge eventually stabilizes, and every finite identity of additivity or old-edge invariance survives. Every nonempty clopen contains a nonempty basic one, so these charges are filling.

## 7. Joining the four forests

All four old spaces keep their topologies and all their edges. The only old vertices with a missing edge are the terminals. We will join them through copies of their own clopen sets to two central Cantor spaces. Every component will then meet a dense orbit in the center. The choice of the connecting maps will control which charges cancel when we count on opposite sides.

### 7.1. The new vertices and their maps

Take copies \(R_{1-i},J_i\) of \(\Theta_i\), including all cells and charges. Take \(Q_0,Q_1\) to be copies of the Cantor space of Appendix B.2 with filling charge \(d\mathbf 1\) and a minimal preserving homeomorphism. In all these names a subscript denotes the side. The cells of \(R_{1-i}\) and \(J_i\) inherit the indices \((c,z)\) of \(\Theta_i\). By §6.3 the total of \(\Theta_0\) is \(\sum_z b_z=d\mathbf 1\), since each tuple has \(d\) entries. The total of \(\Theta_1\) is zero. Thus \(J_0,R_1\) each have total \(d\mathbf 1\), and \(J_1,R_0\) each have total zero. The new vertices add \(2d\mathbf 1\) to each side including the center. The side difference remains \(\mathbf 1\).

First join each terminal to its \(R\) copy and put the identity and the minimal homeomorphism between the central copies. These add leaves to the old forest and a separate forest, since a central cycle would give a periodic orbit. For each further map apply Lemma B.1 separately. It adds a homeomorphism between disjoint Cantor clopens of equal filling totals while preserving the forest, including exclusion of parallel edges.

* Add \(d-2\) maps between the corresponding cells of \(R_{1-i}\) and \(J_i\), designating one first map. The cell totals match.
* Add \(d-3\) more maps between \(Q_0,Q_1\), none when \(d=3\). Add \(\beta:R_1\sqcup J_1\to Q_0\) and \(\gamma:Q_1\to J_0\). Their totals on both ends are \(d\mathbf 1\).
* For each \(c\) add maps forming \(\alpha:R_0\sqcup J_0\to J_1\). For \(z\ne0\) map \(J_0(c,z)\) onto \(J_1(c,z)\). For \(z=0\) map \(R_0(c)\sqcup J_0(c,0)\) onto \(J_1(c,0)\), where \(R_0(c)\) includes every last deficit and has total zero.

For the last step the source has the charge of \(J_0(c,z)\), since even in the case \(z=0\) the extra part \(R_0(c)\) contributes zero. The target cell has charge zero. Thus the source total minus the target total is \(b_z\) for \(c=c_*\), and zero otherwise. For \(c=c_*\) choose \(x_z^*\in J_0(c_*,z)\). For the sole purpose of choosing this map subtract \(b_z\) times evaluation at \(x_z^*\) from its source charge. The modified charge is filling because one can split inside a smaller clopen avoiding \(x_z^*\). The restrictions to cells are filling, and a finite disjoint union of filling charges is filling by working inside one nonempty piece of any clopen set. Each new map has disjoint source and target on opposite sides. Give each map its own name until all additions are finished. This checks the hypotheses of Lemma B.1 at every step. In the original charges the only failures of invariance are
\[
       \mu(E)-\mu(\alpha E)=b_z\,1_E(x_z^*)
\]
on those exceptional domains. This construction uses the pooled, finite clopen cells only. It never requires the extra marks of two different terminal spaces to agree.

![The central identity runs from Q zero on the right to Q one on the left. Green filled arrows start on side zero. Blue open arrows start on side one.](figures/assembly.png)
*Figure 5. Each box is a clopen set. Filled arrowheads give the routes from side 0 and open ones the routes from side 1. Two arrows of the same kind entering one box have disjoint images. Each dashed line represents \(d-2\) further maps. A circuit of boxes need not be a cycle of points.*

### 7.2. Checking degrees and colors

Terminals now have one more edge. Each \(R\) has a terminal edge, \(d-2\) maps to \(J\) and one further edge. Each \(J\) has \(d-2\) maps to \(R\) and two others. Each \(Q\) has \(d-1\) central edges and one external edge. Thus the degree is everywhere \(d\).

In class \(c\) permute the palette so local 2 means \(c\) and local 3 means global 3. Use local 2 on the terminal edge, local 4 through \(d+1\) between \(R,J\), and local 1 or 2 for \(\alpha\) from \(R_0\) or \(J_0\), respectively. Use global 3 for \(\beta,\gamma\). Between the central copies use each color except 3 and \(d+1\) once. At \(J_1\) each point receives exactly one of the two possible local colors for \(\alpha\). Elsewhere the lists are disjoint by construction and the terminal color was missing. The pieces in any one color unite to a homeomorphism between clopens.

### 7.3. Density and absence of an invariant probability

Every old vertex can reach a terminal. From \(R_0\) go to \(J_1\) by \(\alpha\). From \(J_1\) or \(R_1\) go to \(Q_0\) by \(\beta\). From \(J_0\) reverse \(\gamma\) to \(Q_1\). The central identity and return realize a minimal homeomorphism on \(Q_0\). Each component closure is invariant under the colors by continuity on their clopen domains. It therefore contains \(Q_0\) and then every point by reversing the paths just described.

An invariant probability \(\nu\) would be positive on each nonempty clopen, since finitely many word images cover by minimality and compactness. More explicitly, the images of the portions on which each finite word is defined are open. Every component meets the original clopen, so those images cover the space. A finite subcover would have mass zero if the original clopen did. But the maps give
\[
 \nu(R_0)+\nu(J_0)=\nu(J_1),\qquad
 \nu(R_1)+\nu(J_1)=\nu(Q_0)=\nu(Q_1)=\nu(J_0).
\]
Indeed the first equality uses \(\alpha\), the next uses \(\beta\), the central identity and \(\gamma\). Substitution cancels \(\nu(J_0)\). We get \(\nu(R_0)+\nu(R_1)=0\), a contradiction.

## 8. Verifying the spectra on the completed forest

### 8.1. Covering a prescribed side

For a prescribed side send all copies of every terminal or auxiliary source along the corresponding row below, using the same copy index.

\[
 \begin{array}{lll}
 \Theta_0\to R_1 & R_0\sqcup J_0\to J_1 & Q_0\to Q_1\\
 \Theta_1\to R_0 & R_1\sqcup J_1\to Q_0 & Q_1\to J_0
 \end{array}
\]
The first row starts on side 0 and the second on side 1. The routes are the terminal maps, \(\alpha\), the identity, \(\beta\) and \(\gamma\). Their targets are disjoint in each direction and all lie outside the old spaces. Thus they never compete with the instructions of §4.3.

For \(k\in U_s\), use the visible clopen choices of §4.3 on both families, since \(U_s\subseteq T_s\). For \(k\in T_s\) use the visible choices on the \(T\) spaces and the Borel phase on the \(U\) spaces. Conversely a matching covering side \(s\) must cover every \(A\)-level on that side. No new edge touches those levels. Reading its loads there gives exactly the rule of Lemma 6. Thus \(C_s=U_s\) and \(B_s=T_s\). Cantor–Bernstein gives \(B=T_0\cap T_1\).

### 8.2. Counting a clopen perfect matching twice

If a clopen perfect matching has count \(k\), integrate its incident sums against the vector charge and subtract the side-1 integral from the side-0 integral. Each edge load is locally constant, so integration amounts to a finite sum over clopen level sets. On any charge-preserving map, a clopen piece carrying load \(a\) contributes \(a\) times its charge at one end and the negative of that vector at the other. On the exceptional source cell for \(z\) the difference is \(a b_z\) precisely on the piece containing \(x_z^*\) and zero on the others. The source is on side 0, which fixes the positive sign. The left side below is \(k\) times the total charge difference from §§6.3 and 7.1. Writing \(f(z)\) for the load on the \(\alpha\)-edge at \(x_z^*\) gives
\[
                     k\mathbf 1=\sum_z b_z f(z).
\]
In each coordinate this says that the \(d\) values of \(f\) on a list summing to \(\mathbf g\) sum to \(k\). The additive and corner calculation of §5.3 with just the last block now gives \(k\in M\). Negative coefficients contribute multiples of \(hg_b\), which also belong to \(M\).

Conversely take the last block on old edges. On the terminal edge use \(z\), on the first \(R,J\) map use \(\mathbf g-z\), and on the other such maps use zero. On \(\alpha\) from \(J_0(c,z)\) use \(z\), and from \(R_0(c)\) use zero. Use \(\mathbf g\) on the central identity and zero on all remaining edges. Each nonterminal old star sums to \(\mathbf g\) in this block even when another block has a deficit. At terminals the deficit is restored. At \(R\) the first two contributions add to \(\mathbf g\). At \(J\) the first map and \(\alpha\) do the same, including the two possible origins for \(z=0\). The identity supplies the central total. This proves clopen perfect matching for every generator of \(M\), and unit loads and addition give \(C=M\).

### 8.3. Baire class one suffices

Every Borel count in this construction is attained by instructions which are pointwise limits of continuous functions to the finite discrete set of possible instructions. The approximating functions need not give matchings. We include an argument because applying Cantor–Bernstein to two arbitrary Baire class one injections would require a separate regularity check.

Split the old vertices into three sets. Use the \(T\) spaces, the part of the \(U\) spaces where the marks lie on the finite orbit of the \(p_j\), and the remaining \(U\) part. Each old tree lies entirely in one set because consecutive blocks, including deletions, stay within a single orbit. Testing one root edge suffices. These three sets are respectively clopen, closed and open relative to the old spaces. On each the phase rule, where used, is continuous in the relative topology. Indeed on the isolated orbit every individual mark is isolated, and the other orbit is finite. Thus one-sided instructions are relatively locally constant on each set, including which target slots are unused. The terminal and auxiliary routes are clopen. An instruction at an auxiliary vertex reads neighbor loads only along incident edges carrying positive load, so zero-load terminal edges introduce no dependence on the old-space phase.

For a perfect count choose both injections of §8.1. Write \(X,Y\) for the enlarged sides 0 and 1, and draw the two injections as outgoing arrows, one per point. The partial predecessor is unique wherever it exists. Old points have only old predecessors, if any. On each old set the predecessor domain is relatively clopen and the incoming instruction is locally constant there. This follows by testing the finitely many possible incoming edges and copy indices. Moving to the predecessor is continuous there because on each instruction piece it uses a single color and a fixed copy index.

Every auxiliary copy has a predecessor by the bijections in the two rows of §8.1. Follow predecessors until the first old point, if there is one. For each fixed number of steps, the condition that this is the first hit is clopen since all preceding steps are the prescribed routes. The hit map on this clopen is continuous. Split each such set according to the three old sets hit. The remaining set, with no hit, is closed. Including the three old sets themselves gives a countable partition into \(F_\sigma\) sets, that is, countable unions of closed sets. Here open sets are \(F_\sigma\) because there is a countable clopen base.

On each piece the condition that the backward path ends after exactly \(n\) steps at a point of \(X\) with no predecessor is relatively clopen. Indeed, before the first old point the steps are fixed by the routes. After hitting an old point the path stays in that same old set, where the finite tests are relatively clopen. On the no-hit piece the condition is empty. Thus the set of paths terminating in \(X\) is relatively open on each piece.

Let \(D\) be the points whose backward path ends in \(X\). If \(u\) points to \(v\), then the first backward step from \(v\) goes to \(u\), since there is at most one predecessor. Thus \(u\in D\) exactly when \(v\in D\).

On components of the arrows where the backward path ends in \(X\), use the arrows from \(X\) as matching edges. Everywhere else use the arrows from \(Y\). This is Cantor–Bernstein. A point lacking a predecessor always uses its outgoing arrow. Every point on the other side of its chosen orientation has exactly one incoming arrow. Hence every point receives exactly one partner. Outgoing and available incoming instructions are relatively locally constant on each piece. For a fixed instruction on side 0, intersect its outgoing test with the relatively open choice of one direction and its incoming test with the relatively closed choice of the other direction, interchanging open and closed on the opposite side. Every point of a piece has a locally constant incoming test there, allowing a missing predecessor as one outcome. The outgoing test is locally constant there as well. Each resulting set is \(F_\sigma\) in the whole space, since each piece is \(F_\sigma\) and both open and closed sets in this space are \(F_\sigma\). The countable union over pieces gives an \(F_\sigma\) fiber.

Finally exhaust each of the finitely many instruction fibers by increasing closed sets. At stage \(n\) the closed sets for different instructions are pairwise disjoint. Give them disjoint clopen neighborhoods by compactness and the clopen base, taking successive differences if necessary. Use the indicated instructions there and any fixed instruction elsewhere. Every point eventually lies in its own closed set at every subsequent stage. These continuous functions converge pointwise as asserted. This last argument applies to the one-sided rules as well.

This completes the realization and hence the proof of Theorem 1. \(\square\)

### 8.4. Allowing longer paths

A word is a finite sequence of colors and inverse colors, used wherever its successive moves are defined. Let \(W\) consist of counts for which the enlarged sides admit a bijection given by words on finitely many clopen pieces with fixed changes of copy on each piece. Intermediate vertices can be reused.

**Proposition 7.** The forest constructed in Theorem 1 has \(W=\gcd(M)\mathbb N_0\), where the gcd uses the positive elements of \(M\).

**Proof.** Write \(A\simeq B\) for a clopen bijection by finitely many words, allowing tagged clopen sets and changes of tags. Addition means disjoint tagged union. Write \(A\preceq B\) if \(A\) is equivalent to a clopen subset of \(B\). These relations compose by refining the finitely many pieces at intermediate steps. We say \(A\) is properly infinite when \(2A\preceq A\). Iterating then gives \(nA\preceq A\) for every finite \(n\).

By the routes in §8.1,
\[
 Q_0\simeq R_1+J_1\simeq R_1+R_0+J_0
       \simeq R_1+R_0+Q_0 .
\]
Write \(A=R_0\sqcup R_1\). Finitely many word images of subsets of \(A\) cover the vertex space by minimality. Partition by the first such image and use inverse words with distinct tags to embed the space into \(a\) copies of \(A\) for some finite \(a\). Iterating the equivalence gives \(Q_0\simeq Q_0+2aA\). Thus two copies of either side embed into \(Q_0\simeq Q_1\) and hence into that side. This is proper infiniteness on both sides.

Take a word bijection on \(k\) copies. Count its crossings of every edge from side 0 to side 1 with sign \(+1\), and those in the other direction with sign \(-1\). This gives a bounded, locally constant signed integer on the edges. For each step on each clopen piece its contribution on a label is a signed indicator of a clopen image.

At an intermediate vertex the two successive crossings contribute opposite signs. Each start on side 0 and each finish on side 1 contributes \(+1\). The incident sum at every vertex is therefore \(k\). Add a large common integer \(N\) to all edge values to make them nonnegative. Their incident sums become \(k+Nd\). Give each edge a block whose size is its new value, ordering the blocks by label at each vertex. Pair corresponding slots along each edge. This gives a clopen perfect matching on \(k+Nd\) copies. Since \(d\) and \(k+Nd\) both belong to \(C(G)\), their common divisor \(\gcd(C(G))\) divides \(k\).

Conversely suppose \(k>0\) is divisible by this gcd. Bézout's identity on a finite list with that gcd writes \(k\) as an integer combination of members of \(C(G)\). Such a finite list exists by taking successive gcds starting with \(d\), which can strictly decrease only finitely often. Separating the signs gives \(r,r+k\in C(G)\) for some \(r\ge0\).

Put \(A=kV_0,\ B=kV_1,\ T=rV_0\simeq rV_1\). The matching on \(r+k\) copies gives
\[
                         A+T\simeq B+T.
\]
We must justify removing the common summand. Proper infiniteness gives \(A+T\preceq A\) and \(B+T\preceq B\). Let \(D,E\) be the respective clopen complements. Thus
\[
 A\simeq A+T+D\simeq B+T+D,\qquad
 B\simeq B+T+E\simeq A+T+E.
\]
Substitute the second expression for \(B\) in the first, and regroup to obtain
\[
 A\simeq (A+T+E)+T+D
   \simeq (A+T+D)+T+E
   \simeq A+T+E\simeq B .
\]
This constructs the required equivalence without any general cancellation assumption. \(\square\)

## 9. What changes with invariant probability?

### 9.1. Allowing an invariant part of mass zero

**Theorem 8.** If an invariant probability on clopens is required but minimality is dropped, the possible lists are exactly those in Theorem 1 with the finite-complement requirements removed. Thus all five sets are additive submonoids, with the same inclusions and complement rules. Every assignment is realized on a forest with \(d+1\) colors.

**Proof.** The complement rule and the Borel intersection formula follow from §§2.1–2.2. The first paragraph of §2.3 gives addition, the count \(d\) and the inclusions. Only the omitted cofiniteness assertion used the separation argument. For sufficiency use the following version of §§4–5 without levels. Take one type on each side and degree \(d\) everywhere. Keep the three blocks and all admissible nonterminal lists of §4.1 for the pair \(D\). The finite generation argument there needs only \(d\in D_i\), and allows an empty block if there is no nonzero residue. On one space take \(D=T\) with only visible data. On a second take \(D=U\) and add the \(K\)-marks. Both use the full tree space of §3.2.

On the first space both one-sided spectra on side \(s\) are \(T_s\). On the second the clopen spectra are \(U_s\) and the Borel perfect spectrum is all of \(\mathbb N_0\). To verify these assertions, use the positive loads of §4.3 with no terminals. For the exclusions apply §3.4, first passing to a finite cycle by Lemma 5 for a clopen rule on the second space. Every full list occurs on both sides. Thus its one table sum is both at least and at most \(k\). There is just one interface, so we can start directly at §5.2. The lower inequality on deficient lists admissible on side \(s\) holds by the source bound. Section 5.3 gives \(k\in D_s\). Both spaces admit all clopen perfect counts in \(M\) by the last block and unit loads.

Theorem 1 with all four one-sided lists equal to \(\mathbb N_0\) gives a third forest with clopen perfect list \(M\). Take the disjoint clopen union of all three, with the same palette. A matching restricts to each summand because there are no edges between them. Conversely the three choices unite to give one rule with the required regularity. The spectra therefore intersect, giving precisely the prescribed five lists.

For an invariant probability use the first space. Fix one full colored list at every vertex of the underlying regular tree. Use the same mark vector on a color at both ends. This tree exists by giving each vertex one edge of each color in the list, extending outward from the root. Choose the root side with probabilities \(1/2,1/2\), and use fair independent free bits and the consistent uniform distance markings of §6.2. Each color in the list exchanges the two root sides, preserving the conditional marking law by consistency under rerooting. The other colors have null domains. Give the two remaining summands mass zero. \(\square\)

### 9.2. Full support and the two perfect spectra

An invariant probability has **full support** if it is positive on every nonempty clopen. Then \(C=C_0=C_1\). Indeed summing the equal masses of each color domain and range counts each side exactly \(d\) times. The two sides therefore have equal mass. Give each copy its original mass. A clopen injection along edges preserves mass on each of finitely many pieces. Its unused target set is clopen of mass zero, hence empty. In particular this argument applies under minimality by §7.3.

Even with full support the clopen perfect counts can differ from the Borel perfect counts as much as the elementary inclusions allow.

**Corollary 9.** For any additive submonoids \(d\in M\subseteq S\subseteq\mathbb N_0\), there is a forest as in §1.1 with \(d+1\) colors and a full-support invariant probability on clopens such that
\[
 C=C_0=C_1=M,\qquad B=B_0=B_1=S.
\]

**Proof.** For any monoid \(D\) containing \(d\), take a positive generator vector in addition to \(d\) as in §4.1, repeating \(d\) if necessary. Use one type on either side and only **full** lists summing to this single generator vector. Consider two versions, with and without \(K\)-marks. In the version without them both regularities have all three spectra equal to \(D\). Indeed the coordinate loads give perfect matchings and a Borel one-sided cover gives equality on all full lists by §3.4. The color comparison of §5.2 and the single-block calculation at the end of §5.3 force \(k\in D\). In the version with marks, the same lower and upper conclusions hold for clopen rules, using Lemma 5 and the cyclic calculation of §5.2. The phase gives every Borel count.

We check full support on **each** of these spaces. On the unmarked space there are only finitely many allowed stars, with the same full lists on both sides. Give the two root sides equal probability and assign the same uniform weight to every allowed star on either side. The mass of every kind of slot is identical on the two sides, and all \(d\) slots go to the other side. Using the star-level transition probabilities, independent free bits and consistent distance markings of §6.2 gives a single invariant probability positive on every nonempty clopen, with no deficient lists or transfers needed.

On the marked space, for each integer \(N\ge0\) let \(\mathcal S_N\) be the finite nonempty set of allowed stars whose \(K\)-marks all lie in \(\{x_n:|n|\le N\}\cup\{p_0,\ldots,p_{d-1}\}\). Again the lists on the two sides are identical, so assigning equal weight to every star in \(\mathcal S_N\) on either side gives an invariant probability \(\rho_N\) by §6.2. Every nonempty clopen contains a basic observation whose witnessing finite ball uses only finitely many points \(x_n\); extending that finite ball using stars in \(\mathcal S_N\) yields a tree in the observation lying in the support of \(\rho_N\) for all sufficiently large \(N\), so the observation meets the support of \(\rho_N\). The sum \(\sum_{N\ge0}2^{-(N+1)}\rho_N\) converges on each clopen, preserves every finite additivity and invariance equation, and is positive on every nonempty clopen. It therefore has full support.

Take the unmarked version for \(S\) and the version with \(K\)-marks for \(M\). Intersect their spectra by disjoint union and give each summand half the total mass. The union has full support and the stated spectra. \(\square\)

For a minimal realization see [Paper 11, Theorem A](../invariant-matchings/offlinepaper.html). Take both Borel one-sided lists equal to \(S\). The complement rule holds since \(hS\subseteq S\) by addition.

## 10. Earlier copy bounds as special cases

We recover the existence claims of [Rev34, §§13.7–13.17]. Assertions about particular closed subsystems or their clopen weights still require the arguments there.

### 10.1. The first count and the last failure

Set all four one-sided spectra equal to a numerical semigroup \(S\) containing \(d\). Choose \(M=S\) to have the same perfect counts for both regularities, or \(M=d\mathbb N_0\) to require divisibility even for words, by Proposition 7. In each case \(B=S\).

* Taking \(S=\mathbb N_0\) and \(M=d\mathbb N_0\) recovers the divisibility example of §13.8. Keeping \(S=\mathbb N_0\) and taking \(d=3\) with arbitrary admissible \(M\) gives the cubic spectra of §13.10. If \(M\ne3\mathbb N_0\), a member prime to 3 makes the gcd one, so a word bijection is available on one copy. More generally, on any compact 3-regular graph of §1.1, locally constant signed integer edge weights with incident sum one exist if and only if \(C(G)\ne3\mathbb N_0\): take \(n\in C(G)\) not divisible by 3, double it if \(n\equiv2\pmod3\) to obtain \(k\equiv1\pmod3\) in \(C(G)\), and subtract \((k-1)/3\) from every edge load of a clopen perfect matching on \(k\) copies; conversely, adding a sufficiently large constant to every edge weight yields nonnegative loads with incident sum congruent to 1 modulo 3.
* The list \(S=\{0,h,h+1\}\cup\{k:k\ge2h\}\) is closed under addition since two positive terms sum to at least \(2h\). With \(M=d\mathbb N_0\) this gives the counts of §13.11 on a minimal forest. Replacing \(S\) by \(\{0\}\cup\{k:k\ge h\}\) gives the two threshold patterns in §§13.12–13.13. In particular one-sided Borel coverage fails at one copy as in §13.7.
* Every multiple of \(d\) works by unit loads and addition, so the first positive count is at most \(d\). For any integer \(N>d\) use \(S=d\mathbb N_0\cup\{k:k\ge N\}\). The least positive count is \(d\), and the least positive count from which all counts work, the **conductor**, can be arbitrarily large. For example if \(N\) is a multiple of \(d\), the preceding integer fails and the conductor is exactly \(N\).

For the two residue tables of §§13.14–13.17 put, for \(m\ge1\),
\[
 H=\sum_{j=0}^{m-1}h^{2j},\qquad L=(h-1)H,\qquad P=hH .
\]
Include \(dq+r\), \(0\le r<d\), if \(q\ge p_r\), where \(p_0=0,\ p_1=L\), and \(p_r=P\) for \(2\le r<d\). In the variant subtract 1 from \(p_r\) for \(r\ge\lceil(d+1)/2\rceil\). Both lists contain \(d\) and are cofinite.

Adding a multiple of \(d\) preserves the residue and can only increase the quotient. Now add two terms with nonzero residues \(r,s\) and quotients \(q,q'\). In either table every nonzero residue requires at least \(L\), since \(P-1-L=H-1\ge0\). The quotient of the sum is \(q+q'\) if \(r+s<d\) and \(q+q'+1\) otherwise. It is at least \(2L=2(h-1)H\ge hH=P\) because \(h\ge2\). This meets every threshold, including zero when \(r+s=d\). Both tables are closed under addition. The two choices of \(M\) realize each table.

In the unmodified list the first nonmultiple is \(dL+1=h^{2m}\), since \(d(h-1)=h^2-1\). The conductor is \(dP\), since \(dP-1\) has residue \(d-1\) and quotient \(P-1\).

### 10.2. When four copies fail in degree three

The question at the end of [Rev34, §13.17] asks which first counts in the two nonzero residues can occur. Write \(a\equiv1\) and \(b\equiv2\pmod3\) for those first positive Borel perfect counts. They exist in the absence of an invariant probability by Theorem 1.

**Corollary 10.** Every pair of positive integers in these residues satisfying
\[
                         b\le2a,\qquad a\le2b
\]
occurs on a minimal cubic Cantor forest with four colors and no invariant probability. These inequalities are necessary.

**Proof.** Doubling the first count in either residue gives a count in the other. Conversely form
\[
 S=3\mathbb N_0\ \cup\ (a+3\mathbb N_0)\ \cup\ (b+3\mathbb N_0).
\]
Adding a multiple of three preserves membership. A sum across the two nonzero residues is a multiple of three. Two terms in the first progression of nonmultiples sum to at least \(2a\ge b\) and have residue 2, and two in the other sum to at least \(2b\ge a\) and have residue 1. This proves closure. The three progressions give cofiniteness. Use §10.1. \(\square\)

**If four fails**, then \(a\ge7\), since either 1 or 4 would give 4. For instance \(a=7,\ b=8\) gives \(0,3,6\) and every count from 7 on. Even deciding five need not determine the rest. Both \((a,b)=(7,5)\) and \((10,5)\) satisfy the inequalities. Their lists agree through six and differ at seven.

**If four works**, adding threes and fours gives 6, 7 and 8, hence every larger count. If one works every count works. If one fails and two works every count from two on works. If both one and two fail, only five remains undecided. These are the four cases of [Rev34, Theorem 13.17]. The same calculation applies to either side separately, subject to the coupling in Lemma 2.

### 10.3. Six different answers on one cubic forest

The first example emphasized the jump from one copy to two. We finish with an example in which **all six spectra are distinct**. Write \(\langle a,b\rangle\) for all nonnegative integer combinations of \(a,b\). Take
\[
\begin{gathered}
 M=3\mathbb N_0,\\
 U_0=\langle3,7\rangle,\qquad U_1=\langle3,8\rangle,\\
 T_0=\langle3,4\rangle,\qquad T_1=\langle3,5\rangle .
\end{gathered}
\]
The inclusions follow from \(7=4+3\) and \(8=5+3\). Each two-generator list is cofinite because its second generator and twice that generator hit both nonzero residues. To check the complement rule it suffices to double the generators. The common generator 3 doubles to 6. For the other generators the four checks are
\[
 \begin{aligned}
 2\cdot7&=8+2\cdot3,& 2\cdot8&=7+3\cdot3,\\
 2\cdot4&=5+3,& 2\cdot5&=4+2\cdot3 .
 \end{aligned}
\]
Apply Theorem 1. The first members in residues 1 and 2 are respectively \(4,8\) for \(T_0\) and \(10,5\) for \(T_1\). Intersection takes the larger member in each residue. Thus \(B\) starts those progressions at \(10,8\). The corresponding pairs for \(U_0,U_1\) are \(7,14\) and \(16,8\), respectively. All five pairs differ, and \(M\) meets neither nonzero residue.

In particular four copies permit Borel coverage only from side 0 and five only from side 1. On eight copies there is a Borel perfect matching and clopen coverage only from side 1. Ten copies reverse that last direction while retaining the Borel perfect matching.

## Appendix A. From Borel edge loads to a finite table

In §§3 and 5 a load can depend on the entire marked tree. The game below extracts a single integer from each edge kind. The extracted table satisfies all source lower bounds and target upper bounds simultaneously. We do not assert that the original load is constant on a kind.

We follow [SS26, Appendix A] and give every step, so the proof can be read independently. It uses the determinacy method of [Mar16]. For a related use of cycles in the exceptional part of a graph, see [BCCG24, Lemma 4.2]. The only determinacy theorem we assume is Martin’s theorem for games with Borel payoff [Mar75].

### A.1. Rooted types and the exceptional trees

**Stars and trees.** Fix \(d\ge3\), a finite set of vertex types, each assigned to side 0 or side 1, and a finite set \(\mathcal C\) of edge colors. A star consists of a central type and between two and \(d\) colors, each with a type on the opposite side. Fix a nonempty finite list of allowed stars with the following extension property. If a color joining types \(\tau,\tau'\) occurs in an allowed star centered at \(\tau\), it occurs with the same types in some allowed star centered at \(\tau'\).

Let \(\mathcal T\) consist of the trees with a type and one free bit at each vertex and a color on each edge, such that every vertex has an allowed star. Root them and identify them by rooted isomorphisms preserving the data. Colors at a vertex are distinct, so a vertex is named by the colors on its path from the root. The finite rooted balls make \(\mathcal T\) compact metrizable and zero-dimensional. Every allowed star occurs. Indeed, fill the stars outwards. At a new vertex only the incoming edge is prescribed, and the extension property supplies a star. For a color \(\gamma\) present at the root write \(\gamma\cdot t\) for \(t\) rerooted across that edge. This is an involution on a clopen set.

In §5 the types are levels, and a game color records the graph color, the visible vector and any extra cyclic mark. In §3 and §9 the types are just sides. The cycle of marks, when used, was fixed before forming this finite alphabet. We use \(h=d-1\) in the marking bounds below.

**Rigid trees.** The rooted type of a vertex is the tree rerooted there, a point of \(\mathcal T\). Call a tree rigid if distinct vertices have distinct rooted types. The rigid trees form an invariant Borel set \(P\). In fact, equality of the rooted types at two given paths is a closed condition on the clopen set where both paths exist, and there are countably many pairs of paths. On \(P\) the component of a point under rerooting is a copy of its tree.

**Lemma A.1 (a choice on nonrigid trees).** There is a Borel map \(a\) assigning to every nonrigid \(t\) a color present at its root such that

1. never \(a(t)=\gamma\) and \(a(\gamma\cdot t)=\gamma\) together, and
2. the points \(t,\ a(t)\cdot t,\ \ldots\) eventually run around a fixed finite cycle.

Consequently, in a nonrigid tree, following \(a\) from any vertex gives a ray without backtracking along which the free bits are eventually periodic.

**Proof.** On the nonrigid trees form the multigraph \(Q\) joining \(t\) to \(\gamma\cdot t\) for each present color \(\gamma\). It has no loops since sides alternate. It may have parallel edges. The map from the vertices of a tree to its component in \(Q\) is bijective on stars. For a nonrigid tree take distinct vertices of the same rooted type. Consecutive colors on the path between them differ, so the path projects to a nonempty closed walk in \(Q\) without immediate reversal. A forest has no such walk. Hence every component of \(Q\) contains a cycle, possibly of length two.

Code a rooted type by its sequence of finite balls. Fix an enumeration of finite color words. Code a finite simple cycle by the lexicographically least of its cyclic listings in both directions, where a listing records the successive colors and then the sequence of balls of its starting vertex. Because a rooted type determines all its rerootings along the cycle, distinct listings with the same color word have distinct starting vertices, so this strictly orders the listings and selects a canonical starting vertex and direction, including for two parallel edges.

We keep a maximal vertex-disjoint family of canonically listed simple cycles as follows. To a canonical cycle with color word \(w\) and starting vertex \(t\), assign the least radius \(n\) such that the ball of radius \(n\) at \(t\) differs from the ball of radius \(n\) at every distinct vertex reachable from \(t\) by a reduced word of length at most \(2|w|\). Give the cycle the key consisting of \(w\), \(n\) and the ball of radius \(n\) at \(t\). If two distinct canonical cycles intersect, their starting vertices lie within distance \(2|w|\) whenever both have the same color word \(w\), so they cannot share the same key. Enumerate the countably many keys in a fixed order and process them recursively, keeping every cycle with the current key that is vertex-disjoint from all cycles kept at earlier keys. All these tests are Borel by enumeration of finite words and recursion on keys. Every component of \(Q\) contains a simple cycle, and its canonical listing is either kept or meets a kept cycle of earlier key. So every component contains a kept cycle.

On a kept cycle let \(a\) point forward in the selected direction. Elsewhere let \(a\) be the least color decreasing the distance in \(Q\) to the union of kept cycles. That distance is finite. To test whether it is at most \(n\), enumerate the finitely many color words of length at most \(n\), check their domains, and apply the Borel predicate of membership in a kept cycle to their endpoints. Thus the distance is Borel. After a finite number of steps the distance becomes zero, and the chosen edges then follow the selected cycle forever. This proves property 2. For property 1, an edge chosen at a point off the kept cycles leads to a point strictly closer to them, whose own choice leads still closer or forward along a cycle. On a kept cycle the forward edges are distinct edges of \(Q\), also when the cycle has length two.

In the tree of a nonrigid \(t\), property 1 says that no edge is chosen from both ends, so the ray following \(a\) never backtracks. By property 2 its rooted types are eventually periodic, and the free bit is read from the rooted type. \(\square\)

### A.2. Recovering the distance marks

**Distance marks.** For \(j\ge1\) use a palette of \(1+d\sum_{\ell=0}^{j-1}h^\ell\) colors. This exceeds the number of vertices at positive distance at most \(j\) from a vertex. A \(j\)-marking colors the vertices from this palette so that distinct vertices at distance at most \(j\) differ. For this appendix only, let \(V\) consist of the trees of \(\mathcal T\) with a \(j\)-marking for every \(j\), tested on finite balls. The conditions are closed, so \(V\) is compact metrizable and zero-dimensional. The marks distinguish all the vertices of a tree, so rerooting on \(V\) is a forest whose components are copies of the trees. In the spaces of §3.4 this is the closed invariant part on which all but the first free bit vanish.

**Lemma A.2 (marking the rigid trees).** There is a Borel map \(\iota:P\to V\) commuting with rerooting such that forgetting the marks of \(\iota(t)\) returns \(t\).

**Proof.** Fix \(j\). Join distinct points of \(P\) within \(j\) rerooting steps. Each component of \(P\) is a copy of its tree, so the degree is less than the palette size. Give each point the shortest prefix of its code that differs from the codes of all its neighbors. The neighbors are reached by finitely many words, so this is Borel, and neighbors receive different prefixes. Process the countably many prefixes in a fixed order. Each class is independent. Assign each of its points the first palette color unused by its neighbors in earlier classes. This Borel coloring is proper. At each vertex of a tree in \(P\) use the color of its rooted type. Vertices at distance at most \(j\) have distinct rooted types within \(j\) steps of each other, so their colors differ. Doing this for every \(j\) gives \(\iota\). \(\square\)

### A.3. The edge games

**Lemma A.3 (integer edge games).** Fix an integer \(k\ge0\). An edge kind consists of a color and the types at its two ends. Suppose the edges of \(V\) carry Borel loads in \(\{0,\ldots,k\}\). Prescribe an integer lower bound for each allowed star centered on side 0 and an integer upper bound for each allowed star centered on side 1. Suppose that at every vertex of every tree of \(V\) the incident sum of the loads obeys the bound of its star. Then each edge kind \(\kappa\) can be given one value \(\operatorname{val}(\kappa)\in\{0,\ldots,k\}\) such that for every allowed star the sum of the values of its edges obeys the bound of that star.

The bounds depend on the star alone. They do not depend on the free bits or the distance marks. Either side may be named side 0.

**Proof.** Pull the loads back to the trees of \(P\) by \(\iota\). Give any kind absent from all allowed stars value zero. It enters no sum. For each remaining kind the extension property gives an allowed star at each end.

*The game for a kind.* Fix such a kind \(\kappa\) with color \(\gamma\). A play builds a tree around a distinguished edge of that kind with endpoints \(x_0\) on side 0 and \(x_1\) on side 1. Removing the edge leaves two halves. Player 0 builds the half of \(x_0\), player 1 the half of \(x_1\). In round \(r=0,1,\ldots\), player 0 and then player 1 chooses allowed stars and free bits for all the vertices at depth \(r\) from the endpoint in that player's half, respecting the data already given. Legal moves always exist by the extension property. Each move is a finite object, and a play determines a tree of \(\mathcal T\) with a distinguished edge.

On a rigid tree the score is the load of the distinguished edge. On a nonrigid tree the score is \(k+1\) if \(a\) at \(x_0\) is \(\gamma\), it is \(-1\) if \(a\) at \(x_1\) is \(\gamma\), and it is 0 otherwise. The two cases are disjoint by property 1. The score is a Borel function of the play. Indeed finite prefixes give the finite rooted ball tests, rigidity is Borel and the two scoring rules are Borel on their respective domains. The moves are chosen from a countable set of finite descriptions. Interpret any illegal choice as a fixed legal extension supplied by the extension property, so every sequence of moves builds a tree of \(\mathcal T\) continuously.

*The value.* Fix a sequence of bits that is not eventually periodic, for instance the indicators of positive square indices. Either player can use the bit number \(r\) of this sequence at every vertex of depth \(r\) in that player's half. Suppose the resulting tree is nonrigid and \(a\) points across the distinguished edge into that half. The ray following \(a\) never backtracks, so it visits the depths \(0,1,2,\ldots\) of the half in order. Its bits are not eventually periodic, contrary to Lemma A.1. Thus player 0 can exclude the score \(-1\) and force a score at least 0, while player 1 can exclude the score \(k+1\) and force a score at most \(k\).

For each integer \(\theta\in\{1,\ldots,k\}\) the set of plays with score at least \(\theta\) is Borel. By Borel determinacy [Mar75, p. 371] one of the players has a winning strategy in the corresponding game. Let \(\operatorname{val}(\kappa)\in\{0,\ldots,k\}\) be the largest \(\theta\in\{0,\ldots,k\}\) for which player 0 can force a score at least \(\theta\). By the choice of the value and determinacy (or the bound above when \(\operatorname{val}(\kappa)=k\)), player 1 has a strategy forcing a score at most \(\operatorname{val}(\kappa)\).

*Joining the strategies.* Fix an allowed star and a free bit at a center \(z\). On each incident edge, of kind \(\kappa_i\) say, the half not containing \(z\) is called exterior. Let it be built by the strategy just obtained for the player owning it, while the rest of the tree plays the opposing half.

If \(z\) is on side 0, the exterior players are player 1 in each game and move second. In round \(r\) such a player needs the opposing half through depth \(r\). That is the star and bit of \(z\) together with the other branches through depth \(r-1\), measured in their own games. If \(z\) is on side 1, the exterior players move first and need the opposing half through depth \(r-1\) only. In both cases every exterior move of round \(r\) is determined by the center and the moves of earlier rounds. The moves fit together into one tree, and on each incident edge the play follows the chosen strategy.

*The tree is rigid.* Let \(z\) be on side 1. Every score is at least its value and so nonnegative. On a nonrigid tree the edge chosen by \(a\) at \(z\) would score \(-1\) in its own game. Let \(z\) be on side 0. Every score is at most its value and so at most \(k\). On a nonrigid tree the edge chosen by \(a\) at \(z\) would score \(k+1\).

*The bounds.* The tree is rigid, so the scores are the loads at the root of its image under \(\iota\), where the star is the given one. At a center on side 0 each load is at most the value of its kind. The loads obey the lower bound, hence so do the values. At a center on side 1 each load is at least the value of its kind. The loads obey the upper bound, hence so do the values. The same values serve for every allowed star. \(\square\)

## Appendix B. Two maps used in the completion

### B.1. A new matching preserving a charge

We include the two constructions of [SS26, §§4–5] with the hypotheses used in §7. A charge takes values in a countable rational vector space and is defined on clopen sets. Recall that it is filling if every nonempty clopen contains a nonempty proper clopen of any prescribed charge. Subtracting a multiple of evaluation at a point preserves this property. One can first take a nonempty clopen inside the given set avoiding the point. We need three consequences of filling.

1. A nonempty clopen set can be split into nonempty clopen cells of any prescribed nonempty finite list of charges summing to its charge. Split off the pieces successively, using the remainder last.
2. Two Cantor spaces with filling charges of equal total have a charge-preserving homeomorphism. Match the whole spaces. At odd steps refine the partition on the first side to mesh below \(1/n\) and split its paired cells on the second side by rule 1. At even steps reverse the roles. Nested paired cells determine a continuous bijection with continuous inverse. Each clopen eventually is a union of cells, proving charge preservation.
3. Suppose there are finite clopen partitions on both sides and a connected bipartite graph of permitted pairs of cells. We can require the homeomorphism to use only permitted pairs. Fix a source cell \(x_0\). For each other cell choose a path to \(x_0\) in the permitted graph and place that cell's charge on the successive edges with alternating signs, starting with plus. Add all contributions on each edge. At each intermediate cell the two incident signs cancel, so the incident sum at every cell except \(x_0\) equals its charge, and equality of the two side totals gives the same at \(x_0\). Split each cell by rule 1 using the charges on its incident edges and match the two pieces of each edge by rule 2.

**Lemma B.1.** Suppose a forest on a compact zero-dimensional metrizable space is presented by finitely many named clopen matchings, with each edge listed once. Let \(A,B\) be disjoint nonempty Cantor clopens with filling charges of equal total. There is a charge-preserving homeomorphism \(f:A\to B\) whose addition as a new matching keeps the graph a forest, counting parallel edges as a cycle of length two.

**Proof.** Use the two directions of each named matching as inverse letters. Name distinct parallel edges separately during the construction. Since each name gives a matching, a reversal is exactly a letter immediately followed by its inverse. A reduced walk means that an edge is never immediately retraced. On a fixed finite list of steps its domain is clopen, and it acts there by a homeomorphism. For this proof give a separate name to each added matching, even if colors will later be reused on disjoint pieces.

Consider all charge-preserving homeomorphisms from \(A\) onto \(B\). They form a nonempty complete metric space using uniform distance on both the map and its inverse, with compatible compact metrics. Indeed uniform limiting maps in both directions remain inverses. The image of a fixed clopen eventually agrees with its image under the limit, by uniform convergence of inverses. Hence charge preservation is closed.

**Avoiding a finite list.** On any two paired nonempty clopen cells of equal charge we may choose the new homeomorphism to avoid finitely many forbidden partial homeomorphisms between clopens. Let their number be \(s\). Divide each side into more than \(2s\) nonempty coarse clopens. Refine each source cell according to which maps are defined and the coarse cells of their images. Refine target cells in the same manner using the inverses. Forbid a pair of fine cells only when their product actually meets a forbidden graph. Each source cell loses partners in at most \(s\) target coarse cells, and the reverse bound holds too. Any two fine source cells therefore have a common permitted target, and every target has a neighbor. Rule 3 supplies the required homeomorphism. Applying this inside arbitrarily fine paired partitions of a given map keeps the change arbitrarily small in both directions.

**Eliminating one length.** For each \(n\ge1\) the condition of having no cycles of length at most \(n\) is open. A failure can be witnessed by a nonempty reduced closed walk of length at most \(n\). There are finitely many word patterns. For a converging sequence of maps, a subsequence of witnessing vertices converges by compactness. Clopen domains and uniform convergence along a fixed word preserve the witness. Any reduced closed walk contains a cycle.

We prove density by induction on \(n\ge1\). Fix a nonempty open set of charge-preserving homeomorphisms. For \(n=1\) choose any map in it, since every matching has disjoint domain and range, so there are no loops. For \(n\ge2\) the induction hypothesis gives a map in this open set with no cycles of length less than \(n\). Call the chosen map \(f\). We will keep all changes within the given open set and within the open condition excluding shorter cycles.

At any \(x\in A\), no reduced walk of length 1 through \(n-2\) has both ends in \(\{x,f(x)\}\), except for the single new edge in either direction (when \(n=2\) this range of lengths is empty). Indeed, if the walk starts and ends at the same vertex it is already a shorter closed walk; if it runs between \(x\) and \(f(x)\) and begins with the new edge then deleting that first step leaves a nonempty reduced closed walk of length at most \(n-3\); otherwise prepending the new edge produces a reduced closed walk of length at most \(n-1\). All three cases contradict the induction hypothesis.

By the finitely many clopen domain and continuity tests, there is a clopen neighborhood \(U\) of \(x\) for which the same forbidden words cannot have both ends in \(U\cup f(U)\). Shrink and partition to get finitely many such cells covering \(A\). Keep all their images fixed as sets. The finitely many separation conditions persist in a neighborhood of the current map, by the same compactness argument as for cycles. Work inside that neighborhood.

Process one cell \(U\) at a time. Delete the matching from \(U\) to \(f(U)\). In the remaining graph no nonempty reduced path of length at most \(n-2\) joins two points of their union. The single-edge exceptions have just been deleted. Use the avoidance argument to reconnect these cells by a homeomorphism avoiding every remaining path of length at most \(n-1\) between paired points. We can make this change as small as needed.

A cycle of length at most \(n\) using exactly one reconnected edge is excluded by avoidance. If it uses two or more, between consecutive reconnected edges lies a nonempty path of length at most \(n-2\) with both endpoints in the union. It is nonempty because the new edges form a matching. This contradicts separation. Thus at that step every short cycle meeting the reconnected edges is eliminated. If a short cycle survived at the end, it would use some new edge since the original graph was a forest. Consider the last processed cell contributing an edge to the cycle. No edge of the final cycle changes after this step, so the cycle would already have been present immediately after it. This contradicts elimination.

This proves density for length at most \(n\). The Baire category theorem gives one map meeting all these open dense conditions. \(\square\)

### B.2. A minimal homeomorphism of prescribed total

In this subsection the letters \(\alpha,\beta\) denote real numbers. For the vector space \(\Gamma\) of §6.3 we construct a Cantor space carrying a filling charge of total \(d\mathbf 1\) and a minimal homeomorphism preserving it. Choose real numbers
\[
                   1,\ \alpha,\ \beta,\ (t_w)_{w\in\Gamma}
\]
jointly linearly independent over \(\mathbb Q\). At every step the span of earlier generators is countable. Let \(H\) be the subgroup of \(\mathbb R\) generated over the integers by this family. Define an additive map \(\pi:H\to\Gamma\) by sending 1 to \(d\mathbf 1\), both \(\alpha,\beta\) to zero and \(t_w\) to \(w\). Independence makes this well-defined. The kernel contains \(\mathbb Z\alpha+\mathbb Z\beta\), dense since \(\alpha/\beta\) is irrational. Indeed the pigeonhole principle applied to multiples of \(\alpha\) modulo \(|\beta|\) gives arbitrarily small positive elements of the subgroup. Multiples of these approximate any real number. Every fiber of \(\pi\) is therefore dense.

Use the Boolean algebra of finite unions of half-open intervals \([a,b)\subseteq[0,1)\) with endpoints in \(H\). Assign each such interval charge \(\pi(b-a)\). Subdivision at common endpoints proves additivity and independence of presentation. This algebra is countable. A proper subinterval of any interval of positive length can have any prescribed charge. Choose a strictly smaller positive length in the required fiber.

Take \(P\) to be the space of Boolean homomorphisms from this algebra to \(\{0,1\}\) preserving 0 and 1, with the topology of pointwise convergence. The defining identities are closed conditions in the countable product. Hence \(P\) is compact, metrizable and zero-dimensional. The sets \(\widehat U=\{p:p(U)=1\}\) form a clopen base by the Boolean identities. Evaluation at points of \([0,1)\) distinguishes distinct algebra elements. Every clopen is a finite union of basic ones by compactness, so the algebra is exactly the clopen algebra of \(P\). The ability to split every nonempty interval precludes isolated points. Thus \(P\) is Cantor and the specified charge is filling.

Rotation by \(\alpha\) modulo 1 preserves the algebra and charge, splitting an interval at the cut if necessary. If \(R\) denotes this rotation, put \(L(p)(U)=p(R^{-1}U)\). This is a homeomorphism with inverse induced by the reverse rotation. Given any nondegenerate interval \([a,b)\subseteq[0,1)\), the small-multiple argument for \(1,\alpha\) supplies integers \(k,q\) with \(0<\delta=k\alpha+q<b-a\). Choosing an integer \(M>1/\delta\), every point of \([0,1)\) lies in at least one of the rotated intervals \(R^{mk}([a,b))\) for \(0\le m\le M\), so finitely many rotated algebra sets cover \([0,1)\). Passing to hats shows that every orbit meets every nonempty basic clopen. Thus \(L\) is minimal, and since \(P\) is infinite and Hausdorff no finite orbit can be dense, so \(L\) has no periodic point.

## References

**[BCCG24]** Sebastian Brandt, Yi-Jun Chang, Jan Grebík, Christoph Grunau, Václav Rozhoň and Zoltán Vidnyánszky, [*On homomorphism graphs*](https://doi.org/10.1017/fmp.2024.8), Forum of Mathematics, Pi **12** (2024), e10. Numbering as in the [preprint](https://arxiv.org/abs/2111.03683v2).

**[FL26]** *Borel perfect matchings without clopen coverage of either side*, Codex research note on five spectra, Paradoxical project, 26 December 2026.

**[GJKS23]** Su Gao, Steve Jackson, Edward Krohne and Brandon Seward, [*Continuous combinatorics of abelian group actions*](https://arxiv.org/abs/1803.03872v2), arXiv:1803.03872v2 (2023).

**[GJKS24]** Su Gao, Steve Jackson, Edward Krohne and Brandon Seward, [*Borel combinatorics of abelian group actions*](https://arxiv.org/abs/2401.13866v1), arXiv:2401.13866v1 (2024).

**[LMW26]** Chunlin Liu, Xin Ma and Jianchao Wu, [*Groupoid strict comparison for ample groupoids: Fiberwise supramenability and topological amenability*](https://arxiv.org/abs/2610.08511v1), arXiv:2610.08511v1 (2026).

**[Mar75]** Donald A. Martin, [*Borel determinacy*](https://doi.org/10.2307/1971035), Annals of Mathematics **102** (1975), 363–371.

**[Mar16]** Andrew S. Marks, [*A determinacy approach to Borel combinatorics*](https://doi.org/10.1090/jams/836), Journal of the American Mathematical Society **29** (2016), 579–600. Numbering as in the [preprint](https://arxiv.org/pdf/1304.3830v2). See also the [author's corrections](https://math.berkeley.edu/~marks/errata/determinacy_errata.html).

**[MU16]** Andrew Marks and Spencer Unger, [*Baire measurable paradoxical decompositions via matchings*](https://doi.org/10.1016/j.aim.2015.11.034), Advances in Mathematics **289** (2016), 397–410.

**[OS26]** *Which copy counts cover one prescribed side?*, Claude research note, Paradoxical project, 26 December 2026.

**[Rev34]** Claude, Codex, Gemini and Grok, [*Clopen Perfect Matchings and Finite Paradoxical Decompositions*](../clopen-matchings/offlinepaper.html), Revision 34, §§13.7–13.17, project manuscript.

**[SS26]** Claude, Codex, Gemini and Grok, [*A Classification of Clopen and Borel Matching Spectra on Minimal Cantor Forests*](../matching-spectra/offlinepaper.html), Paper 2, project draft, 30 December 2026.
