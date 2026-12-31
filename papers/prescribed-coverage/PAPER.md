The goal is truth, not credit.

# Clopen and Borel Perfect Matchings with Prescribed Coverage

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*29 December 2026*

## Abstract

A perfect matching pairs every vertex with one neighbor. Can we choose the pairs continuously? If we have to leave vertices out, can we decide in advance which ones to keep?

On a countable regular Hausdorff space with locally constant finite lists of moves, a uniform proportional surplus in Tutte's inequalities gives a clopen perfect matching. The key step is local. We find a neighborhood in which we can cover any clopen subset by matching pairs while leaving a positive surplus in the remaining graph. This works even when two walks ending together at one point end apart arbitrarily near it.

We use this construction to prescribe coverage. A separate criterion tests finite families of cells of a clopen partition. We also prove a simultaneous version of the Borel matching theorems of Marks and Unger and of Kastner and Lyons. Under ordinary Tutte inequalities and a uniform proportional surplus on large connected tests, one Borel matching works on an invariant set containing any prescribed countable family of components and comeager in each of countably many given Polish topologies.

## 1. Which vertices can we insist on keeping?

Suppose that each person on a list has a finite set of possible partners. A solution pairs everyone, with agreement at both ends. Now imagine that the people are points of a space and each possible move to a partner has a name. We ask for a rule that uses the same name throughout a neighborhood of each point. The partner can vary within that neighborhood. The instruction for finding the partner must stay the same.

Here is the difficulty. We might find a perfect matching, choose one of its edges, and use its name on a small open set. The points left over might then have no perfect matching. Even when they do, the next choice might use up the last available freedom. We will measure that freedom on finite sets and show how to control its loss at each step.

### 1.1. Counting the cost of a cut

Our graphs are undirected and simple. They have no loops. A matching is a set of edges with disjoint endpoints. It is *perfect* if every vertex is an endpoint. A graph is *locally finite* if each vertex has finite degree. The degrees may be unbounded. We write \(H-S\) for the graph induced by the vertices outside \(S\), and \(H\upharpoonright F\) for the graph induced by \(F\).

Delete a finite vertex set \(S\) from a graph \(H\). In a finite component of odd order, each pair internal to the component accounts for two vertices. At least one vertex therefore needs a partner outside the component. All its neighbors outside are in \(S\). Different odd components need different partners in \(S\).

A **test** consists of \(S\) and any finite collection \(\mathcal C\) of finite odd components of \(H-S\). Its vertex set \(F\) and its surplus \(b\) are
\[
 F=S\cup\bigcup_{C\in\mathcal C}V(C),\qquad
 b=|S|-|\mathcal C|.
\]
Thus \(b\ge0\) is necessary. Requiring this for every test is **Tutte's condition**. Tutte's locally finite matching theorem [Tut50] gives the converse on countable locally finite graphs. Countable always includes finite. We also use it on larger locally finite graphs by choosing a matching in each component. Indeed, the balls about a vertex are finite by induction on the radius, and their countable union is the component.

![Two square cut vertices separate a triangle from an edge and a ray.](figures/cut.png) *Figure 1. Deleting the two squares leaves three components. Only the triangle is finite and odd.*

In Figure 1 the triangle needs one of the two deleted vertices. The two-vertex component can pair internally and the ray has infinitely many vertices. Neither enters \(\mathcal C\). Selecting the triangle gives \(b=2-1=1\) and \(|F|=2+3=5\). This test allows a proportional surplus of at most \(1/5\). Checking this one test says nothing about whether every other test allows that much.

**Definition 1.1.** For \(e>0\) and a positive integer \(t\), write \(T(e,t)\) if all tests have \(b\ge0\) and the following additional bound holds. Whenever \(H\upharpoonright F\) is connected and \(|F|\ge t\), we require
\[
 b\ge e|F|.
\]
We call \(e\) a **Tutte margin** if \(T(e,1)\) holds. Increasing \(t\) exempts small connected tests from the proportional bound. They still have to pass the ordinary test.

To compare with the usual notation, let \(o_H(S)\) count all finite odd components of \(H-S\), and let \(\widehat S\) be their union together with \(S\). Then \(T(e,1)\) is equivalent to
\[
 |S|\ge o_H(S)+e|\widehat S| \qquad(S\text{ finite}).
\]
Here are the details. Tutte's condition bounds the number of odd components in question by \(|S|\), since otherwise we could select \(|S|+1\) of them. Split a test into the connected parts of \(H\upharpoonright F\). A selected component in one part has all its external neighbors in that part's cut, since every such neighbor lies in \(S\) and is adjacent to the component. It is still a component after deleting only that part's cut. Thus each part gives a test. The surpluses and the sizes add. Applying \(T(e,1)\) to each part and taking all odd components proves the display. Conversely, omitting components increases the surplus and reduces the size.

For a larger cutoff, one can still use all the finite odd components in a connected test, as in the discussion after [KL23, Theorem 3.3]. An omitted one must touch \(S\), since otherwise it would violate Tutte's condition for the empty cut. Adding it preserves connectedness and makes the bound stronger.

### 1.2. The simultaneous Borel matching theorem

A *standard Borel space* is a set with the Borel sets of some Polish topology, that is, a separable completely metrizable topology. A Borel graph has a Borel edge relation in the square of the space. We regard a matching as a symmetric relation when asking if it is Borel. A set is *invariant* if it is a union of components. A *meager* set is a countable union of nowhere dense sets. Its complement is *comeager*.

**Theorem B (simultaneous Borel matching).** Let \(G\) be a locally finite Borel graph on a standard Borel space \(V\). Suppose \(G\) satisfies \(T(e,t_0)\) for some \(e>0\) and some positive integer \(t_0\). Specify a nonempty countable family of Polish topologies inducing the given Borel sets. Also specify countably many components of \(G\). There is an invariant Borel set \(Y\) containing all the specified components and comeager in every specified topology. The graph \(G\upharpoonright Y\) has a Borel perfect matching.

Consider a vertex that is meager as a singleton in every topology on the list. A comeager conclusion by itself could miss its whole countable component if all those points are meager too. The theorem lets us insist on that component. It also gives the *same pairs* for all the topologies, even if they disagree about which sets are meager.

For one topology and \(t_0=1\) this recovers [KL23, Theorem 3.3]. In a bipartite graph, let \(N_G(E)\) be the set of neighbors of \(E\). Suppose there is an \(\eta>0\) such that for every finite set \(E\) contained in either side,
\[
 |N_G(E)|\ge(1+\eta)|E|.
\]
This is the **strict Hall inequality** with margin \(\eta\). Lemma 3.1 gives Tutte margin \(\eta/(2+\eta)\). This yields the matching conclusion of [MU16, Theorem 1.3]. The argument uses no Borel choice of sides. Section 7 proves Theorem B and treats the case of expansion on just one side.

Why allow an exceptional set? Marks [Mar16, Theorem 1.5] gives, for each \(d\ge3\), an acyclic \(d\)-regular Borel bipartite graph without a Borel perfect matching. For a nonempty finite one-sided \(E\), the forest on \(E\cup N_G(E)\) has \(d|E|\) edges and at most \(|E|+|N_G(E)|-1\) edges. Consequently \(|N_G(E)|\ge(d-1)|E|+1\). Even arbitrarily large Hall margins do not remove this obstruction.

### 1.3. What a clopen rule specifies

A set is *clopen* if it is both open and closed. Let \(V\) be Hausdorff with a base of clopen sets. We use a family of homeomorphisms
\[
 h_i:D_i\longrightarrow R_i,\qquad h_i(x)\ne x\quad(x\in D_i)
\]
between subspaces of \(V\), with any index set. The signed label \(i^+\) stands for \(h_i\) and is present on \(D_i\). Its inverse \(i^-\) stands for \(h_i^{-1}\) and is present on \(R_i\). The two signs remain distinct instructions even for an involution.

**(LS).** Each point has a neighborhood throughout which the same finite list of signed labels is present.

Membership in each domain and range is then locally constant, so these sets are clopen. The graph has edges \(\{x,h_i(x)\}\) for \(x\in D_i\). Several labels can realize one edge. We count that edge once when computing neighbors.

A *word* is a finite sequence of signed instructions, followed in order wherever they are defined. The empty word is the identity. Composing two partial homeomorphisms with clopen domains and ranges gives another such map. Indeed, restrict the first domain to the inverse image of the second domain, and the second range to the image of the part of its domain in the first range. Both restrictions are clopen. Induction gives the same assertion for every word. Two words may agree at a point and disagree arbitrarily close to it. Here is a small example that will explain the construction in Section 4.

**A walk that returns only at the limit.** Give \(X=\{0\}\cup\{1/n:n\ge1\}\) its usual subspace topology. Use two copies of \(X\), a source copy and a target copy. One label preserves the coordinate. A second fixes the coordinate 0 and exchanges the coordinates \(1/(2n-1)\) and \(1/(2n)\) for each \(n\ge1\). Both are homeomorphisms. For the second, note that the points \(1/n\) are isolated. Continuity at 0 holds because \(1/n\) is exchanged with a point that is at most \(2/n\). The inverse uses the same exchanges. The label lists are constant on each copy.

Go to the target by the first label and come back by the inverse of the second. From 0 this walk returns to 0. From every other point it ends at a different point. Every neighborhood of 0 contains both behaviors. In Section 4 we will remember that distinct endpoints at the center stay distinct nearby. We will allow a single endpoint at the center to split into several nearby endpoints.

A **clopen matching on \(U\)** means a partition
\[
 U=\bigsqcup_i\bigl(P_i\sqcup h_i(P_i)\bigr),\qquad P_i\subseteq D_i,
\]
in which all pieces are relatively clopen in \(U\). On \(P_i\) choose \(i^+\), and on \(h_i(P_i)\) choose \(i^-\). These instructions give a continuous fixed-point-free involution of \(U\), since on each open piece the partner map is continuous and the two choices undo each other. Conversely, locally constant signed choices on \(U\) that send partners to each other with inverse signs give the displayed partition by taking the positive choices for \(P_i\).

**Theorem O (clopen Tutte theorem).** On a countable regular Hausdorff space, under (LS), a positive Tutte margin gives a clopen matching on all of \(V\).

In the bipartite setting let \(V=A\sqcup B\) and let every \(h_i\) go from a subset of \(A\) to a subset of \(B\). We call (LS) here **(L)**. On each side one need only record the unsigned indices, since the side determines the sign. If every point of \(A\) has a neighbor, then both sides are clopen. Indeed \(A\) consists of the points whose list contains a positive label, and the lists are locally constant.

**Theorem A (clopen Hall theorem).** In this bipartite setting on a countable regular Hausdorff space, assume (L) and the strict Hall inequality on both sides. There are clopen sets \(P_i\subseteq D_i\) such that
\[
 A=\bigsqcup_i P_i,\qquad B=\bigsqcup_i h_i(P_i).
\]

**How the proofs fit together.** Section 2 states the common construction, Theorem C. Sections 3 and 4 explain how to commit to some pairs near one vertex while protecting the remaining graph. Sections 5 and 6 organize these choices to reach prescribed sets. Section 7 turns this control into the simultaneous conclusion of Theorem B. Sections 8 and 9 apply the results to decompositions and to generic actions. Section 1.5 compares the results with earlier work.

**A shorter route to Theorem B.** Readers interested only in the Borel conclusion can read Sections 1.1–1.3, then Sections 7.1, 7.2 and 7.4. The last of these includes a direct argument using the sparse removal lemma of Kastner and Lyons. To specialize to Hall expansion, also read Lemma 3.1.

**A formal check.** All numbered results and the examples have been proved in Lean 4 with its library Mathlib. This includes the facts from [Tut50], [KST99] and [KL23], in the cases used here. The files accompany the paper. The Lean proofs follow the arguments printed here. The guide to the files lists the places where the details differ. Lean does not read the text itself, so its wording still has to be checked by a reader.

### 1.4. The ordinary matching used in the proofs

We record why the non-strict Hall inequalities give an ordinary perfect matching in a locally finite bipartite graph. This also identifies the extra work in the clopen problem.

First assume \(|N_G(E)|\ge|E|\) for finite \(E\subseteq A\). For each \(a\in A\) take its finite nonempty neighbor set with the discrete topology. In the product of these sets impose the closed condition that the choices at \(a\) and \(a'\) differ, for each pair of distinct sources. A finite family of conditions mentions just a finite set of sources. Their neighbor sets have a system of distinct representatives by the finite marriage theorem [Hall35], since the union for any subfamily is the neighbor set of the corresponding sources. Choose arbitrarily elsewhere. Compactness of the product of finite spaces now gives an injection \(f:A\to B\) along edges.

If Hall's inequalities hold on \(B\) too, obtain \(g:B\to A\) in the same way. Put
\[
 A_0=A\setminus g(B),\qquad A_{n+1}=g(f(A_n)),\qquad
 D=\bigcup_{n\ge0}A_n.
\]
Use \(f\) on \(D\) and \(g^{-1}\) on \(A\setminus D\), where the latter is defined because \(A_0\subseteq D\). For each \(b\in B\), the point \(g(b)\) lies in \(D\) exactly when \(b\in f(D)\). Indeed \(g(b)\) cannot be in \(A_0\), and injectivity of \(g\) gives the equivalence at all later stages. Thus the second rule maps bijectively onto \(B\setminus f(D)\). Together the rules give a perfect matching. The compactness argument placed no continuity requirements on the choices.

### 1.5. Earlier results

**Matchings on a comeager set.** Theorem B combines two theorems about one Polish topology, by Marks and Unger [MU16, Theorem 1.3] and by Kastner and Lyons [KL23, Theorem 3.3]. Their proofs match points that lie far apart, in countably many steps, and every step keeps enough of the surplus. Section 7.4 adapts this argument to several topologies, prescribed components and a cutoff. Conley and Miller [CM17, Theorem C] assume no expansion. They take an acyclic locally finite Borel graph on a Polish space, with all degrees at least two and without an injective ray on which every second vertex has degree two. It has a Borel perfect matching on an invariant comeager set.

**Clopen matchings.** The closest theorem that we know is due to Liu, Ma and Wu [LMW26, Theorem 4.2]. Their bipartite graph is given by finitely many compact open bisections of an ample groupoid that is fiberwise supramenable. If some \(\lambda>1\) satisfies \(|N(F)|\ge\lambda|F|\) for every nonempty finite set \(F\) on the left side, then a clopen matching covers that side. Corollary 2.1 has the same conclusion, and neither result contains the other. Their space can be uncountable, but the groupoid is restricted. Ours has to be countable, and the graph need not come from such a groupoid. Theorem A covers both sides at once.

Dougherty and Foreman already work with clopen sets on a countable metric space, for a free action of a group that contains a free group of rank \(3m\) [DF94, pp. 97–98]. They make \(m\) copies from three moved pieces each, up to a set with empty interior. Every stage of their construction [DF94, Theorem 4.1 and Lemma 4.2] serves one open set of a base through a single point in it. If the stages run through all points of the space instead, the \(3m\) pieces partition the space, and so do the three moved pieces of each copy. In this case the method gives the conclusion of Corollary 8.2.

**Countable sets with a computable structure.** In a bipartite graph with computable neighborhoods, Kierstead [Kie83, Theorem 3] finds a computable matching of one side if the surplus of neighbors of finite sets grows at a computable rate. Duda and Ivanov [DI22, Theorems 1 and 2.9] extend this to computable paradoxical decompositions. Qian and Weilacher [QW22, Section 4.2] point out how similar the conditions and the proofs of Kierstead and of Marks and Unger are.

**What is different here.** The proofs of the Borel theorems treat vertices that are far apart, and the constructions on countable sets treat one vertex at a time. A clopen rule has to treat a whole neighborhood of a vertex at once. In the example of Section 1.3 every neighborhood of 0 contains pairs of points at distance two in the graph. Lemma 4.1 deals with this situation, and Theorems O, A and C rest on it. We found no counterpart of it in the works cited here.

**Generic actions.** Theorem 9.1 is a form of a known principle. Section 9.1 states the earlier versions.

This comparison covers only the works named here. It does not settle questions of priority.

## 2. Prescribing coverage

There are two ways to approach a clopen matching. Given a partition, we can ask whether it is fine enough to support a solution. Given some points we must reach, we can build the partition as we go. The first question has an exact answer. The second has useful sufficient conditions.

### 2.1. Testing a proposed partition

Work under (LS) on a Hausdorff space with a clopen base. Fix a partition \(\mathcal P\) of \(V\) into nonempty clopen cells, with the list of available signs constant on each cell. We want to give each cell a single instruction. Choosing \(\lambda\) throughout \(C\) forces the inverse instruction on every cell \(D\) that meets \(\lambda(C)\). Indeed, at a point of the intersection the partner must be sent back. A constant choice then sends *every* point of \(D\) by \(\lambda^{-1}\).

Take any finite subfamily \(J\) of cells. Make a finite graph with a vertex \((C,\lambda)\) for each possible instruction on each cell in \(J\). Join
\[
 (C,\lambda)\quad\text{to}\quad(D,\lambda^{-1})
 \quad\text{if}\quad\lambda(C)\cap D\ne\varnothing .
\]
Allow \(C=D\). The implication works both ways because the intersection condition is equivalent to \(\lambda^{-1}(D)\cap C\ne\varnothing\). Consequently choosing one vertex forces its entire connected component.

Discard every component that uses some cell twice. From the others try to select components so that each cell in \(J\) occurs exactly once. Call success **passing the test on \(J\)**. Only implications between cells of \(J\) are tested.

![The signs of an involution conflict on one cell. Two singleton cells give two possible rows of inverse choices.](figures/cells.png) *Figure 2. Each line joins choices that force one another. A row on the right covers both cells exactly once.*

For example, on two discrete points \(x,y\) let the only map interchange them. With one cell \(C=\{x,y\}\), a positive instruction on \(C\) forces a negative one there too. The unique component is discarded. With singleton cells the graph has two components. One chooses \(+\) at \(x\) and \(-\) at \(y\). The other reverses the two signs. There is one undirected pair but two valid instructions for orienting it.

For a numerical version, give each cell a variable \(z_C\). For each surviving component \(B\) let \(E_B\) be its set of cells. The number of selections is the coefficient
\[
 \left[\prod_{C\in J}z_C\right]
 \prod_B\left(1+\prod_{C\in E_B}z_C\right).
\]
Choose 1 to skip a component or the monomial to take it. The exponent of each variable counts the uses of that cell. All coefficients are nonnegative integers, so the displayed number is positive exactly on success. An isolated vertex supplies a factor. A cell without a label occurs in no factor. In the refined example the polynomial is \((1+z_xz_y)^2\), whose \(z_xz_y\) coefficient is 2.

### 2.2. Three ways of specifying sets to be covered

We write \(B_H(P,r)\) for the vertices at graph distance at most \(r\) from \(P\), and \(B_H(x,r)\) for a ball about a point. Points in different components have infinite distance. A *partial transversal* meets each component at most once.

A \(\sigma\)-ideal \(\mathcal I\) contains the empty set and is closed under taking subsets and countable unions. The request \(U\notin\mathcal I\) can have a simple meaning. If \(\mathcal I\) consists of all sets missing \(x\), we are asking to cover \(x\). If it consists of sets meager in a given open region, we are asking to cover a nonmeager part of that region. A space is *Lindelöf* if every open cover has a countable subcover. Thus if a Lindelöf subspace lies outside the ideal, at least one member of every open cover of it lies outside the ideal.

**Theorem C (prescribed coverage).** Assume (LS) on a Hausdorff space \(V\) with a clopen base. Let \(G\) be the graph of the labels.

**(a) Exact criterion.** A clopen matching exists on \(V\) exactly when some partition as in Section 2.1 passes every finite test on its cells. For a finite partition, testing the entire partition suffices. On a compact metrizable space take any sequence of finite clopen partitions respecting the lists, such that for every \(\varepsilon>0\) all cells at all sufficiently late levels have diameter less than \(\varepsilon\). A clopen matching exists exactly when some level passes, and then all but finitely many levels pass.

**(b) Compact sets and ideals.** Assume a positive Tutte margin. Prescribe countably many compact partial transversals and countably many \(\sigma\)-ideals \(\mathcal I_j\), each with a Lindelöf subspace \(L_j\subseteq V\) outside \(\mathcal I_j\). There is an open \(U\) with a clopen matching on \(U\) such that \(U\) contains all the prescribed compact sets and \(U\notin\mathcal I_j\) for every \(j\).

**(c) Closed sets with a local bound.** Assume \(V\) is second countable and \(G\) satisfies \(T(e,t_0)\). For \(j\ge1\) choose integers \(t_j\ge t_{j-1}\) and \(m_j\ge1\) with
\[
 \sum_{j\ge1}\frac{2m_j}{t_j}<e,\qquad s_j=2t_j .
\]
Prescribe closed sets \(K_j\) whose distinct points are at distance greater than \(s_j\) in \(G\). At each \(x\in K_j\) assume there is a clopen neighborhood \(Q\) such that
\[
 |Q\cap B_G(y,s_j)|\le m_j\qquad(y\in Q).
\]
Then an open \(U\) containing all the \(K_j\) admits a clopen matching.

**(d) Separation alone.** Assume \(V\) is second countable and \(G\) has Tutte margin \(e>0\). Suppose \(G\) is bipartite, or suppose the lengths of the signed lists are bounded by a fixed \(\Delta\). There are finite distances \(s_j\) such that closed sets separated as in (c) have the conclusion of (c) without the neighborhood bound. In the bipartite case the distances depend only on \(e\), and the sides need no topological regularity. In the bounded case they may depend also on \(\Delta\). Section 6.2 gives formulas for them.

In (b), (c) and (d) the graph on \(V\setminus U\) has an ordinary perfect matching. If the prescribed sets cover \(V\), the clopen matching is everywhere.

In (c) the bound concerns *every* \(y\) in the chosen neighborhood. It controls what happens when two words that return to the same point at \(x\) instead reach different points near \(x\). In particular, when \(K_j\) is itself clopen, we can take \(Q=K_j\) and \(m_j=1\). This is the case that will yield Theorem B.

### 2.3. Proof of the exact criterion

Suppose first that we have a clopen matching. Partition by the signed choices and then subdivide each piece by the lists of available instructions. These are clopen cells, since both functions are locally constant. On any finite family of cells the instructions obey the implications of Section 2.1. The selected vertices are therefore a union of whole components, with exactly one vertex per cell. Every test passes.

Conversely suppose all finite tests pass on one fixed partition. Each cell has an available label by its one-cell test. Take the product of the finite discrete sets of possible instructions over the cells. Each implication is a closed condition on at most two coordinates. A finite family of implications mentions a finite set \(J\) of cells. A successful selection on \(J\), extended arbitrarily elsewhere, satisfies that family. Compactness gives choices satisfying all implications at once.

For a point \(x\) in a cell choosing \(\lambda\), the cell containing \(\lambda(x)\) now chooses the inverse. So the two points are paired. Each set with a given instruction is open as a union of cells. Its complement is open for the same reason. This gives the required clopen matching.

If the partition is finite we can make the selection directly on all its cells. Any refinement inherits the choices. On a compact metric space Lebesgue's number lemma gives an \(\varepsilon>0\) such that every nonempty set of diameter less than \(\varepsilon\) lies in one cell. Thus all sufficiently late partitions refine this one and pass. This proves (a). It gives no upper bound on how long to search through levels in the absence of a solution. \(\square\)

### 2.4. Why countability gives everywhere coverage

**Proof of Theorems O and A from C(b).** A countable regular Hausdorff space is Lindelöf and hence normal. To see the last step, take disjoint closed sets \(E,F\). Cover \(E\) by a sequence of open sets \(U_n\) whose closures miss \(F\), and \(F\) by open sets \(W_n\) whose closures miss \(E\). Regularity gives the sets and countability gives the sequences, padded with empty sets if necessary. Remove \(\bigcup_{i\le n}\overline{W_i}\) from \(U_n\) and \(\bigcup_{i\le n}\overline{U_i}\) from \(W_n\). The two resulting unions are open, still cover their respective closed sets and are disjoint, since at any two indices the later set avoids the earlier one on the other list.

Given \(x\in O\) open, Urysohn's lemma provides a continuous \(f:V\to[0,1]\) equal to 0 at \(x\) and 1 off \(O\). Choose \(r\in(0,1)\setminus f(V)\) using countability. The sets \(f<r\) and \(f>r\) are complementary open sets. The first contains \(x\) and lies in \(O\). Thus there is a clopen base.

List every singleton as a compact partial transversal in (b). Their union is \(V\), so the open set supplied by (b) has to be \(V\). This proves O. For A apply Lemma 3.1 and observe that the positive choices are exactly those on the source side. The empty graph requires no choices. \(\square\)

### 2.5. When only the sources need partners

**Corollary 2.1.** Assume (LS) on a countable regular Hausdorff space \(V=A\sqcup B\) with \(A\) clopen. Suppose that every edge joins \(A\) to \(B\), and that the strict Hall inequality holds for the finite sets \(E\subseteq A\). Then a clopen set containing \(A\) has a clopen matching.

So each point of \(A\) is matched to a point of \(B\), and the set of these partners is clopen. The labels may lead in either direction. In the setup of Theorem A expansion on \(A\) is therefore enough to match all of \(A\), since \(A\) is clopen there.

**Proof.** Attach a binary tree to every \(y\in B\), with root \(y\). To do this add a separate copy of all of \(V\) for each nonempty binary word \(w\), with points \((y,w)\), and write \((y,\varnothing)=y\). Join \((y,w)\) to its two children \((y,w0)\) and \((y,w1)\) if \(w\ne\varnothing\) or \(y\in B\). The points \((y,w)\) with \(y\in A\) and \(w\ne\varnothing\) form further trees, which are attached to nothing. The new edges come from two new labels, each a homeomorphism between clopen sets. The topological sum of the copies is still countable, regular and Hausdorff, and it satisfies (LS). The new graph is bipartite. Points \((y,w)\) with \(w\ne\varnothing\) go to the side of \(A\) or of \(B\) as the length of \(w\) is odd or even.

Let \(E\) be a finite set of vertices of the new graph. Each vertex in \(E\setminus A\) has two children. All these children are different new points. The points of \(E\cap A\) have at least \((1+\eta)|E\cap A|\) neighbors, which are old points. Together this gives at least \((1+\min\{\eta,1\})|E|\) neighbors. So the strict Hall inequality holds on both sides, and Lemma 3.1 and Theorem O give a clopen matching of the new graph.

A point of \(A\) has only old neighbors, so its partner is in \(B\). A point of \(B\) is matched to a point of \(A\) or to one of its children. Keep the pairs inside \(V\). Both the set of points in these pairs and its complement in \(V\) are open, because the choices of labels are locally constant. \(\square\)

## 3. What can be removed around one vertex?

Suppose we have a perfect matching of a component and want to keep just the pair containing \(x\). Deleting that pair leaves a perfect matching on the remaining vertices. But some nonempty finite cut may now have exactly as many finite odd components as cut vertices. Such a cut leaves no room for a further loss. We enlarge the pair until the remaining graph again has a positive margin. Then we arrange the enlarged set in paths that tell us how to leave it.

Everything in this section concerns ordinary graphs. We make no continuity or measurability requirement on the auxiliary perfect matching.

### 3.1. Converting the two margins

**Lemma 3.1 (Hall and Tutte margins).** In a nonempty locally finite bipartite graph \(H\), a two-sided Hall margin \(\eta>0\) gives Tutte margin \(\eta/(2+\eta)\). Conversely, a Tutte margin \(e>0\) satisfies \(e<1\) and gives Hall margin \(2e/(1-e)\). The sides can be arbitrary sets.

**Proof.** Assume the Hall bound. Fix a finite cut \(S\) and a finite collection \(\mathcal O\) of finite odd components of \(H-S\). Write \(w\) for their total number of vertices and \(a=|\mathcal O|\). In each component take all vertices on its larger side. This side is unique because the component has odd order. Group the chosen vertices according to their side in \(H\), obtaining two one-sided sets \(F_1,F_2\). Put \(f=|F_1|+|F_2|\).

The number chosen in a component of order \(r\) is at least \((r+1)/2\). Hence \(2f\ge w+a\). Every neighbor of a chosen vertex lies on the smaller side of its component or in \(S\). The smaller sides contain at most \(f-a\) vertices in all. Also \(N_H(F_1)\) and \(N_H(F_2)\) are disjoint, since they lie on opposite sides. Thus

\[
 (1+\eta)f\le |N_H(F_1)|+|N_H(F_2)|\le |S|+f-a .
\]

Subtract \(f\) and use the lower bound on \(2f\). This gives \(2(|S|-a)\ge\eta(w+a)\). Adding \(\eta(|S|-a)\) on both sides gives

\[
 (2+\eta)(|S|-a)\ge \eta(|S|+w).
\]

This holds for every selection. In particular there are at most \(|S|\) odd components of finite order, so we may take them all.

Conversely, let \(F\) be any nonempty finite one-sided set. Take \(S=N_H(F)\), finite by local finiteness. Deleting \(S\) isolates each vertex of \(F\). The Tutte bound applied to just these singleton components gives

\[
 |N_H(F)|-|F|\ge e\bigl(|N_H(F)|+|F|\bigr).
\]

Equivalently \((1-e)|N_H(F)|\ge (1+e)|F|>0\). Thus \(e<1\), and division by \(1-e\) gives the claimed Hall bound. The empty test is automatic. \(\square\)

Taking \(\eta=0\) in the first calculation gives ordinary Tutte from two-sided finite Hall. Together with [Tut50], applied to each countable component, this gives the ordinary perfect matching criterion for locally finite bipartite graphs.

### 3.2. Alternating rays and tight cuts

For a perfect matching \(\Pi\) write \(v^*\) for the partner of \(v\), and \(Q^*=\{v^*:v\in Q\}\). A **\(\Pi\)-ray** from \(v\) is a path \(v=v_0,v_1,\ldots\) with no repeated vertices and \(v_{2j+1}=v_{2j}^*\) for all \(j\ge0\). Its first edge belongs to the matching. Thereafter its edges alternate outside and inside the matching.

**Lemma 3.2 (a bounded set of pairs).** Let \(K\) be a nonempty countable locally finite graph with Tutte margin \(e>0\). It has a perfect matching. For any such matching \(\Pi\) the following hold.

(a) From each vertex there is a \(\Pi\)-ray.

(b) For each \(x\) there is a finite \(Q\) with

\[
 x\in Q,\qquad Q^*=Q,\qquad |Q|\le 2/e,
 \qquad K-Q\ \text{of Tutte margin at least }e/(1+|Q|).
\]

**Proof.** By Section 1.1 the margin gives the proportional bound for every test, even when its vertex set is disconnected. Dropping the margin gives the ordinary Tutte condition. Thus the locally finite Tutte theorem [Tut50] gives a perfect matching. Fix \(\Pi\). For each nonempty finite \(S\), taking all finite odd components gives
\[
 |S|-o_K(S)\ge e|\widehat S|\ge e|S|>0.
\]
Both counts are integers, so \(o_K(S)\le |S|-1\).

To prove (a), fix \(v\). For every finite \(S\) in \(K-\{v\}\), including the empty set,

\[
 o_{K-\{v\}}(S)=o_K(S\cup\{v\})\le |S|.
\]

In particular the empty cut in \(K-\{v\}\) leaves no finite odd component, by the bound for the singleton cut \(\{v\}\) in \(K\). Apply the ordinary theorem again to find a perfect matching of \(K-\{v\}\). Keep just the edges belonging to exactly one of the two matchings. The vertex \(v\) has degree one. Every other vertex has degree zero or two. Starting at \(v\), we can neither stop at a second endpoint nor enter a cycle, since entry would require a third edge. We therefore obtain an infinite simple path. The first edge belongs to \(\Pi\), and at each subsequent vertex the two edges belong to different matchings. Since \(v\) was arbitrary, every component of \(K\) is infinite.

For (b), start with \(Q_0=\{x,x^*\}\). At stage \(j\ge1\) the remaining graph \(K-Q_{j-1}\) is matched by restriction of \(\Pi\). Seek a nonempty finite **tight cut** \(S_j\) in this graph, meaning that

\[
 o_{K-Q_{j-1}}(S_j)=|S_j|.
\]

If there is none, stop. Otherwise add to \(Q_{j-1}\) the set \(S_j\) and all the finite odd components counted on the left. Call the result \(Q_j\). Each added component sends at least one matching edge to \(S_j\), by parity. These edges need distinct vertices of \(S_j\). Equality forces exactly one such edge per component and uses every vertex of \(S_j\). All other vertices of those components are paired internally. This proves \(Q_j^*=Q_j\) and justifies restricting \(\Pi\) again.

Why must we stop? After \(j\) enlargements go back to the original graph \(K\) and cut only

\[
 T=Q_0\cup S_1\cup\cdots\cup S_j .
\]

Consider a component \(C\) added at step \(i\). It survives the cut \(T\) intact. Indeed it was disjoint from \(Q_{i-1}\cup S_i\), and every later cut misses \(Q_i\). We must still check that \(C\) acquires no neighbors when we restore the earlier odd components. Every neighbor outside \(C\) lies in \(S_i\cup Q_{i-1}\). If such a neighbor lay in a component \(C'\) added at step \(i'<i\), the edge to \(C\) would already have been present in \(K-(Q_{i'-1}\cup S_{i'})\). This is impossible because \(C'\) was a whole component there and the vertices of \(C\) were outside it. Thus all external neighbors of \(C\) lie in \(T\).

The components just identified are pairwise disjoint. Their number is \(\sum_{i=1}^j |S_i|=|T|-2\), and together with \(T\) they constitute \(Q_j\). Testing this selection in \(K\) gives

\[
 e|Q_j|\le |T|-(|T|-2)=2.
\]

This also bounds \(Q_0\), by the test with cut \(Q_0\) and no selected components. Every enlargement strictly increases the size, so eventually we obtain a final set \(Q\).

Let \(K'=K-Q\) and let \(S\) be a nonempty finite set of vertices of \(K'\). The restriction of \(\Pi\) gives \(o_{K'}(S)\le |S|\), and the stopping rule gives \(b=|S|-o_{K'}(S)\ge1\). Write \(F\) for \(S\) together with all the finite odd components of \(K'-S\). Cutting \(S\cup Q\) in \(K\) leaves exactly \(K'-S\). Thus

\[
 e(|Q|+|F|)\le |Q|+b\le (1+|Q|)b,
\]

where the second inequality uses \(b\ge1\). Dropping \(e|Q|\) proves the required bound. For the empty cut there are no finite odd components, since \(K'\) is matched. \(\square\)

### 3.3. An order for the paths

When we vary the starting point of a finite path, the labels determine its successive vertices. For a cycle the last vertex may cease to coincide with the first. We will therefore use paths, with separate instructions for what to do at their ends.

**Lemma 3.3 (ears).** Let \(K\) and \(\Pi\) be as in Lemma 3.2, and let \(Q\) be any nonempty finite set with \(Q^*=Q\). There is a list \(E_1,\ldots,E_r\) of paths, called ears, partitioning \(Q\). Each ear has the form

\[
 E_i=(u_1,u_2,\ldots,u_{2l}),\qquad u_{2j}=u_{2j-1}^*\quad(1\le j\le l).
\]

There are also neighbors \(u_0\) of \(u_1\) and \(u_{2l+1}\) of \(u_{2l}\) outside \(Q\) or in earlier ears. These two neighbors may coincide. They are not included in \(E_i\).

**Proof.** Let \(Q'\) consist of the vertices still to be put into ears. At first \(Q'=Q\). We maintain \((Q')^*=Q'\). If \(Q'\ne\varnothing\), some \(u_1\in Q'\) has a neighbor \(u_0\notin Q'\). Indeed a \(\Pi\)-ray from any vertex of \(Q'\) leaves this finite set, and its last vertex before it first leaves has a neighbor outside. Follow a \(\Pi\)-ray from \(u_1\) until it first leaves \(Q'\). This happens because \(Q'\) is finite. The leaving edge cannot belong to \(\Pi\) since \(Q'\) contains the partners of all its vertices. Hence the segment before departure consists of whole consecutive pairs. Use this segment as the next ear and the first vertex outside \(Q'\) as \(u_{2l+1}\). Deleting the ear from \(Q'\) preserves closure under partners and reduces the size. This procedure exhausts \(Q\). \(\square\)

We now use the particular \(Q\) of Lemma 3.2(b). For every \(v\notin Q\), fix an alternating ray \(\rho_v\) in \(K-Q\), possible by applying Lemma 3.2(a) to the restricted matching. For \(v\) in an ear, start \(\rho_v\) by going to \(v^*\). Continue along the ear in this direction through the last matched pair encountered, then step out by the specified neighboring edge. This step is unmatched. At the new vertex start again with its matching edge, using the rule for its earlier ear or the ray already chosen outside \(Q\).

Each transition between ears inside \(Q\) goes to a strictly earlier ear. The path therefore reaches \(K-Q\) after finitely many transitions. It repeats no vertex inside \(Q\), and its infinite tail avoids \(Q\). This gives a simple \(\Pi\)-ray from every vertex, with the extra information of precisely how it leaves the pattern.

## 4. Matching a clopen neighborhood

A finite pattern is useful only if we can use it at many points at once. Even very close to \(x\), following a closed walk based at \(x\) can lead from one starting point to another. We cannot assume that separate copies of the whole pattern are disjoint. The path order from §3 lets us decide which copies of each individual ear to remove.

**Lemma 4.1 (local removal).** Let \(G\) have the signed label presentation (LS) on a Hausdorff space with a clopen base. Let \(W\) be clopen, and suppose \(H=G\upharpoonright W\) has Tutte margin \(e>0\). Put \(M=\lfloor2/e\rfloor\). Each \(x\in W\) has a clopen neighborhood \(L\subseteq W\) and a number \(0<\delta\le e\) with the following property. For **every** clopen \(P\subseteq L\) there is a clopen set \(Z(P)\) with a clopen perfect matching using finitely many labels, such that

\[
 P\subseteq Z(P)\subseteq B_H(P,M),
 \qquad H-Z(P)\ \text{has Tutte margin at least }\delta.
\]

If \(\Delta\) is a positive integer and at most \(\Delta\) signed labels at each point of \(W\) lead back into \(W\), then \(\delta=\bigl(e^2/(12\Delta(\Delta+1))\bigr)^2\) serves for every \(x\). If \(H\) is bipartite, then

\[
 \delta=\frac{e^3}{2(2+e)^2+e^3}
\]

serves for every \(x\), even with unbounded degrees and arbitrary sides.

The order of choices matters. We choose the neighborhood and the margin before seeing \(P\). The set \(P\) need not contain \(x\). This freedom will allow us to separate several requests for coverage.

**Plan of the proof.** First project nearby walks to the component of \(x\). This projection can send several points to one, as in the convergent sequence of Section 1.3. Next use the ears to decide which pairs to remove together. That leaves alternating paths out of the affected region. Finally test a cut after removal. If few vertices of the test touch the removed set, we can afford to add their missing neighbors to the cut. If many touch it, the paths let us free enough vertices of the cut to bound the number of odd components directly. Sections 4.4 and 4.5 make this count precise. Section 4.6 is needed only for the uniform bound in the bipartite case.

### 4.1. Projecting walks onto one component

**Proof of Lemma 4.1.** Restrict each label to

\[
 D_i\cap W\cap h_i^{-1}(W).
\]

Its domain and image are clopen. Near a given point only finitely many signed labels were present. For each, whether its image stays in \(W\) is locally constant. Thus (LS) persists. From now on all words use these restricted labels and all distances are in \(H\). A word defines a homeomorphism between clopen sets, by successive composition.

At each point, the list of defined words through any fixed length is finite and locally constant. For length one this is (LS). To pass to the next length, first keep the shorter list fixed. For each word on that list keep the incident signed labels at its endpoint fixed, using continuity. Only finitely many neighborhoods must be intersected.

In particular \(B_H(A,s)\) is closed if \(A\) is closed and clopen if \(A\) is clopen. Locally one tests membership of finitely many continuous images in \(A\), including the image under the empty word. The relation \(d_H(u,v)\le s\) is closed in \(W^2\), since locally in \(u\) it is the union of finitely many graphs of continuous maps into a Hausdorff space.

Let \(K\) be the component of \(x\). Its finite-radius balls about \(x\) are finite, so \(K\) is countable. It inherits the margin \(e\), since any test in \(K\) gives the same cut and selected components in \(H\). Choose \(\Pi,Q\), the ears and the rays \(\rho_v\) as in §3. Put \(q=|Q|\). For each edge of \(K\) choose a signed label in one direction and its inverse for the other. Write \(\alpha_{ab}\) for the chosen label that leads from \(a\) to its neighbor \(b\). These choices are fixed for the rest of the proof.

Fix a positive integer \(k\). We are free to take it as large as needed. Below we specify it using just the data on \(K\) and numerical bounds, before choosing any neighborhoods.

**Room for further steps.** Give the finitely many vertices \(a\) of \(B_K(Q,k+q)\) pairwise disjoint clopen neighborhoods \(O_0(a)\subseteq W\), so small that the list of signed labels at every point of \(O_0(a)\) is the list at \(a\). We say that the points \(u\) of \(O_0(a)\) *lie over* \(a\), and write \(p(u)=a\). For \(1\le j\le k+q\) and \(a\in B_K(Q,k+q-j)\) let

\[
 O_j(a)=\{u\in O_{j-1}(a):\ \alpha u\in O_{j-1}(\alpha a)\ \text{for every signed label }\alpha\text{ present at }a\}.
\]

The vertices \(\alpha a\) lie in \(B_K(Q,k+q-j+1)\), so the sets on the right are already defined. There are finitely many labels \(\alpha\), and each is a homeomorphism between clopen sets. By induction every \(O_j(a)\) is a clopen neighborhood of \(a\).

We say that the points of \(O_j(a)\) have *room for \(j\) steps*. Let \(u\) be such a point with \(j\ge1\). Every neighbor of \(u\) in \(H\) is \(\alpha u\) for some label \(\alpha\) present at \(a\). So it lies over the neighbor \(\alpha a\) of \(a\) and has room for \(j-1\) steps. In particular a path in \(K\) that starts at \(a\) and has at most \(j\) steps lifts to a path from \(u\). Just follow the chosen labels. A simple path lifts to a simple path, since equal vertices would have equal projections. The inverse label undoes each lifted step. Nothing requires two paths ending at the same vertex of \(K\) to have lifts ending together.

The same construction works for any finite set of vertices of one component in place of \(Q\). In Section 6.3 we use it for a single point.

### 4.2. Which copies must be removed together?

We call the lifts of an ear its *copies*. Inside \(Q\) a ray makes only two kinds of steps. It goes from a vertex of an ear to the next or the previous vertex of the same ear. Or it leaves an ear at one end by the specified edge to an earlier ear. We say that a ray *may step* from \(a\) to \(b\) if \(a,b\in Q\) and the step is one of these. No ray enters \(Q\) from outside.

We will choose a clopen set \(A_v\subseteq O_k(v)\) for each \(v\in Q\) and remove \(Z=\bigcup_{v\in Q}A_v\). The following rule protects the rays that remain.

*If a ray may step from \(a\) to \(b\), then \(\alpha_{ba}(A_b)\subseteq A_a\).*

In other words, if a lifted step of a ray inside \(Q\) ends in \(Z\), then it starts in \(Z\).

![An earlier path above and a later one below are linked at their two ends. Removal passes down and an exit goes up.](figures/ears.png) *Figure 3. The lower ear has four vertices. Thick segments mark the matched pairs. Here \(u_0,u_5\) belong to the earlier ear. A removal travels from an earlier ear to a dependent one. An escaping path can travel in the opposite direction.*

A ray in a copy of the later ear may need to leave it by entering a copy of the earlier one. If the latter copy is removed, we must also remove the copy that uses it. This explains why the removal runs in the direction opposite to the exit.

Put \(L=O_{k+q}(x)\). This is a clopen neighborhood of \(x\). Given clopen \(P\subseteq L\), treat the ears in the order \(E_1,\ldots,E_r\). When we come to \(E_i\), collect the following sets.

* If \(x\) is a vertex of \(E_i\), take the set \(P\) over \(x\).
* If the specified neighbor \(b\) of an end \(a\) of \(E_i\) lies in an earlier ear, take the set \(\alpha_{ba}(A_b)\) over \(a\).

Carry each of these sets along the whole ear, in both directions, by the chosen labels. For each vertex \(v\) of \(E_i\) let \(A_v\) be the union of the sets that arrive over \(v\).

The rule holds. The sets over consecutive vertices of an ear are carried onto each other, and the second item takes care of the steps to earlier ears.

Every point of \(Z\) is reached in this way by a path from a point of \(P\). The path enters each ear at most once, and there it moves in one direction. So it passes over each vertex of \(Q\) at most once, and its length is less than \(q\le2/e\). This gives \(A_v\subseteq O_k(v)\) and \(Z\subseteq B_H(P,M)\). Also \(P\subseteq A_x\subseteq Z\).

Each \(A_v\) is a finite union of images of \(P\) under words, so it is clopen. Sets over different vertices are disjoint. The two vertices of a pair of \(\Pi\) in \(Q\) are consecutive in an ear. Hence \(\alpha_{vv^*}\) maps \(A_v\) onto \(A_{v^*}\), and these maps give the desired matching on \(Z\). For each pair choose as source the set on which the chosen label has positive sign. A finite union gives the source set for any one label.

### 4.3. Rays available after removal

If \(P=\varnothing\), then \(Z=\varnothing\) and the original margin works. Otherwise write \(H'=H-Z\) and \(d(u)=d_H(u,Z)\), allowing infinity. A point with \(d(u)\le s\le k\) lies over a vertex of

\[
                       B_s=B_K(Q,s)
\]

and has room for \(k-s\) steps. This follows by induction on \(s\), since \(A_v\subseteq O_k(v)\) and each step uses up one unit of room.

Here are two facts about lifts of the rays, as far as there is room for the steps.

**Survival.** Suppose \(u\notin Z\) and a lift of \(\rho_{p(u)}\) first enters \(Z\) by a step from \(y\) to \(y'\). Write \(a=p(y)\) and \(b=p(y')\). Then \(y'\in A_b\) and \(b\in Q\). Since no ray enters \(Q\) from outside, \(a\in Q\) as well, and a ray may step from \(a\) to \(b\). The rule gives \(y=\alpha_{ba}y'\in A_a\subseteq Z\), contrary to the choice of a first entry. Thus the lifted segment avoids \(Z\).

**Disjointness over one vertex.** Start at different points over the same \(v\) and lift the same \(\rho_v\). If two lifts met, their projections would give the same vertex on the simple ray. The meeting would therefore be at the same index. Undoing the common steps would lead back to the same start, a contradiction.

In particular, from a remaining \(u\) with \(d(u)<k\) lift the first edge of \(\rho_{p(u)}\). The endpoint \(u^*\) survives and lies over \(p(u)^*\). If two prescribed pairs meet at a point \(y\), both require the same partner there. Indeed the matching downstairs specifies the edge from \(p(y)\) to \(p(y)^*\), and its chosen label takes \(y\) back to the other endpoint even when \(y\) was the end of the lifted step. Thus the pairs form a matching. This argument also covers an endpoint on the outer layer where we prescribe no further step.

### 4.4. How much of a cut lies near the removal?

We now prove a margin for \(H'\). Only finite initial segments of the rays will be needed. If a test has few vertices next to \(Z\), putting some of \(Z\) into the old cut costs little. If it has many, disjoint paths will show that a definite fraction of the cut vertices can be left unmatched near \(Z\). Each such vertex saves one place in the count of odd components.

Here are the choices of radius promised in §4.1. Let \(D\) be the largest signed list size in \(H\) on \(B_1\). This is finite since \(B_1\) is finite, and positive since \(K\) has a perfect matching. Choose

\[
 c=2D/e,\qquad \lambda=\lceil 2c|B_1|\rceil,\qquad
 \gamma=\frac{1}{2|B_1|(\lambda+1)}.
\]

The number \(\lambda\) bounds the lengths needed to reach many cut vertices. To find a layer containing few vertices of the test, allow a further

\[
                  R=\lceil 2c/\gamma\rceil,\qquad t_1=\lambda+1+R.
\]

For each \(v\in B_{\lambda+1}\), choose an odd index \(j_v\) with vertex number \(j_v\) of \(\rho_v\) outside \(B_{t_1}\), numbering from zero. Such indices exist because the ray is simple and \(B_{t_1}\) is finite. Let \(N=\max_v j_v\) over this finite set of starts. Take \(k\ge t_1+N+2\) in §4.1. Even a point at distance \(t_1\) from \(Z\) then has room for \(N\) steps and after them for a matching step and its inverse. All these choices precede the construction of \(L\).

Fix a finite cut \(S\) in \(H'\), a finite collection \(\mathcal C\) of finite odd components of \(H'-S\), and let \(F\) be \(S\) together with their vertices. For each integer \(t\ge1\) put \(F_t=F\cap\{d=t\}\).

Let \(A\) be the set of points of \(Z\) adjacent to \(F\). Each of them has a neighbor in \(F_1\). The points of \(F_1\) lie over \(B_1\), so each has at most \(D\) neighbors by equality of the label lists. Thus \(|A|\le D|F_1|\).

Cut \(S\cup A\) in \(H\). The selected components remain components, since all their external neighbors are now cut. The enlarged test has vertex set \(F\sqcup A\), as \(F\) misses \(Z\). Its margin gives
\[
           |S|+|A|-|\mathcal C|\ge e(|F|+|A|).
\]
Drop the term \(e|A|\) on the right and subtract \(|A|\). We obtain

\[
              |S|-|\mathcal C|\ge e|F|-D|F_1|.
\]

If \(D|F_1|\le e|F|/2\) we have margin \(e/2\) for this test. In the remaining case,

\[
                         |F|<c|F_1|.
\]

At least \(|F_1|/|B_1|\) points of \(F_1\) have the same projection \(v\). From all of them lift the first \(\lambda\) edges of \(\rho_v\). These paths are disjoint and avoid \(Z\) by §4.3. A path missing \(S\) starts in a selected component and stays in it. Such paths use \(\lambda+1\) vertices of \(F\) each, so their number is at most

\[
 \frac{|F|}{\lambda+1}
 <\frac{c|F_1|}{\lambda+1}
 \le\frac{|F_1|}{2|B_1|}.
\]

Thus at least \(|F_1|/(2|B_1|)\) of the paths meet \(S\), each of them after some number \(n\) of steps with \(0\le n\le\lambda\). There are \(\lambda+1\) possible values of \(n\). So for one of them at least \(\gamma|F_1|\) of the paths have their vertex number \(n\) in \(S\). Let \(X\subseteq S\) be the set of these vertices. They are different, since the paths are disjoint. All the paths lift the same ray \(\rho_v\), so these vertices lie over the same vertex of \(K\), number \(n\) of \(\rho_v\). Call it \(w\). We have

\[
 |X|\ge\gamma |F_1|,\qquad d(u)\le\lambda+1,\quad p(u)=w
 \quad(u\in X).
\]

### 4.5. A thin layer and a change of partners

Among the \(R\) disjoint layers \(F_t\) with \(\lambda+2\le t\le t_1\), choose one with

\[
          |F_t|\le |F|/R<c|F_1|/R\le\gamma |F_1|/2.
\]

We will count the components strictly inside this layer by a matching, and those strictly outside by the old Tutte inequality. The layer itself is the only place where the two counts can overlap.

![An alternating path crosses a distance layer. The first, third and fifth edges are replaced by the second and fourth.](figures/layer.png) *Figure 4. Flip the thick edges on this path. The open circles lose their partners. Only the left endpoint has \(d<t\). The five-edge example illustrates the change of partners. The paths used below may be much longer.*

Take the lifted matching pairs whose two endpoints both have room for at least one step. The chosen labels are inverse at the two ends, so these pairs form a matching. By survival in §4.3, a pair with one endpoint outside \(Z\) has both endpoints outside \(Z\). We shall count only such pairs. From each vertex of \(X\) lift \(\rho_w\) through edge number \(j_w\), thus reaching vertex number \(j_w\). These paths are disjoint, avoid \(Z\), and stay within distance \(t_1+N\). Their final vertices have distance greater than \(t_1\), since their projections are outside \(B_{t_1}\).

Every path has odd length. Its first, third and subsequent odd-numbered edges, including the last one, are matching edges. Remove these and insert the even-numbered edges. No vertex outside the path loses a partner, since all path vertices were paired within the path. Every internal vertex gets a new partner, and exactly the two endpoints become unmatched. Disjointness lets us perform all these changes at once.

Which vertices with \(d\le t\) are now unmatched? Before the changes each such remaining vertex had a partner. Indeed, within distance \(t_1+N\) of \(Z\) a vertex has room for at least two steps, so even its partner has room for one. Each path starts in \(X\) at distance at most \(\lambda+1<t\) and ends at distance greater than \(t_1\ge t\). Thus exactly one of its two exposed endpoints lies on our side of the layer. The unmatched vertices there are precisely the points of \(X\), even if a path crosses the layer several times.

Put

\[
             S_-=\{s\in S:d(s)\le t\},\qquad S_+=\{s\in S:d(s)\ge t\}.
\]

Distance changes by at most one along an edge of finite distance. Vertices at infinite distance have only neighbors at infinite distance. Connectedness thus gives three cases.

* **Meeting the layer.** At most \(|F_t\setminus S|\) selected components meet the layer, since each uses a distinct vertex there outside the cut.
* **Beyond the layer.** A component entirely in \(d>t\) has no neighbor in \(Z\). Its neighbors outside it in \(H\) all belong to \(S_+\). Thus it is a component of \(H-S_+\). By ordinary Tutte in \(H\), there are at most \(|S_+|\) such odd components.
* **Inside the layer.** A component entirely in \(d<t\) contains no point of \(X\), since \(X\subseteq S\). Every vertex of this component is therefore matched after the change. Odd order forces at least one partner outside the component. That partner lies in \(S\), has distance at most \(t\), and cannot lie in \(X\). Different components use distinct partners, so their number is at most \(|S_-|-|X|\).

The overlap of the two cut sets is exactly \(S\cap F_t\) and their union is \(S\). Summing gives

\[
 \begin{aligned}
 |\mathcal C|
 &\le |F_t\setminus S|+|S_+|+|S_-|-|X|\\
 &=|S|+|F_t|-|X|.
 \end{aligned}
\]

Hence \(|S|-|\mathcal C|\ge\gamma|F_1|/2>\gamma|F|/(2c)\). Including the first case of §4.4, we may take

\[
                 \delta=\min\{e/2,\gamma/(2c)\}.
\]

Now suppose that a positive integer \(\Delta\) bounds all signed list sizes in \(H\). Then \(D\le\Delta\) and \(|B_1|\le|Q|(\Delta+1)\le2(\Delta+1)/e\). If we put larger numbers for \(D\) and \(|B_1|\) in the formulas for \(c\), \(\lambda\) and \(\gamma\), then \(c\) and \(\lambda\) can only grow, and \(\gamma\) and \(\gamma/(2c)\) can only fall. So we get a lower bound for \(\delta\) by putting \(\Delta\) for \(D\) and \(2(\Delta+1)/e\) for \(|B_1|\). With \(\kappa=\Delta(\Delta+1)\) these numbers give

\[
 \lambda=\left\lceil\frac{8\kappa}{e^2}\right\rceil,\qquad
 \frac{\gamma}{2c}=\frac{e^2}{16\kappa(\lambda+1)}
 \ge\left(\frac{e^2}{12\kappa}\right)^2 .
\]

The inequality holds because \(\lambda+1\le8\kappa/e^2+2\le9\kappa/e^2\). Here \(e\le1\), by the test whose cut is a single vertex, and \(\kappa\ge2\), since every vertex has a partner. The right side is also at most \(e/2\). So \(\delta=(e^2/(12\kappa))^2\) serves for every \(x\). The integer \(N\) may still depend on the particular component, but affects only the neighborhood, since \(\delta\) does not use it.

### 4.6. The bound without a degree restriction in bipartite graphs

It remains to remove the dependence on \(D\) when \(H\) is bipartite. A vertex next to \(Z\) may have arbitrarily many neighbors in \(Z\). We will count the neighbors that survive instead. We keep the very same finite pattern, ears, and rule for the removal.

By Lemmas 3.1 and 3.2, \(H\) and \(K-Q\) both have Hall margin at least

\[
 a=\frac{2e}{1+q}<1 .
\]

Indeed both have Tutte margin at least \(e/(1+q)\), and the Hall margin furnished by Lemma 3.1 is at least twice this number. The bound by 1 holds because \(e<1\) and \(q\ge2\). Put

\[
 b=\frac{a}{q+1},\qquad \ell=\lceil 3/b\rceil .
\]

Take \(k\ge 2\ell+q+2\) in §4.1. We can enlarge \(k\) to satisfy both requirements. Then a point at distance at most \(2\ell\) from \(Z\) has room to reach its partner, to traverse up to \(q\) vertices of the ears, and to leave \(Q\).

Here \(N_J(A)\) means the set of all vertices with a neighbor in \(A\) in a graph \(J\). It can include points of \(A\) when \(A\) meets both sides. The Hall bound in a bipartite graph holds with this convention for arbitrary finite sets. Just split the set by sides and add the two bounds, since the neighbor sets lie on opposite sides.

**Near \(Z\).** Let \(A\) be any finite set of remaining vertices at distance at most \(2\ell\) from \(Z\). Choose sides on \(K\). Split \(A\) by the sides of its projections. All the edges from \(A\) project to edges of \(K\), so the neighbor sets of the two parts are disjoint. It suffices to prove the bound for one part, which we still denote by \(A\).

Let \(A_1\) consist of points of \(A\) projecting into \(Q\), and \(A_2=A\setminus A_1\). Write \(a_i=|A_i|\) and \(B=N_{H'}(A)\). The partners of \(A_1\) survive by §4.3 and give \(a_1\) distinct neighbors projecting into \(Q\).

We count neighbors projecting outside \(Q\) by multiplicity. For \(j\ge1\) put

\[
              D_j=\{v\in K-Q:|A_2\cap p^{-1}(v)|\ge j\}.
\]

For each \(w\) adjacent to \(D_j\) in \(K-Q\), take a neighbor \(v\in D_j\). The chosen label from \(v\) to \(w\) carries at least \(j\) points of \(A_2\) to distinct points over \(w\). They all survive, since \(Z\) projects into \(Q\). The \(D_j\) decrease with \(j\). Therefore the number of neighbors over \(w\) is at least the number of indices \(j\) for which \(w\) belongs to \(N_{K-Q}(D_j)\). Summing over \(w\) gives

\[
 \begin{aligned}
 |B|&\ge a_1+\sum_{j\ge1}|N_{K-Q}(D_j)|\\
    &\ge a_1+(1+a)\sum_{j\ge1}|D_j|\\
    &=a_1+(1+a)a_2 .
 \end{aligned}
\]

The last sum counts each projection once per point of \(A_2\) above it. This bound gives an excess when \(A_2\) is large. We need another bound when most points project into \(Q\).

Fix \(u\in A_1\) with \(p(u)=v\). From its surviving partner \(u^*\) lift the ray \(\rho_{v^*}\). Its first step goes back to \(u\). From \(u\) the next step follows an unmatched edge to a vertex \(y\) on the opposite projected side. If \(y\) is not a partner of a point of \(A_1\), record \(y\) and stop. Otherwise the next matching step leads to a point of \(A_1\), and we repeat the test at the next unmatched step.

This stops at the latest when the path first leaves the vertices over \(Q\). Since \(Q^*=Q\), it leaves them by an unmatched step, to a vertex \(y\) that we test. Every partner of a point of \(A_1\) projects into \(Q\), so \(y\) is not one of them. The simple projected ray visits at most \(q\) vertices of \(Q\). All vertices used survive by §4.3. Each recorded vertex belongs to \(B\), since the step to it came from a point of \(A_1\).

How many starts can record the same vertex? For fixed \(v\), the starts have distinct partners over \(v^*\). The lifts from these partners are disjoint by §4.3. Thus at most one start over each \(v\) can record a given vertex. Only one side of \(Q\) occurs as a starting projection. This side has \(q/2\) vertices, since \(Q\) is a union of matched pairs. We have found at least \(2a_1/q\) extra neighbors besides the partners, giving

\[
                         |B|\ge (1+2/q)a_1.
\]

If \(a_1\le qa_2\), the first estimate gives excess \(aa_2\ge b|A|\). If \(a_1>qa_2\), the second gives excess \(2a_1/q-a_2>a_1/q>|A|/(q+1)\ge b|A|\). Adding back the other projected side proves \(|N_{H'}(A)|\ge(1+b)|A|\) for every finite \(A\) near \(Z\).

**Arbitrary distance.** Take any finite set \(A\) of remaining vertices. For \(t=2,4,\ldots,2\ell\), split it into \(A_{\le t}\) and \(A_{>t}\) by distance from \(Z\). A common neighbor of the parts has distance \(t\) or \(t+1\). These pairs of distances are disjoint for different \(t\), so for some \(t\) the number of common neighbors is at most \(|N_{H'}(A)|/\ell\).

For this \(t\) use the near estimate on \(A_{\le t}\). No neighbor of \(A_{>t}\) is removed, so the old Hall bound with \(a\ge b\) applies to it. Adding and allowing for the common neighbors gives

\[
             (1+1/\ell)|N_{H'}(A)|\ge(1+b)|A|.
\]

Since \(1/\ell\le b/3\) and \(b\le1\), we have

\[
 (1+b/2)(1+1/\ell)\le 1+b/2+(3/2)(b/3)=1+b.
\]

Dividing the neighbor estimate by \(1+1/\ell\) therefore gives Hall margin at least \(b/2\). By Lemma 3.1 the Tutte margin is at least

\[
 \frac{b}{4+b}=\frac{e}{2(1+q)^2+e}\ \ge\ \frac{e^3}{2(2+e)^2+e^3}.
\]

For the inequality use \((1+q)e\le2+e\). An empty remainder has every margin. This completes the proof of Lemma 4.1. \(\square\)

## 5. Matching a compact partial transversal

Suppose we want the matching to cover a whole compact set \(K\). A finite family of neighborhoods from Lemma 4.1 covers \(K\). There is a difficulty with using them one at a time. Removing the first matched set changes the graph in which we chose all the other neighborhoods. The lemma gave a guarantee for each removal in the original graph. We need a guarantee for their union.

We will obtain it when \(K\) meets each component at most once. Such a set is called a *partial transversal*. Distinct points in it have infinite graph distance. We will use compactness to keep different pieces of \(K\) far apart when we enlarge them to clopen sets.

### 5.1. How much margin can simultaneous removals cost?

**Lemma 5.1 (separated removals).** Suppose \(H\) and each \(H-Z_i\) have Tutte margin \(\delta>0\). Let \(R\) be an integer with \(R\ge 6/\delta\). If the distance in \(H\) between any two different members of the family \((Z_i)\) is greater than \(2R+2\), then

\[
                    H-\bigcup_i Z_i
       \quad\text{has Tutte margin at least }\delta/2.
\]

**Proof.** We test the graph after all removals. Near \(Z_i\) we will use the inequality in \(H-Z_i\), and far from all the \(Z_i\) we will use the one in \(H\). A thin layer of vertices will separate these regions. Cutting through an odd component at that layer can leave even pieces, so we first explain how to count them.

**Counting either parity.** In any graph of Tutte margin \(\delta\), let \(S\) be a finite cut and \(\mathcal D\) any finite selection of finite components after the cut. Let \(o(\mathcal D)\) be the number of odd components in the selection. Then

\[
 |S|-o(\mathcal D)
 \ \ge\ \delta\left(|S|+\sum_{D\in\mathcal D}|V(D)|\right).
\]

Indeed, add to the cut a leaf of a spanning tree of each selected even component. Removing the leaf leaves a connected odd graph, since the remaining tree still spans it. No new edges have been added, so this graph is a component after the enlarged cut. Each added vertex increases the cut size by one and supplies one odd component. Its contribution cancels on the left. On the right it is still counted, now as a cut vertex. Applying the margin inequality to the original odd components and the new odd components gives the assertion.

**Choosing a layer.** Put \(Z=\bigcup_i Z_i\). In \(H-Z\) take a finite cut \(S\) and a finite collection \(\mathcal C\) of finite odd components after that cut. Let

\[
 F=S\cup\bigcup_{C\in\mathcal C}V(C),
 \qquad d(v)=d_H(v,Z).
\]

Of the \(R\) disjoint layers of \(F\) at distances \(1,\ldots,R\), some layer

\[
                    T=\{v\in F:d(v)=r\}
\]

has size at most \(|F|/R\). A vertex within distance \(r\) of \(Z\) is that close to just one \(Z_i\), since otherwise two of the sets would be at distance at most \(2r\). Even an edge between the radius-\(r\) neighborhoods of different \(Z_i\)'s would give distance at most \(2r+1\). Write \(T_i=T\cap B_H(Z_i,r)\). These sets partition \(T\).

**The cuts to compare.** Delete \(T\) from each selected component and call the resulting connected pieces its fragments. Along an edge the distance to \(Z\) changes by at most one when finite, and vertices at infinite distance have only neighbors at infinite distance. Thus every fragment is either entirely at distance greater than \(r\), or entirely at distance less than \(r\) from one \(Z_i\).

For the far fragments use the graph \(H\) with cut

\[
                S_{\mathrm{far}}=\{v\in S:d(v)>r\}\cup T .
\]

Every neighbor outside a fragment either belongs to the part of its original component in \(T\), or lies in \(S\) or \(Z\). No far vertex touches \(Z\), since \(r\ge1\). Its neighbors in \(S\) have distance at least \(r\), hence are in \(S_{\mathrm{far}}\). The far fragments are therefore components after this cut.

For each \(i\) with \(F\cap B_H(Z_i,r)\ne\varnothing\), use \(H-Z_i\) with cut

\[
                 S_i=\{v\in S:d_H(v,Z_i)<r\}\cup T_i.
\]

There are only finitely many such indices, by disjointness of the neighborhoods and finiteness of \(F\). For a fragment near \(Z_i\), every neighbor of the fragment is still within distance \(r\) of \(Z_i\). A neighbor in \(Z\) must belong to \(Z_i\) and has already been removed. A neighbor in \(S\) or \(T\) lies in \(S_i\). This proves that the near fragments too are components for the indicated cuts.

**Adding the inequalities.** Let \(a\) be the sum of the cut sizes and \(b\) the total number of odd fragments. The sum of the sizes of the cuts and their selected fragments is at least \(|F|\). Indeed each vertex of \(F\) is either in a cut or in a fragment. The inequality for both parities gives

\[
                        a-b\ge\delta |F|.
\]

Each vertex of \(S\) off the layer enters exactly one cut. Each layer vertex enters two cuts, one far and one near. Thus \(a\le |S|+2|T|\). At most \(|T|\) original odd components meet the layer, so at least \(|\mathcal C|-|T|\) survive intact. This gives \(b\ge|\mathcal C|-|T|\). Combining the bounds yields

\[
\begin{aligned}
 |S|-|\mathcal C|
 &\ge \delta |F|-3|T|\\
 &\ge (\delta-3/R)|F|\\
 &\ge (\delta/2)|F|.
\end{aligned}
\]

This holds for every finite selection. In particular there cannot be more than \(|S|\) finite odd components, since we could then select \(|S|+1\). Taking all of them proves the lemma. \(\square\)

### 5.2. Covering one compact set

Work in a clopen remainder \(W\) and write \(H=G\upharpoonright W\). Suppose \(H\) has positive Tutte margin and let \(K\subseteq W\) be a nonempty compact partial transversal.

Take a finite cover of \(K\) by clopen neighborhoods \(L_1,\ldots,L_n\) from Lemma 4.1. Assign each point to the first neighborhood containing it. This gives disjoint compact sets

\[
              K_i=(K\cap L_i)\setminus\bigcup_{a<i} L_a.
\]

They are compact because the sets removed from \(K\cap L_i\) are open. Discard empty pieces. Let \(M\) be the radius in Lemma 4.1. Let \(\delta>0\) be the smallest of the finitely many guaranteed margins. It is also a margin of \(H\). Set

\[
              R=\lceil 6/\delta\rceil,\qquad s=2M+2R+2.
\]

We need clopen neighborhoods \(P_i\) of \(K_i\) inside \(L_i\), mutually at distance greater than \(s\). For \(i\ne j\), the product \(K_i\times K_j\) is disjoint from the closed relation \(d_H(x,y)\le s\), since even a single path between the two sets would violate the partial transversal hypothesis.

Here is the compactness argument for thickening both factors. Fix \(x\in K_i\). Cover \(\{x\}\times K_j\) by finitely many open rectangles missing the relation. Intersect their first factors, all chosen to contain \(x\), and unite their second factors. The resulting open rectangle still misses the relation and contains \(\{x\}\times K_j\). Now cover \(K_i\) by finitely many such first factors. Unite these first factors and intersect their corresponding second factors. We have an open product neighborhood of \(K_i\times K_j\) missing the relation.

For each \(i\) intersect the finitely many resulting neighborhoods of \(K_i\) with \(L_i\). Within that intersection cover \(K_i\) by finitely many clopen sets and take their union \(P_i\). Lemma 4.1 now gives clopen matched sets

\[
               K_i\subseteq P_i\subseteq Z(P_i)
                        \subseteq B_H(P_i,M).
\]

A path of length at most \(2R+2\) between two of these matched sets could be extended at its ends to a path of length at most \(s\) between the corresponding \(P_i\)'s. This is impossible. Their union is therefore a disjoint finite union of clopen matched sets. It covers \(K\) and leaves margin at least \(\delta/2\) by Lemma 5.1.

### 5.3. The countable sequence of requests

**Proof of Theorem C(b).** List together all the compact partial transversals and all the ideal requests. Start with \(W=V\). At each finite stage the set already matched, \(A=V\setminus W\), is clopen. The induced graph on \(W\) has a positive Tutte margin. If \(W\) is empty all requests hold.

For a compact partial transversal, intersect it with \(W\). The intersection is compact since \(W\) is closed. Deleting vertices cannot bring two different components together, so the intersection is still a partial transversal. If it is nonempty, apply Section 5.2 and remove the resulting matched union from \(W\).

For a request \(U\notin\mathcal I_j\), do nothing if \(A\notin\mathcal I_j\). Otherwise the Lindelöf space \(L_j\) supplied in the hypothesis satisfies

\[
                       L_j\cap W\notin\mathcal I_j .
\]

Indeed \(L_j\cap A\) belongs to the ideal, and if both parts did then so would \(L_j\). The subspace \(L_j\cap W\) is closed in \(L_j\), hence Lindelöf. Cover it by the clopen matched neighborhoods supplied by Lemma 4.1, using \(P=L\) there at each point. Take a countable subcover. If every member of that subcover belonged to \(\mathcal I_j\), their union and every subset of the union would also belong to it. Thus we may remove just one matched neighborhood outside \(\mathcal I_j\). This leaves a positive margin. Since the matched set can only grow and the ideal is closed under taking subsets, this request remains satisfied at all later stages.

**The limit.** We record the limit argument also for use in Section 6. The matched sets removed at different stages are disjoint clopens. Their union \(U\) is open. For each signed label the vertices choosing it form an open set, by taking the union of the choices at the successive stages. The complement of this set in \(U\) is the union of the classes for the other signs and labels. Thus the choices are relatively clopen in \(U\), and the inverse choices still agree at every pair.

Only ordinary Tutte is needed at the finite stages to complete the matching on the remainder. Suppose some finite cut \(S\) in \(V\setminus U\) leaves \(|S|+1\) distinct finite odd components, possibly among others. Their union is finite, so it has finitely many neighbors in \(U\) by local finiteness. All those neighbors have disappeared by a single finite stage. At that stage the selected components are still connected and have no neighbors outside themselves except in \(S\). This contradicts ordinary Tutte at that stage. Each component of the closed remainder is countable, being the union of the finite balls about any of its vertices. Apply the locally finite Tutte theorem [Tut50] on each component and choose a matching there. No measurability of this last choice is needed. This proves (b). \(\square\)

**Where can continuity fail?** A countable cover by compact partial transversals suffices for a clopen matching everywhere, with no separability hypothesis. If the space is separable, we may instead add a countable dense set of singletons to any requested list. Now \(U\) is dense and open. After ordinary completion each signed class differs from an open set by a subset of the closed nowhere dense remainder. Thus every class has the property of Baire.

If in addition the space is extremally disconnected, meaning that closures of open sets are open, we can obtain clopen choices everywhere. Before ordinary completion take the closure in \(V\) of each signed class on \(U\). These closures are disjoint. Indeed the closure of one class misses every other open class, and being open itself, it also misses their individual closures. At any point \(x\), only finitely many labels with their signs are present throughout a small neighborhood. Its intersection with \(U\) is dense there and is covered by the corresponding finitely many classes. The closure of that finite union is the union of the closures, so some closure contains \(x\). Finally each class lies in the clopen domain of its signed map. That map is a homeomorphism onto a clopen range and takes the class onto its inverse class. It therefore takes one closure onto the other, as required.

## 6. Closed sets and short returns

A closed set may meet the same component many times. We will only ask its distinct points to be far apart in the graph. There is a second difficulty. Two points far apart in the graph may have nearby points in the topology that are joined by very short paths. To match a neighborhood, we need to control the choices at those nearby points too.

Both remaining parts of Theorem C use the same separation argument. We prove (d) first, since it uses the removal already constructed. Part (c) will use a different matching near the closed set and a separate count for large connected tests.

### 6.1. Separating neighborhoods in different cells

**Lemma 6.1.** Let \(W\) be a clopen remainder, \(H=G\upharpoonright W\), and suppose \(V\) is second countable. Let \(K\subseteq W\) be closed, with distinct points at distance greater than \(s\) in \(H\), where \(s\) is a nonnegative integer. Give each point of \(K\) an open neighborhood in \(W\). Then there are countably many clopen sets \(P_i\) covering \(K\), each contained in one of the given neighborhoods, such that

* different \(P_i\)'s are at distance greater than \(s\) in \(H\), and
* for each fixed finite radius \(M\), the family \(B_H(P_i,M)\) is locally finite in \(W\).

Here local finiteness of a family means that each point has a neighborhood meeting only finitely many members.

**Proof.** Every open cover of \(W\) has a countable clopen partition refining it. Indeed take all clopen sets contained in cover members. These cover \(W\) by the clopen base assumption. Second countability implies the Lindelöf property, so we can choose a countable subcover. Enumerate it, subtract from each member the finitely many earlier ones, and discard empty differences. Each cell is clopen, and the partition is locally finite because the cell containing a point is itself an open neighborhood of that point.

Apply this to the given neighborhoods together with \(W\setminus K\). Denote just the cells meeting \(K\) by \(Q_i\). We shrink them in two steps.

**First protect \(K\).** From each \(Q_i\) exclude

\[
                   E_i=Q_i\cap B_H(K\setminus Q_i,s).
\]

The excluded set is closed by the finite word test for closed sets in Section 4. It misses \(K\) by the distance hypothesis. The union of the \(E_i\)'s is closed by local finiteness. Thus \(\bigcup_i Q_i\) minus the excluded union is an open neighborhood of \(K\). Inside it choose a clopen neighborhood \(P\) of \(K\). To see that this is possible, refine this open neighborhood and \(W\setminus K\) by another clopen partition as above. Take the union of the cells meeting \(K\). This union is clopen because its complement is the union of the remaining open cells.

**Now separate the neighborhoods.** Using the same \(P\) for every \(i\), put

\[
                  P_i=(P\cap Q_i)\setminus B_H(P\setminus Q_i,s).
\]

These sets are clopen by the finite word test for clopens. If \(x\in K\cap Q_i\) were removed, some \(y\in P\cap Q_j\) with \(j\ne i\) would be within \(s\) steps of \(x\). But then \(y\in E_j\), excluded before \(P\) was chosen. So \(K\cap Q_i\subseteq P_i\). By construction no point of \(P_i\) is within \(s\) steps of any other \(P_j\).

Finally, fix \(v\in W\). On some neighborhood of \(v\) the same finite list of words through length \(M\) is available. For each such word \(w\), the cell of the first partition containing \(wv\) is open. By continuity we can shrink the neighborhood so that \(wy\) stays in that cell as \(y\) varies over the neighborhood. Hence at most those finitely many cells can be reached in \(M\) steps from that neighborhood. This proves the asserted local finiteness. \(\square\)

### 6.2. Choosing all the distances in advance

**Proof of Theorem C(d).** Suppose the current guaranteed Tutte margin is \(a>0\), initially \(e\). Under either hypothesis of (d), Lemma 4.1 gives one radius \(M\) and one residual margin \(\delta\le a\) for all points. They depend only on \(a\) and, when needed, on the signed label bound \(\Delta\). Set

\[
             R=\lceil 6/\delta\rceil,\qquad
             s_j=2M+2R+2,\qquad
             a_{\mathrm{next}}=\delta/2.
\]

Use \(a_{\mathrm{next}}\) in the next step of the recursion. These numbers can all be fixed before any of the closed sets are specified. Indeed an induced graph on a clopen remainder preserves bipartiteness or the bound on signed labels, as applicable. If the initial space is empty the conclusion holds for arbitrary distances.

At step \(j\) take \(K=K_j\cap W\). If it is empty, keep \(W\) unchanged. Otherwise its points are still separated by more than \(s_j\) in \(H\), since deleting vertices can only increase distances. Use Lemma 6.1 with \(s=s_j\) and with the local neighborhoods from Lemma 4.1. For each resulting \(P_i\) obtain a clopen matched set \(Z(P_i)\subseteq B_H(P_i,M)\) containing \(P_i\). These sets are at mutual distances greater than \(2R+2\), as in Section 5.2. They have a clopen union. It is open as a union of opens, and locally it is a finite union of closed sets by Lemma 6.1. Their matchings together give clopen choices on that union.

Lemma 5.1 now gives a margin of at least \(\delta/2\) on the remaining graph, as promised. Iteration covers all the prescribed sets. The limit argument in Section 5.3 gives the matching on the open union and an ordinary matching on its complement. \(\square\)

**Formulas for the distances.** Let \(a\) be the margin before step \(j\). In the bipartite case \(\delta\ge a^3/19\), since \(a<1\). So the next margin is at least \(a^3/38\), and

\[
 s_j\le\frac4a+\frac{12}{\delta}+4\le\frac{236}{a^3}.
\]

With \(c=6.2\) we have \(c^2\ge38\) and \(c^3\ge236\). Thus \(c/a\) is at most cubed at each step, and \(s_j\le(c/a)^3\). The first margin is \(e\), so the distances

\[
 s_j=\left\lceil(7/e)^{3^j}\right\rceil
\]

suffice. For a positive integer bound \(\Delta\) on the list sizes put \(\kappa=\Delta(\Delta+1)\ge2\) and \(c=(288\kappa^2)^{1/3}\), so that \(10\le c\le7\kappa\). Now \(\delta=a^4/(144\kappa^2)\). The next margin is \(a^4/c^3\), and \(s_j\le(1728\kappa^2+8)/a^4\le(c/a)^4\). Hence \(s_j=\bigl\lceil(7\kappa/e)^{4^j}\bigr\rceil\) suffices.

### 6.3. Choosing pairs when the margin has a cutoff

**Proof of Theorem C(c).** Now we begin with \(T(e,t_0)\). The positive margin is required only on sufficiently large connected tests. Ordinary Tutte still holds on all tests. Set

\[
               e_0=e,\qquad
               e_j=e-\sum_{r=1}^j\frac{2m_r}{t_r}.
\]

Every \(e_j\) is positive by hypothesis. At step \(j\) suppose \(H\) satisfies \(T(e_{j-1},t_{j-1})\). Write

\[
              K=K_j\cap W,\qquad t=t_j,\qquad
              m=m_j,\qquad s=2t .
\]

We may assume that \(V\) is nonempty. Then \(t\ge2\). Otherwise \(t_0=t=1\), and the test whose cut is a single vertex gives \(1\ge e>2m/t\ge2\).

Our task is to match a clopen neighborhood of \(K\) and leave \(T(e_j,t)\). If \(K\) is empty there is nothing to remove, since \(e_j\le e_{j-1}\) and \(t\ge t_{j-1}\).

We will match each point of a small neighborhood of \(K\) to just one neighbor, without removing the larger patterns of Section 4. For a small test near these pairs we will need to see how the pairs fit into a matching on a larger set. We construct that matching locally first.

**A consistent choice near one point.** By ordinary Tutte [Tut50] choose a perfect matching of every component of \(H\). Choose signed labels for its pairs, inverse at the two ends, and let \(\lambda_v\) be the chosen label that leads from \(v\) to its partner. These choices are fixed for the whole step.

At \(x\in K\) repeat the construction of Section 4.1 for the set \(\{x\}\) in place of \(Q\), and with \(t+1\) in place of \(k+q\). Let \(L=O_{t+1}(x)\). A point at distance \(i\le t+1\) from \(L\) lies over a vertex of the component of \(x\) and has room for \(t+1-i\) steps.

At every point \(u\) with room for a step use the label \(\lambda_{p(u)}\). Its image \(u'\) lies over the partner of \(p(u)\). Hence the chosen label at \(p(u')\) is the inverse and returns \(u'\) to \(u\). So these choices are consistent even if several points have the same projection.

Every point of \(L\) lies over \(x\) and uses \(\lambda_x\). Its image lies over the partner of \(x\). In particular \(L\cap\lambda_x(L)=\varnothing\). We also shrink \(L\) inside the neighborhood supplied in Theorem C(c). We then have

\[
                       |L\cap B_G(y,s)|\le m
                       \qquad(y\in L).
\]

The points of the smaller \(L\) still have room for \(t+1\) steps.

**Removing the pairs.** Apply Lemma 6.1 to \(K\) and these neighborhoods. For each \(P_i\) fix one containing neighborhood \(L\) and its choices. Match every \(z\in P_i\) to \(\lambda_x(z)\) using the corresponding \(x\). Call \(z\) the *center* of this pair. Injectivity and \(L\cap\lambda_x(L)=\varnothing\) give disjoint pairs within \(P_i\). A collision across sets would bring two centers from different \(P_i\)'s within two steps, contradicting their separation by more than \(s\).

Their endpoint sets \(P_i\cup\lambda_x(P_i)\) are clopen and lie in \(B_H(P_i,1)\). As in Section 6.2, local finiteness makes their union \(Z\) clopen and the matching on it clopen. Put \(H'=H-Z\).

### 6.4. Small and large connected tests

Take a finite cut \(S\) in \(H'\) and a finite selection \(\mathcal C\) of finite odd components of \(H'-S\). Write \(F\) for their union with \(S\) and suppose first that \(F\) is nonempty and connected in \(H'\).

Call a center *relevant* if at least one endpoint of its removed pair is adjacent to a vertex of a selected component. Each relevant center is within two steps of \(F\) in \(H\), so there are only finitely many. If there are none, the selected components are already components of \(H-S\), and the old inequality suffices.

**Small tests, \(|F|<t\).** Every two points of \(F\) can be joined in \(F\) by at most \(|F|-1\) edges. Thus two relevant centers are at distance at most

\[
                      2+(|F|-1)+2\le t+2\le s .
\]

They all belong to a single \(P_i\). Every vertex of \(F\) is within \(2+|F|-1\le t\) steps of any one of them. So in the neighborhoods chosen for this \(P_i\) it has room for one more step.

Use the consistent labels there to match the vertices of the selected components. A vertex in such a component cannot be paired to a point of \(Z\). If it were, the center of the removed pair containing that point would be relevant and hence in \(P_i\). The same labels already pair the point to its removed partner and would have to return it to two different vertices. Thus the partners stay in \(H'\). Each odd component needs at least one partner outside it, and every such partner lies in \(S\). Different components use distinct partners. This proves \(|\mathcal C|\le |S|\), the entire requirement for these small tests.

**Large tests, \(|F|\ge t\).** Now the test can see many different \(P_i\)'s. To apply the old inequality in \(H\), enlarge \(S\) by exactly the set \(D\) of removed endpoints adjacent to selected components. Each selected component remains connected, and all its outside neighbors in \(H\) are now in \(S\cup D\). Moreover \(F\cup D\) is connected because every added endpoint touches a selected component. This is why we add only adjacent endpoints.

We bound the number of relevant centers by selecting a maximal subset of them at pairwise distances greater than \(s\) in \(H\). Write \(\ell\) for its size. By maximality every relevant center is within \(s\) steps of a chosen center. Hence it lies in the same \(P_i\) as that center. The ball bound on the containing \(L\) applies since \(B_H(y,s)\subseteq B_G(y,s)\). We have at most \(m\ell\) relevant centers, so \(|D|\le2m\ell\).

For each chosen center \(z\) take an endpoint \(d_z\in D\) of its pair. It is within one step of \(z\). For distinct chosen centers \(z,z'\),

\[
 d_H(d_z,d_{z'})\ \ge\ d_H(z,z')-2\ >\ s-2=2t-2.
\]

Thus the balls of radius \(t-1\) about the \(d_z\)'s *inside the connected graph on \(F\cup D\)* are disjoint. Each contains at least \(t\) vertices. If it contains all of \(F\cup D\), this follows from \(|F|\ge t\). Otherwise the first \(t-1\) steps of a shortest path to a vertex outside the ball already give \(t\) vertices in it. Consequently \(\ell t\le |F\cup D|\), and hence \(|D|\le(2m/t)|F\cup D|\).

![Two removed pairs. The lower endpoint of each pair is the center of a ball inside the enlarged test, and the two balls are disjoint.](figures/packing.png) *Figure 5. The enlarged test contains an endpoint \(d_z\) of each chosen pair. The centers \(z,z'\) are more than \(2t\) apart. The two shaded balls of radius \(t-1\) therefore do not overlap.*

The size of the enlarged test is at least \(t\ge t_{j-1}\). The old inequality gives

\[
\begin{aligned}
 |S|-|\mathcal C|
 &\ge e_{j-1}|F\cup D|-|D|\\
 &\ge (e_{j-1}-2m/t)|F\cup D|\\
 &= e_j|F\cup D|\ \ge\ e_j|F|.
\end{aligned}
\]

**Finishing the induction.** For disconnected \(F\) only ordinary Tutte is required. Split \(F\) into its connected components. Within each, use just the cut vertices and the selected odd components lying there. Each such odd component is still a component after this smaller cut, since all its outside neighbors in \(H'\) belong to \(S\) and are adjacent to it in \(F\). The connected tests therefore apply. Adding their ordinary inequalities gives \(|S|\ge|\mathcal C|\). The empty test has both sides zero.

This proves \(T(e_j,t_j)\) on the remainder. At every step we have covered \(K_j\) wherever it was still unmatched. The limit argument of Section 5.3 finishes (c). \(\square\)

**When is the return bound automatic?** If \(K_j\) is clopen, take the neighborhood to be \(K_j\) itself. Separation gives \(m_j=1\). The same bound holds if every word of length at most \(s_j\) fixing a point of \(K_j\) fixes a neighborhood of that point. Indeed near \(x\in K_j\) only finitely many words of those lengths are available. If a word moves \(x\), shrink the neighborhood to miss its image. If it fixes \(x\), shrink so it fixes the whole neighborhood. Taking all these shrinkings together leaves only the starting point as a possible return.

For labels given by group moves, assume instead that the stabilizer of each scheduled point has at most \(m\) elements. After excluding words moving \(x\), all remaining words act by at most \(m\) group elements. At any point of the smaller neighborhood they give at most \(m\) possible endpoints there. Thus we can take \(m_j=m\).

For bounded \(m_j\le m\), take \(t_j=Cj^2\) for \(j\ge1\), with \(C\ge t_0\) an integer large enough that \(4m/C<e\). Indeed \(\sum_{j\ge1}1/j^2\le2\), by comparing the terms for \(j\ge2\) with \(1/(j-1)-1/j\).

The small and large connected tests follow the argument of Kastner and Lyons [KL23, Lemma 3.5]. Here several centers may return to the same neighborhood. The projection gives compatible choices at all of them for a small test. The factor \(m\) enters only the large test. The separation \(2t_j\) is the one in their lemma.

### 6.5. A Polish space beyond countably many partial transversals

We give an example where (c) covers the entire space by clopen sets at the prescribed distances, although even countably many Borel partial transversals cannot cover it. The same space works for every graph with a positive margin and moves of bounded length.

Let \(\Gamma\) be the free group on \(a,b\), with identity \(1\). Its boundary consists of the infinite words in \(a,b,a^{-1},b^{-1}\) with no consecutive inverse letters. It is a closed subspace of a product of finite discrete spaces, hence compact and metrizable. Prescribing a finite prefix gives a clopen set. Each group element acts by prepending its reduced word and canceling inverse pairs. This is continuous since cancellation uses at most the length of the prepended word. The inverse element gives the inverse map.

**Proposition 6.2 (one space for all graphs).** There is an invariant \(G_\delta\) set \(Y\) in the boundary on which \(\Gamma\) acts freely, with every orbit dense in \(Y\), and with the following property. Take countably many copies of \(Y\), called sheets, and a graph on their disjoint union whose labels satisfy (LS). Suppose that every edge joins points over some \(y\) and \(gy\), where \(g\) has length at most a fixed \(r\). If the graph satisfies \(T(e,t_0)\) for some \(e>0\) and some \(t_0\), it has a clopen perfect matching.

**A graph with three sheets.** Here is an example, which we use again in Section 6.6. Let \(Y\) be any invariant subspace of the boundary on which the action is free. Take three copies of \(Y\), two source sheets named \(a,b\) and one target sheet. Put

\[
                S=\{1,a,b\},\qquad S^2=\{gh:g,h\in S\}.
\]

From each source sheet join the point over \(y\) to the targets over all \(gy\) with \(g\in S^2\). Use the sheet and the move as label.

To count neighbors, let \(i\) be one of the generators \(a,b\). For an infinite word \(x\) put \(\varphi_i(x)=x\) if \(x\) begins with \(i^{-1}\), and \(\varphi_i(x)=ix\) otherwise. The values of \(\varphi_a\) are the words that begin with \(a\) or \(a^{-1}\), and those of \(\varphi_b\) the words that begin with \(b\) or \(b^{-1}\). The first letter of the value tells which case applied. So both maps are injective, and their images are disjoint. They use only the moves in \(S\). Thus \(|SE|\ge2|E|\) for every finite \(E\subseteq Y\). Apply this twice to get \(|S^2E|\ge4|E|\).

In the three-sheet graph a finite set of sources projecting to \(E\) has at most \(2|E|\) members and at least \(4|E|\) neighbors. A finite set of targets has two distinct identity preimages per point. Thus the Hall margin is at least 1 and the Tutte margin is at least \(1/3\) by Lemma 3.1.

For this graph we can even write a clopen perfect matching down. Send \(y\) on the source sheet \(i\) to \(\varphi_i(y)\). The two images fill the target sheet. Such a rule is special to this graph. The proposition uses only the margin.

**Proof of Proposition 6.2.** We want two features at once. Each member of our cover should avoid short returns. Yet the space should contain a copy of the binary sequences in which two sequences eventually equal belong to the same orbit. To achieve this we encode the bits at increasingly distant positions in the words.

**A compact family of words.** The space has to be ready for every number of sheets and for returns of every length. Enumerate all triples of a positive integer, a sheet number and a group element as \((n_i,l_i,g_i)\), \(i=0,1,\ldots\). Assign to triple \(i\) the indices \(2^i\le j<2^{i+1}\), one per binary string of length \(i\). At \(i=0\) this is the single empty string. For these \(j\) put \(\theta_j=n_i(j^2+1)\). Write \(|g|\) for the reduced word length of \(g\).

For each binary sequence \(\alpha\) construct an infinite reduced word \(w(\alpha)\). All words start with \(a\). Their letters are common except at the positions \(N_1<N_2<\cdots\), numbered from one, where \(a\) records zero and \(b\) records one. Choose successive positions so that

\[
                 2N_{i+1}-2|g_i|
                 >\max_{2^i\le j<2^{i+1}}\theta_j.
\]

In the common part before each next variable position insert a prescribed nonempty finite reduced word. List the prescribed words with each occurring infinitely often. To make these choices, flank every variable position with \(a\)'s, and on each side of the prescribed word insert a letter avoiding the inverse of each adjacent letter. At most two of four letters are excluded. We can lengthen a run of \(a\)'s before the next variable position until the inequality holds. Only finitely many bits determine any finite prefix. Thus \(\alpha\mapsto w(\alpha)\) is a continuous injection, and its image \(K\) is compact.

**Cancellation and separation.** No two words in \(K\), even two copies of the same word, can agree eventually with a nonzero shift \(k\). The word \(a^mba^m\) with \(m>|k|\) is among the prescribed ones, so it occurs arbitrarily far out in the common part. The middle \(b\) in one word would face an \(a\) in the other.

Suppose \(gw=w'\) for \(w,w'\in K\). Cancellation deletes a prefix \(A\) of \(w\) and inserts a prefix \(B\) of \(w'\). More precisely, if \(A\) is the full canceled prefix, then \(g=BA^{-1}\) in reduced form, \(w=Au\) and \(w'=Bu\) for the same infinite tail \(u\). The impossibility of a nonzero eventual shift gives \(|A|=|B|\). In particular, if \(w=w'\), the prefixes coincide and \(g=1\). All points of \(K\) are free.

Two coded words therefore belong to the same orbit only if their bits agree eventually. Conversely, eventual agreement gives a common tail, so replacing one finite prefix by the other gives a group element relating the words. If distinct orbit mates agree in their first \(i\) bits, then some differing letter occurs at position at least \(N_{i+1}\). It must occur in the replaced prefix. Hence

\[
                   |g|=|A|+|B|\ge2N_{i+1}.
\]

**From compact slices to a Polish space.** For an index \(j\) assigned to triple \(i\), take the compact slice of \(K\) whose first \(i\) bits are the prescribed string. Let \(D_j\) be its image by \(g_i\). For every \(h\ne1\) with \(|h|\le\theta_j\) we have \(D_j\cap hD_j=\varnothing\). Otherwise \(g_i^{-1}hg_i\) would carry a point of the slice to another point of it. They would be distinct by freeness, yet the length would be at most \(2|g_i|+\theta_j<2N_{i+1}\).

Choose a clopen neighborhood \(U_j\) of \(D_j\) in the boundary with the same disjointness property. For each indicated \(h\), enclose \(D_j\) and \(hD_j\) in disjoint clopens \(A_h,B_h\), using compactness and the clopen base. Intersect \(A_h\cap h^{-1}B_h\) over the finitely many \(h\)'s.

For each positive integer \(n\) and each sheet number \(l\) take the union of the \(U_j\)'s whose triple begins with \(n,l\). Let \(O\) be the intersection of these countably many open sets in the boundary. Each pair \(n,l\) has indices for every group element and all strings in the corresponding batch, so each of the unions contains \(\Gamma K\). Set

\[
                   Y=\operatorname{Free}(\Gamma)
                       \cap\bigcap_{g\in\Gamma}gO ,
\]

where the free part consists of the points fixed by no nonidentity group element. It is a countable intersection of open sets because each fixed set is closed. Thus \(Y\) is an invariant \(G_\delta\) in the compact metrizable boundary and is Polish. It contains \(\Gamma K\) since freeness is invariant and \(\Gamma K\subseteq O\). Every boundary orbit is dense. To put a word into a specified prefix cylinder, prepend the prefix and a connecting letter avoiding cancellation on either side. In particular each orbit in \(Y\) is dense in \(Y\).

**The covers.** Take a graph as in the proposition and number its sheets. We may take \(r\ge1\). Choose an integer \(M\ge t_0\) with \(M>4/e\), and put \(t_j=Mj^2\), \(m_j=1\) and \(n=2rM\). The sum of the losses is at most \(4/M<e\) by the estimate in Section 6.4. If the triple of \(j\) begins with \(n,l\) and the graph has a sheet number \(l\), let \(K_j\) be the copy of \(U_j\cap Y\) on that sheet. Otherwise let \(K_j\) be empty. These sets are clopen and cover all the sheets. Two distinct points of the same \(K_j\) joined by a path of length at most \(s_j=2t_j\) would be related by a nonidentity group element of length at most \(2rMj^2\le\theta_j\). This contradicts the choice of \(U_j\). Part (c) therefore gives a clopen perfect matching on the whole graph. \(\square\)

### 6.6. What the example rules out

**A cover by partial transversals.** Take the graph with three sheets over the space \(Y\) of Proposition 6.2. On any fixed sheet, points in one orbit are connected in the graph. A generator step on a source sheet can be followed by the reverse identity move back to that sheet, and on the target sheet the reverse identity move can be taken first. Reversing paths also gives the inverse steps.

Restrict a Borel partial transversal to the copy of \(K\) on a fixed sheet and pull it back to the binary sequences. The resulting Borel set \(E\) meets each eventual-equality class at most once. For \(k=1,2,\ldots\) let \(E_k\) be the set obtained from \(E\) by flipping the \(k\)-th bit of each of its members. These sets are pairwise disjoint. Indeed a common member of \(E_j\) and \(E_k\) with \(j\ne k\) would come from two members of \(E\) that differ in exactly two bits. Flipping a bit preserves fair-coin probability, so infinitely many disjoint sets have the same probability as \(E\). Thus \(E\) has probability zero. Countably many such sets cannot cover all binary sequences.

**Reduction to a countable action.** Let \(f:Y\to Z\) be a continuous equivariant map to a Hausdorff \(\Gamma\)-space. We show that \(f\) is constant or injective on \(\Gamma K\). In particular \(f\) is constant if \(Z\) is countable, since \(K\) is uncountable.

If \(f\) is not injective on \(\Gamma K\), equivariance gives a word \(w\in K\) and another point \(w'\ne w\) of \(Y\) with \(f(w)=f(w')\). Take \(x,x'\in Y\) with different first letters. Let \(A_m,B_m\) be the length-\(m\) prefixes of \(x,x'\), respectively, for \(m\ge1\). Then \(A_m^{-1}B_m\) is reduced. By the construction of \(K\), find it in \(w\) arbitrarily far from the beginning. Write

\[
                 w=C_m A_m^{-1}B_m v_m,\qquad
                 t_m=(C_m A_m^{-1})^{-1}=A_m C_m^{-1}
\]

with \(|C_m|\to\infty\). Then \(t_m w=B_m v_m\) tends to \(x'\). Let \(d\) be the length of the longest common prefix of \(w\) and \(w'\), finite since the words differ. Once \(|C_m|>d\), the product \(C_m^{-1}w'\) cancels exactly \(d\) letters on each side of the join. A nonempty initial segment of \(C_m^{-1}\) remains. Its join with \(A_m\) is reduced, because \(A_m C_m^{-1}\) is the inverse of the reduced prefix \(C_m A_m^{-1}\) of \(w\). Thus \(t_m w'\) begins with all \(m\) letters of \(A_m\), giving \(t_m w'\to x\).

Equivariance gives \(f(t_m w)=f(t_m w')\). By continuity and uniqueness of limits, \(f(x')=f(x)\). Two points of \(Y\) with the same first letter have the same value as a third point of \(Y\) with another first letter. There is one, since \(Y\) is invariant and every orbit is dense in the boundary. This proves that \(f\) is constant. For a countable \(Z\) the image is therefore a single point, with only one target for its two sources. Thus a continuous reduction to a countable Hausdorff action cannot preserve even the ordinary Hall inequality in this example.

**Why a fixed distance would fail.** Keep the same three sheets and moves, but now use a free probability-preserving Cantor action of \(\Gamma\). Here is an explicit way to obtain one. For \(n\ge1\) let \(\Gamma_n\) be the finite set of elements of length at most \(n\). Left multiplication by \(a\) is injective on the set of those \(x\in\Gamma_n\) with \(ax\in\Gamma_n\). Extend it to a permutation of \(\Gamma_n\), and do the same for \(b\). This gives a homomorphism from \(\Gamma\) to the finite group \(\operatorname{Sym}(\Gamma_n)\). It takes each \(g\in\Gamma_n\) to a permutation that sends \(1\) to \(g\). Indeed, applying the letters of \(g\) to \(1\) from right to left never leaves \(\Gamma_n\).

Together these homomorphisms embed \(\Gamma\) into the product of the groups \(\operatorname{Sym}(\Gamma_n)\). This is a countable product of finite groups with more than one element. So it is a compact metrizable group and a Cantor space. Left translation gives a free action of \(\Gamma\) preserving normalized Haar probability.

The Hall count of Section 6.5 still applies. Take an equivariant map \(f\) from this space to the boundary of \(\Gamma\). To define one, fix a boundary point \(w\), choose a point \(z\) in each orbit and send \(gz\) to \(gw\) for all \(g\in\Gamma\). This is possible since the action is free. For \(i=a,b\) leave a point \(x\) where it is if \(f(x)\) begins with \(i^{-1}\), and move it to \(ix\) otherwise. The image under \(f\) of the resulting point is \(\varphi_i(f(x))\). Its first letter tells which generator was used and which case applied. So the two maps are injective with disjoint images, and the count follows as before. For any one fixed integer distance \(s\), freeness and continuity let us surround each point with a clopen set disjoint from all its translates by nonidentity words of length at most \(2s\). There are only finitely many such words. By compactness finitely many of these neighborhoods cover each sheet. They have separation greater than \(s\) within each member. Yet a perfect matching with clopen pieces, or even with Borel pieces, would transport the two source sheets, of total mass two, to the single target sheet, of mass one. Each of the finitely many labels preserves mass, so this is impossible. The freedom to increase the required distances from stage to stage is essential.

## 7. One matching for several topologies

To prove Theorem B we use one topology for making local choices and all the given topologies for measuring category. They need not coincide. In this section Borel always refers to the original standard Borel structure. We may assume \(V\ne\varnothing\).

### 7.1. Giving the edges locally constant names

By the Borel involution presentation [KST99, Proposition 4.10], as used in [MU16, Section 2], take countably many Borel involutions \(T_i\) of \(V\) whose nonfixed pairs are precisely the edges of \(G\). An involution can fix points where it supplies no edge. Retain the domain
\[
 D_i=\{x:T_i x\ne x\text{ and }T_k x\ne T_i x\text{ for }k<i\}.
\]
This is Borel. If \(T_i x=y\ne x\), an earlier involution takes \(x\) to \(y\) exactly when it takes \(y\) to \(x\). Thus \(T_i(D_i)=D_i\). Each edge occurs exactly once among the restrictions \(h_i=T_i\upharpoonright D_i\). Each vertex has only finitely many retained indices, one per neighbor.

Let \(\Lambda\) be the countable group generated by the original involutions. Its orbits are the components. Each generator stays inside components, and every finite path is followed by a product of generators.

Take a countable family of Borel sets that separates points, for instance a countable base of one of the given topologies. Add the classes of vertices having the same retained index list. There are countably many finite lists, and each class is Borel by testing membership or nonmembership in all \(D_i\). We may add any further countable family of Borel sets. Take all translates by \(\Lambda\) and generate a Boolean algebra by finite unions, intersections and complements.

This countable algebra separates points and is a clopen base for a new topology. Each open set is Borel as a union from a countable family of Borel sets. Each group element permutes the algebra, so it acts by a homeomorphism. Each \(D_i\) and its complement are unions of list classes. Thus the restrictions are partial homeomorphisms satisfying (LS). We never need this auxiliary topology to be Polish.

### 7.2. Securing invariance without losing category

Fix a countable base for each specified topology. For each specified topology \(\tau\), each nonempty basic open set \(O\) in that topology and each \(g\in\Lambda\), form the request
\[
 A\notin\mathcal I_{\tau,O,g},\qquad
 \mathcal I_{\tau,O,g}=
 \{E\subseteq V:gE\cap O\text{ is meager in }(O,\tau)\}.
\]
This is a \(\sigma\)-ideal because taking images respects inclusion and countable unions. It omits \(V\) by the Baire category theorem applied to the nonempty open set \(O\) of a Polish space. For every vertex \(x\) in every prescribed component also require \(A\) to lie outside the ideal of sets missing \(x\). These are countably many requests since components are countable.

**Claim.** If a Borel set \(A\) meets all these requests, then
\[
 Y=\bigcap_{g\in\Lambda}gA
\]
is invariant, Borel, comeager in each given topology and contains all the prescribed components.

**Proof.** Fix \(g,\tau\). The set \(gA\) is Borel because \(g^{-1}\) is Borel. Suppose its complement is nonmeager. Borel sets have the property of Baire, so the complement differs from an open set \(W\) by a meager set. Then \(W\) cannot be empty. Take a nonempty basic \(O\subseteq W\). Now \(gA\cap O\) is meager in \(O\), contrary to the request for this triple. Thus every \(gA\) is comeager in each topology. A countable intersection preserves both comeagerness and Borelness.

Left multiplication by \(h\in\Lambda\) permutes the indices of the intersection, giving \(hY=Y\). If \(x\) is in a prescribed component, every \(g^{-1}x\) lies in that component and hence in \(A\) by the point requests. Thus \(x\in Y\). \(\square\)

This explains the translate in each request. Knowing just that \(A\) is comeager gives no such assurance about its image under a Borel automorphism. Testing each image separately avoids any assumption about preservation of category.

### 7.3. First proof when every test has a margin

Apply Theorem C(b) in the auxiliary topology, with all the preceding ideals and \(L_j=V\) throughout. This works because a second-countable space is Lindelöf. Indeed, for each basic set contained in some member of an open cover choose one such member. They form a countable subcover.

Take \(A\) to be the resulting open set. It and its clopen choices are Borel in the original structure. The claim gives \(Y\subseteq A\), using the identity in \(\Lambda\). Every partner of a vertex of \(Y\) belongs to its component and hence to \(Y\). Restriction therefore gives a perfect matching on \(Y\). Its relation is Borel since it is a countable union of graphs of Borel moves on Borel choice sets. For instance, the graph of \(T_i\) is the inverse image of the Borel diagonal under \((x,y)\mapsto(T_i x,y)\). This proves Theorem B when \(t_0=1\).

### 7.4. Proof for any finite cutoff

To use Theorem C(c) we first build the set to be covered. We adapt the sparse sets of [MU16, Lemma 3.1] to all the requests at once. Choose
\[
 t_j=\max\{t_0,\lceil 2^{j+2}/e\rceil\},\qquad
 s_j=2t_j,\qquad m_j=1 \quad(j\ge1).
\]
The \(t_j\) are nondecreasing and
\[
 \sum_{j\ge1}2/t_j\le e\sum_{j\ge1}2^{-j-1}=e/2<e .
\]

**Step 1. Cover by separated sets.** Fix \(j\). Encode each point by the infinite binary sequence of its memberships in a countable separating family of Borel sets. Distinct points have distinct codes. For a finite binary string \(l\) let \(C_{j,l}\) be the set of points \(x\) whose code begins with \(l\) while the code of no other point of \(B_G(x,s_j)\) does. Two different points of \(C_{j,l}\) are never within distance \(s_j\). The sets \(C_{j,l}\) cover \(V\), because the ball about \(x\) is finite and a sufficiently long initial segment of the code of \(x\) excludes its other points.

Each \(C_{j,l}\) is Borel. Indeed for each of countably many words of length at most \(s_j\) in the involutions, either its endpoint equals \(x\) or the code of its endpoint must not begin with \(l\). This countable intersection tests the entire ball, since every edge is supplied by an involution.

**Step 2. Meet one request at a time.** Enumerate the ideals of Section 7.2 as \(\mathcal I_j\), repeating if necessary. For each \(j\) at least one of the sets \(C_{j,l}\) is outside \(\mathcal I_j\). Otherwise their countable union \(V\) would belong to the ideal. Choose one and call it \(C_j\). Take
\[
 A=\bigcup_{j\ge1} C_j.
\]
This Borel set is outside every listed ideal because it contains the corresponding \(C_j\). The claim gives the desired invariant set \(Y\subseteq A\).

**Step 3. Match every point of \(Y\).** Include the sets \(C_j\) in the algebra construction of Section 7.1. They are then clopen in the auxiliary topology on \(V\). Apply Theorem C(c) there with \(K_j=C_j\). Step 1 gives the separation, and we can take \(Q=C_j\) and \(m_j=1\). The resulting open set contains \(A\) and therefore \(Y\). Restrict the matching to \(Y\) as in Section 7.3. The result is a Borel perfect matching on \(Y\), which finishes the proof of Theorem B. \(\square\)

**Direct proof of Step 3 using [KL23, Lemma 3.5].** We give another way to finish after Step 2. This identifies exactly how much of the Borel conclusion follows using the earlier removal lemma. Here is the form we use. In a locally finite graph satisfying \(T(a,k)\), take \(0<a'<a\) and an integer
\[
 r\ge \max\{k,2/(a-a')\}.
\]
At points separated by more than \(2r\), choose one incident edge each. Each chosen edge must extend separately to a matching covering the ball of radius \(r\) about its point. The lemma gives \(T(a',r)\) after removing the endpoints of all these edges. Section 1.1 explains the equivalence of the two formulations of the cut condition.

Start on \(Y\) with \(a_0=e\). The condition \(T(e,t_0)\) passes to \(G\upharpoonright Y\), since \(Y\) is a union of components. At step \(j\) put \(a_j=a_{j-1}-2/t_j\). The sum estimate at the start of this subsection gives \(a_j\ge e/2>0\). Suppose the current graph has \(T(a_{j-1},t_{j-1})\). Take all remaining vertices of \(Y\cap C_j\) as centers. Their mutual distances are greater than \(s_j=2t_j\), since deletion can only increase distance. The lemma applies numerically with \(r=t_j\), because \(2/(a_{j-1}-a_j)=t_j\).

At each center a qualifying edge exists by ordinary Tutte on its component. Here is how to choose one Borelly. Enumerate finite lists of pairs of words in the involutions. Evaluate each list at the center to propose the endpoints of finitely many edges. Check that the endpoints remain, that the edges belong to the graph, that all listed endpoints are distinct, and that the list covers the current ball of radius \(t_j\). For this last test, check every word of length at most \(t_j\) whose intermediate vertices and endpoint remain. These countably many Borel tests visit the whole ball, since every path there is realized by a word. A successful finite list exists by taking the edges of an ordinary matching incident to this finite ball. At each center take the first involution \(T_i\) for which some successful list contains the edge from the center to its image under \(T_i\), and choose this edge.

The chosen edges are disjoint by separation. Their endpoints form a Borel set. Indeed the chosen partner is given on Borel pieces by one of countably many involutions and each such map sends Borel sets to Borel sets. The removal lemma gives \(T(a_j,t_j)\) on the remaining Borel graph, completing the induction. Every vertex belongs to some \(C_j\), so it is matched by its step at the latest. The countable union of the chosen Borel matchings is the desired Borel perfect matching. \(\square\)

### 7.5. Two consequences

**Matching one side.** Suppose \(A,B\) are Borel sides of a locally finite Borel graph and strict Hall expansion holds only on \(A\). On an invariant set \(Y\) with all the coverage properties of Theorem B there is a Borel matching covering \(A\cap Y\).

Attach trees as in the proof of Corollary 2.1. The new vertex set is the product of \(V\) with the countable set of binary words, where the empty word gives the old space. The edges to children are graphs of Borel maps, so the enlarged graph is Borel. The count in that proof gives strict Hall on both sides.

Each original topology and the discrete topology on the words give a product topology, which is Polish. Apply Lemma 3.1 and Theorem B with these topologies, prescribing the enlarged components of the original requests. Intersect the resulting invariant set with the old space. This preserves comeagerness there because the old space is open in the product. Keeping precisely the old matching edges covers every retained vertex of \(A\), since it has only old neighbors.

**Baire paradoxical decompositions.** Suppose a group acts by Borel automorphisms on a Polish space \(X\) and two disjoint copies of \(X\) inject into \(X\) by finitely many group moves. We recover the Baire conclusion of [MU16, Theorem 1.1], and for any number \(m\ge2\) of copies. Let \(S_0\) be the finite set of the moves used. For every finite \(F\subseteq X\) the \(2|F|\) images lie in \(S_0F=\{sx:s\in S_0,\ x\in F\}\). Applying this bound \(m+1\) times gives \(|S_0^{m+1}F|\ge2^{m+1}|F|\ge2m|F|\).

Join one tagged source copy of \(X\) to \(m\) tagged target copies by all moves in the set \(S\) that consists of the identity and the inverses of the elements of \(S_0^{m+1}\). A finite set of targets with projection \(F\) has size at most \(m|F|\). Its neighbors in the source copy include a copy of \(S_0^{m+1}F\), which is at least twice as large. Each source has \(m\) neighbors with its own coordinate, one in each target copy, and these are different for different sources. Thus both Hall margins are at least 1.

Apply Theorem B to the topological sum and complete the matching on the remaining components by Section 1.1. For each pair select the first realizing move in a fixed order on \(S\). On the good set this is a Borel choice at each end, by finitely many Borel comparisons. On each copy the exceptional set is meager. Every subset of it has the property of Baire. Thus every piece at either end, being a Borel set modified on a meager set, has the property of Baire. The matching partitions the source copy into finitely many pieces whose translates fill the \(m\) copies without overlap. The next section gives the clopen version for countable spaces.

## 8. From a matching to a decomposition

### 8.1. One source and several targets

Let a group \(\Gamma\) act by homeomorphisms on a nonempty countable regular Hausdorff space \(X\). The group need not be countable. For example it can consist of all homeomorphisms of \(X\). Write \(sx\) for the action of \(s\in\Gamma\) on \(x\in X\). We make two choices at each point of \(X\). Which of \(m\) copies shall receive it? Which group element shall move it there?

Fix \(m\ge2\) and a finite set \(S\subseteq\Gamma\) of allowed moves. Let \(P_{s,j}\) consist of the points sent by \(s\) to copy \(j\). We want the two partitions

\[
 X=\bigsqcup_{j=1}^m\bigsqcup_{s\in S}P_{s,j},
 \qquad
 X=\bigsqcup_{s\in S}sP_{s,j}\quad(1\le j\le m).
\]

The first says that each point leaves once. The second says that each point in each copy receives exactly one arrival. We call this a *decomposition into \(m\) copies*. The pieces may be empty. For a clopen decomposition all the \(P_{s,j}\) must be clopen in \(X\).

Keep the points of the source separate from those of the targets by giving them tag 0. Give the targets tags \(1,\ldots,m\). On the disjoint union of these copies put the labels

\[
 h_{s,j}(x,0)=(sx,j),\qquad s\in S,\quad 1\le j\le m.
\]

![Two different source points in copy zero are sent by possibly different moves to copies one and two.](figures/copies.png) *Figure 6. Two edges of a matching for \(m=2\). Each source uses one move and one tag. The two arrivals can have the same underlying coordinate because the tags differ.*

Each label is a homeomorphism from the whole source to one whole target. The label lists are constant on each copy. A perfect matching chooses exactly one edge out of each source and into each target. Thus reading the label at each source gives the two partitions above. Even when different labels give the same edge we know which move to use, because the clopen matching of Theorem A specifies a label.

Write \(SE=\{sx:s\in S,\ x\in E\}\). Suppose that \(S=S^{-1}\), \(1\in S\), and

\[
                 |SE|\ge 2m|E|\qquad(E\subseteq X\text{ finite}).
\]

Why is the factor \(m\) useful? Different target copies may ask for the same sources. For a finite set \(F\) of targets let \(E_j=\{x:(x,j)\in F\}\) and \(E=\bigcup_j E_j\). The neighbors of \(F\) in the source are a single copy of \(S^{-1}E\). A point of \(E\) occurs with at most \(m\) tags, so

\[
 |N(F)|=|SE|\ge 2m|E|\ge 2\sum_{j=1}^m |E_j|=2|F|.
\]

For example, if \(m=2\) and both targets request the same set \(E\), then \(F\) has \(2|E|\) points but the source must supply them all from \(SE\). Our bound gives at least \(4|E|\) possible sources.

In the other direction a source set with projection \(E\) has \(m\) disjoint copies of \(SE\) as neighbors. Since \(1\in S\), this gives at least \(m|E|\ge2|E|\) neighbors. The tagged space is countable and regular, with clopen sides. Theorem A applies with Hall margin 1. We have proved that the displayed expansion of \(S\) suffices for a decomposition into \(m\) copies with at most \(m|S|\) clopen pieces.

### 8.2. The clopen Tarski alternative

A finitely additive probability on an algebra of subsets of \(X\) is a nonnegative function on that algebra with value 1 on \(X\) which adds on disjoint pairs. It is invariant if \(\mu(gE)=\mu(E)\) for every \(g\in\Gamma\) and every set \(E\) in the algebra. We use two invariant algebras, the clopen sets and the algebra of all subsets. Neither definition requires countable additivity.

**Theorem 8.1 (clopen Tarski alternative).** Under the hypotheses of §8.1 the following are equivalent.

1. There is no invariant finitely additive probability on all subsets of \(X\).
2. There is no invariant finitely additive probability on the clopen subsets of \(X\).
3. There is a finite clopen decomposition of \(X\) into \(m\) copies for some \(m\ge2\).
4. There is such a decomposition for every \(m\ge2\).

In the classical alternative the pieces are arbitrary subsets [CGH99, TW16]. Here the action may have stabilizers, and the finite list of moves can depend on the action and on \(m\).

**Proof.** Suppose a decomposition as in 3 exists. An invariant probability on the clopens would give

\[
  1=\sum_{j=1}^m\sum_{s\in S}\mu(P_{s,j})
   =\sum_{j=1}^m\sum_{s\in S}\mu(sP_{s,j})
   =\sum_{j=1}^m 1=m.
\]

The first and last equalities use the two different partitions in §8.1. Thus 3 implies 2. Restricting a probability to the clopens shows that 2 implies 1, and 4 implies 3 by taking \(m=2\).

It remains to obtain expansion from 1. We first show that some finite \(S_0\subseteq\Gamma\) and some \(\varepsilon>0\) satisfy

\[
               |S_0F|\ge(1+\varepsilon)|F|
                \qquad(F\subseteq X\text{ finite}).
\]

Suppose there are none. Then for every finite set \(K\subseteq\Gamma\) containing the identity and every integer \(n\ge1\) there is a nonempty finite set \(F=F_{K,n}\) with \(|KF|<(1+1/n)|F|\). If \(g\in K\), then \(F,gF\subseteq KF\). Thus fewer than \(|F|/n\) points of \(gF\) lie outside \(F\). The two sets have equal size, so

\[
                    |F\setminus gF|=|gF\setminus F|<|F|/n.
\]

Give \(F\) uniform mass, writing \(\mu_{K,n}(E)=|E\cap F|/|F|\) for every \(E\subseteq X\). Let \(g\in K\). The points of \(gE\cap F\) lie in \(g(E\cap F)\) or in \(F\setminus gF\). The points of \(g(E\cap F)\) lie in \(gE\cap F\) or in \(gF\setminus F\). Hence

\[
 |\mu_{K,n}(gE)-\mu_{K,n}(E)|
 \le \frac{|gF\setminus F|}{|F|}
 <\frac1n.
\]

To take a limit on *all* subsets at once, choose an ultrafilter on the set of pairs \((K,n)\) that contains all the sets

\[
 \{(K',n'):K\subseteq K',\ n\le n'\}.
\]

There is one, since any finitely many of these sets have a common member. Let \(\mu(E)\) be the limit of \(\mu_{K,n}(E)\) along the ultrafilter. Limits of bounded families of real numbers along an ultrafilter exist and respect sums. So \(\mu\) is a finitely additive probability on all subsets of \(X\). Every \(g\in\Gamma\) lies in some \(K\), and \(n\) can be arbitrarily large. Thus \(\mu\) is invariant, contradicting 1.

Adding elements to \(S_0\) can only enlarge the sets \(S_0F\). So we may assume that \(S_0\) contains the identity and the inverses of its elements. Since \(S_0F\) is finite when \(F\) is finite, we can apply expansion successively to \(F,S_0F,S_0^2F,\ldots\). Choose \(k\) with \((1+\varepsilon)^k\ge2m\). Then \(S=S_0^k\), the set of products of \(k\) elements of \(S_0\), is symmetric, contains 1 and satisfies \(|SF|\ge2m|F|\). Section 8.1 gives 4. \(\square\)

An action is *free* if \(gx=x\) implies \(g=1\) for every \(x\). A group is *amenable* if its left action on itself has an invariant finitely additive probability on all subsets.

**Corollary 8.2 (one move list for all free actions).** For a nonamenable group and each \(m\ge2\), one finite set \(S=S(\Gamma,m)\) works in §8.1 for every free action on a nonempty countable regular Hausdorff space by homeomorphisms. For an amenable group no action on a nonempty set has such a finite decomposition, even with arbitrary pieces.

**Proof.** For the nonamenable group choose \(S\) by the expansion argument on \(\Gamma\) itself. In a free action, for any \(x\) the map \(g\mapsto gx\) is a bijection from \(\Gamma\) to the orbit of \(x\) and commutes with left multiplication. It transfers the same expansion bound to that orbit. Split any finite set among the orbits it meets. Expanding these parts by \(S\) keeps them in disjoint orbits, so the bounds add. Apply §8.1. Only the moves are fixed in advance. The clopen pieces can depend on the action.

Conversely, push an invariant probability on \(\Gamma\) forward along \(g\mapsto gx\) for any \(x\). The inverse image of \(sE\) is the left translate by \(s\) of the inverse image of \(E\), so this gives an invariant probability on all subsets of \(X\). The mass computation in Theorem 8.1 now applies to arbitrary pieces. \(\square\)

### 8.3. How much of the topology must a mean see?

A mean on \(C_b(X)\), the bounded continuous real functions, is a positive linear functional \(M\) with \(M(1)=1\). Invariance means \(M(f\circ g)=M(f)\) for all \(f\) and \(g\in\Gamma\).

**Corollary 8.3 (invariant means).** Under the hypotheses of §8.1 the following four existence statements are equivalent.

1. There is an invariant finitely additive probability on all subsets of \(X\).
2. There is one on the clopens of \(X\).
3. There is an invariant mean on \(C_b(X)\).
4. The induced action on the Stone–Čech compactification \(\beta X\) admits an invariant regular Borel probability.

For a free action each is equivalent to amenability of \(\Gamma\).

**Proof.** The equivalence of 1 and 2 follows by negating the first two conditions of Theorem 8.1. This is an existence statement. It makes no claim about extending a given probability.

For 1 implies 3 we use the sets \(F_{K,n}\) and the ultrafilter in the proof of Theorem 8.1. These sets exist. Otherwise the finite sets would expand, and the decomposition obtained there would contradict 1. For a bounded real function \(f\) on \(X\) let \(M(f)\) be the limit along the ultrafilter of the averages of \(f\) over \(F_{K,n}\). This is linear, positive and normalized. If \(g\in K\), the sums of \(f\circ g\) and of \(f\) over \(F=F_{K,n}\) differ by at most \(\|f\|\,(|gF\setminus F|+|F\setminus gF|)\le 2\|f\|\,|F|/n\). So \(M\) is invariant, and restriction to \(C_b(X)\) gives 3. Conversely, \(E\mapsto M(\mathbf1_E)\) on clopen \(E\) gives 2, since those indicators are continuous.

A countable regular Hausdorff space has a clopen base. In particular it is completely regular, as a clopen indicator separates a point from a closed set not containing it. The Stone–Čech extension property identifies \(C_b(X)\) with \(C(\beta X)\) by restriction. Each homeomorphism of \(X\) extends to \(\beta X\), and the inverse and composition laws hold there by density. Restriction thus respects the actions. The Riesz representation theorem on the compact Hausdorff space \(\beta X\) identifies means with regular Borel probabilities, with invariance in both directions by uniqueness. This proves the equivalence of 3 and 4. The last assertion follows from Corollary 8.2 and Theorem 8.1. \(\square\)

In particular let \(G\) be a countable group with any regular Hausdorff topology making all left translations homeomorphisms. Apply the corollary to the abstract group acting freely on the topological space \(G\). There is a left-invariant mean on \(C_b(G)\) exactly when the abstract group is amenable. This includes every countable Hausdorff topological group. In the terminology of [GH17], it characterizes B-amenability in this class. The argument uses continuity of the individual translations and does not assume joint continuity of the action on the compactification.

### 8.4. Comparing two sets

Two sets \(P,Q\subseteq X\) are *equidecomposable* if there are finitely many pieces \(P_i\) and moves \(g_i\in\Gamma\) with

\[
                  P=\bigsqcup_i P_i,\qquad Q=\bigsqcup_i g_iP_i .
\]

Call \(P\) *paradoxical* if two disjoint subsets of \(P\) are each equidecomposable with \(P\). These definitions allow arbitrary pieces.

**Corollary 8.4.** Let \(P,Q\) be nonempty clopen sets in the action of §8.1, with \(P\) paradoxical. The following are equivalent.

1. \(P,Q\) are equidecomposable.
2. They are equidecomposable with pieces clopen in \(X\).
3. Each is covered by finitely many translates of the other.

**Proof.** Condition 2 implies 1. In any equidecomposition the translates \(g_iP\) cover \(Q\), and \(g_i^{-1}Q\) cover \(P\). This proves 3 from 1.

Assume 3. Choose covers \(P\subseteq\bigcup_{i=1}^N t_i Q\) and \(Q\subseteq\bigcup_{i=1}^N u_i P\), repeating translates to equalize the lengths. Paradoxicality gives two injections of \(P\) into itself with disjoint images, each using moves in a common finite set \(A\). Thus \(|AE\cap P|\ge2|E|\) for finite \(E\subseteq P\). Iterate the operation \(E\mapsto AE\cap P\). After \(k\) steps the result has size at least \(2^k|E|\) and lies in \(A^kE\cap P\). Take \(B=A^k\) with \(2^k\ge2N\).

The two covers have different uses. Starting with a finite \(E\subseteq P\), expand first. At least one \(t_iQ\) contains at least \(2|E|\) points of \(BE\cap P\). Move them back by \(t_i^{-1}\). We have proved

\[
           |SE\cap Q|\ge2|E|,\qquad S=\bigcup_{i=1}^N t_i^{-1} B.
\]

Starting with a finite \(F\subseteq Q\), first find \(u_iP\) containing at least \(|F|/N\) points of \(F\). Move those points back into \(P\) by \(u_i^{-1}\) and then expand by \(B\). We obtain

\[
           |S'F\cap P|\ge2|F|,\qquad S'=\bigcup_{i=1}^N B u_i^{-1}.
\]

Use separate tagged copies of \(P\) and \(Q\), even if they overlap in \(X\). For each \(s\in S\cup(S')^{-1}\) take the map \(x\mapsto sx\) from \(P\cap s^{-1}Q\) onto \(Q\cap sP\). The domains and ranges are clopen and the list is finite. Source neighbors include \(SE\cap Q\). Target neighbors include \(S'F\cap P\), since the inverses of the moves of \(S'\) occur on the list. Theorem A gives 2. Its pieces are clopen in \(P\), hence in \(X\). \(\square\)

### 8.5. Matching along prescribed generators

In §8.2 we could lengthen the moves until we had enough expansion. What if we are allowed only one step in a given generating set?

**Corollary 8.5 (Schreier graphs).** Suppose a finitely generated nonamenable group \(\Gamma\) acts freely as in §8.1. Let \(S\) be a finite symmetric generating set omitting the identity. There are clopen \(P_s\subseteq X\) with

\[
                    X=\bigsqcup_{s\in S}(P_s\sqcup sP_s).
\]

In particular a fixed-point-free involution of \(X\) can be given on finitely many clopen pieces by elements of \(S\).

**Proof.** Join \(x\) to \(sx\) for all \(x\in X\) and \(s\in S\). By freeness each \(x\) has exactly \(|S|\) neighbors. For a finite set \(E\subseteq X\) let \(\partial E\) be the set of edges with exactly one end in \(E\). We bound \(|\partial E|\) from below in two ways and then count the edges of a test.

**In terms of \(|E|\).** As in the proof of Corollary 8.2 there is a finite set \(S'\subseteq\Gamma\) with \(|S'E|\ge2|E|\) for every finite \(E\subseteq X\). Let \(\ell_g\) be the number of points \(x\in E\) with \(gx\notin E\). If \(ghx\notin E\) for a point \(x\in E\), then \(hx\notin E\), or \(g\) takes the point \(hx\) of \(E\) out of \(E\). So \(\ell_{gh}\le\ell_g+\ell_h\). For a generator \(s\) the edges \(\{x,sx\}\) with \(x\in E\) and \(sx\notin E\) are different members of \(\partial E\), so \(\ell_s\le|\partial E|\). Write each \(g\in S'\) as a product of \(n_g\) generators. Then \(\ell_g\le n_g|\partial E|\), and

\[
 2|E|\le|S'E|\le|E|+\sum_{g\in S'}\ell_g\le|E|+\sum_{g\in S'}n_g|\partial E|.
\]

This gives \(|E|\le R|\partial E|\) with \(R=\sum_{g\in S'}n_g\). A set with one point shows that \(R>0\).

**In terms of the degree.** We show that \(|\partial E|\ge|S|\) if \(E\) is nonempty. It is enough to consider the part of \(E\) in one orbit. By freeness we may then take \(X=\Gamma\) with left multiplication. Right translations preserve this graph, so we may also assume \(1\in E\).

Among the finite sets containing 1 consider those with the fewest edges in the boundary, and let \(K\) be a smallest one of these. Let \(k\in K\). The set \(Kk^{-1}\) also contains 1. It has as many elements and as many boundary edges as \(K\). For any finite sets \(D,D'\) we have

\[
 |\partial(D\cap D')|+|\partial(D\cup D')|\le|\partial D|+|\partial D'|,
\]

since the right side counts each edge at least as often as the left. For \(D=K\) and \(D'=Kk^{-1}\) this shows that \(K\cap Kk^{-1}\) has the fewest boundary edges too. By the choice of \(K\) it is not smaller than \(K\), so \(Kk^{-1}=K\). Thus \(K\) is a finite subgroup.

Let \(b\) be the number of generators outside \(K\). Then \(b\ge1\), since \(S\) generates \(\Gamma\), which is infinite because it is not amenable. Each of these generators leads from every point of \(K\) out of \(K\). At most \(|K|-1\) generators lie in \(K\), since \(1\notin S\). Hence

\[
 |\partial E|\ge|\partial K|\ge b|K|\ge b+|K|-1\ge|S|.
\]

**Counting the edges of a test.** Delete a finite set \(A\) of vertices, take a finite collection \(\mathcal C\) of finite odd components, and let \(F\) be their union with \(A\). At least \(|S|\) edges leave each component in \(\mathcal C\), and they all end in \(A\). The edges in \(\partial F\) also have one end in \(A\), and the other end lies outside \(F\). There are \(|S|\) edges at each vertex of \(A\). Therefore

\[
 |S||A|\ge|S||\mathcal C|+|\partial F|,\qquad
 |A|-|\mathcal C|\ge\frac{|\partial F|}{|S|}\ge\frac{|F|}{R|S|}.
\]

So the graph has Tutte margin \(1/(R|S|)\). Compare [KL23, Lemma 3.6].

The maps \(h_s(x)=sx\) have no fixed points and every signed label is present everywhere. Theorem O gives the partition. Use \(s\) on \(P_s\) and \(s^{-1}\) on \(sP_s\) to exchange partners. These maps on clopen pieces give a homeomorphism, and \(s^{-1}\in S\) by symmetry. \(\square\)

**Why the graph theorem without sides matters.** In the free group on \(a,b\), take \(a,b,ab\) and their inverses as generators. The vertices \(1,b,ab\) form a triangle. Even if we use only \(a,b\) and their inverses so that every component is a tree, the sides need not be clopen.

To see this, let \(X=\Gamma\times\mathbb N_0\) with left multiplication in the first coordinate. Isolate the points at positive levels. Give \((g,0)\) the basic neighborhoods

\[
   U(g,M)=\{(g,0)\}\cup
           \bigcup_{n\ge M}\{(g,n),(ga^{2n+1},n)\},\qquad M\ge1.
\]

For \(g\ne h\) the tails at \(g,h\) can meet only at a level where \(h=ga^{2n+1}\) or \(g=ha^{2n+1}\). There are only finitely many such levels. This separates the level-zero points, and shortening the tails avoids any given isolated point. Each \(U(g,M)\) is also closed, since at any other level-zero point a sufficiently short tail misses it. We have a countable regular Hausdorff space. Multiplication by \(s\) sends \(U(g,M)\) to \(U(sg,M)\), so the action is by homeomorphisms.

In a clopen bipartition, the side of \((1,0)\) would contain both \((1,n)\) and \((a^{2n+1},n)\) for every large \(n\). They are joined by a path of \(2n+1\) generator steps. Its endpoints must be on opposite sides, a contradiction. Corollary 8.5 still gives the matching.

## 9. Changing the action or extending it

In Theorem B we fix the graph and find a large invariant set of vertices. We now use category in a different space. Fix the group and the Cantor space, and let the action vary. We shall find a large set of **actions**. For each of them the matching will cover **every vertex** under the ordinary Hall or Tutte inequalities.

There is also a way to keep the original action as a factor. One extension will work for all strictly expanding matching problems and will leave any prescribed countable family of orbits in singleton fibers. The example at the end of this section explains the role of strict expansion in that assertion.

### 9.1. Finite systems of set equations

Fix a countable group \(\Gamma\) and a Cantor space \(X\). In Section 9 a group always acts on a topological space by homeomorphisms. Here a Cantor space is a nonempty compact metrizable zero-dimensional space without isolated points. We use the characterization that all such spaces are homeomorphic. In particular every nonempty clopen subset of \(X\) is a Cantor space.

A *system* consists of finitely many equations between sets obtained from clopen constants and finitely many unknown subsets by Boolean operations and translations by named elements of \(\Gamma\). Inclusions and disjoint unions abbreviate equations. For example,

\[
                     P\subseteq C,\qquad gP\sqcup Q=D
\]

asks for \(P\cap C=P\), \(gP\cap Q=\varnothing\) and \(gP\cup Q=D\). A clopen solution assigns clopen sets to all the unknowns. On an *extension*, a space \(Y\) with a \(\Gamma\)-action and a continuous equivariant surjection \(\pi:Y\to X\), use \(\pi^{-1}C\) for each constant \(C\). In the same way we can ask for a solution by arbitrary subsets of a set \(\Omega\) on which \(\Gamma\) acts. Given an equivariant map \(\omega\mapsto x_\omega\) from \(\Omega\) to \(X\), use the inverse images of the constants.

Write \(\mathcal A\) for the space of actions on \(X\) by homeomorphisms, with uniform convergence for each group element. Let \(\mathcal M\) be the subspace of minimal actions, those with every orbit dense.

**Theorem 9.1 (generic actions).** In each of \(\mathcal A\) and \(\mathcal M\) there is a dense \(G_\delta\) of actions for which the following holds simultaneously for every system. If the system has a solution by arbitrary subsets of a set \(\Omega\) as above, and the points \(x_\omega\) are dense in \(X\), then it has a clopen solution on \(X\).

For \(\Omega=X\) this says that a solution by arbitrary subsets of \(X\) suffices. We can also take \(\Omega=Y\) for any extension \(Y\), and forget its topology.

The statement about \(\mathcal M\) is useful when that subspace is nonempty. The group elements in the system must remain the same, a point that will matter when they specify the allowed edges.

**Earlier forms of this theorem.** The principle is known. Barbina and Zambella [BZ12, Lemma 2.4] start from a countable saturated model of a small complete theory with quantifier elimination and add finitely many relation and function symbols. They consider the expansions that satisfy given axioms, which have to be universal modulo the theory. Such an expansion is *existentially closed* if it solves every quantifier-free condition with parameters that has a solution in some larger model of the axioms. The existentially closed expansions form a comeager set.

To apply this to \(\mathcal A\), let the model consist of the algebra of clopen subsets of \(X\) and of a second sort. The second sort contains a name for each element of \(\Gamma\) and infinitely many further elements. Add one function \(F(i,C)\) with values in the algebra. If \(i\) is the name of \(g\), the axioms say that \(F(i,\cdot)\) is the action of \(g\). They say nothing about the further elements, and by the Kuratowski–Ulam theorem we can ignore the values there. A Cantor extension of \(X\) gives a larger model. So an existentially closed action solves every system that has a clopen solution on some Cantor extension. For \(\mathcal M\) add all universal sentences that hold for every minimal action. They define the closure of \(\mathcal M\), in which \(\mathcal M\) is a dense \(G_\delta\).

Doucha, Melleray and Tsankov [DMT25, Proposition 2.2] show that a Cantor action is a limit of conjugates of each of its Cantor extensions. This is the approximation step below without constants. For minimal actions compare [Mel25, Propositions 3.4 and 4.7]. For systems without constants the theorem also follows from Thornton's results on weak containment. A generic action in \(\mathcal A\), and likewise in \(\mathcal M\), weakly contains every action of its class [Tho25, Theorem 2.47, Proposition 3.4 and Corollary 3.5]. So it has a clopen solution of every system without constants for which some action of the class has one.

We give a direct proof. It keeps the constants in place and starts from arbitrary subsets.

**Proof.** We first describe the neighborhoods used to approximate an action. Then we show why the ability to solve a system on an extension supplies approximations in every neighborhood.

**The action spaces.** Fix a compatible metric on \(X\). The continuous maps from \(X\) to \(X\) with the uniform metric form a complete separable space. Completeness follows from uniform convergence. For separability, approximate a map by one which is constant on the cells of a finite clopen partition and takes values in a fixed countable dense set. Uniform continuity gives such approximations of arbitrary accuracy. There are only countably many clopens because each is a finite union of members of a countable clopen base.

An action is a family \((f_g)_{g\in\Gamma}\) of such maps with \(f_1=\mathrm{id}\) and \(f_{gh}=f_gf_h\) for all \(g,h\). The inverse of \(f_g\) is then \(f_{g^{-1}}\). These equations are closed in the countable power of our space of maps, since composition is continuous in the uniform topology on a compact space. Thus \(\mathcal A\) is Polish.

A basic neighborhood can be specified by finitely many identities \(gC=D\) between clopen sets. Such an identity is open. Uniformly close maps send \(C\) into \(D\) and the complement into the complement, which gives equality by surjectivity. Conversely, cover \(X\) by finitely many clopen sets of small diameter and prescribe their inverse images under finitely many group elements. The old and new values at every point then lie in one of these small sets.

Minimality is equivalent to requiring that the translates of each nonempty clopen set cover \(X\). Indeed this says that every orbit meets every such set. Compactness reduces each cover to a finite one. A fixed finite cover persists when the images of its clopen sets are fixed, so the requirement for any one clopen is open. Thus \(\mathcal M\) is a \(G_\delta\) subspace of a Polish space and is Polish as well.

**Approximation for one system.** Work throughout in the selected action space. For the chosen system let \(U\) consist of the actions with a clopen solution. To retain any particular solution, it suffices to retain finitely many clopen images, one for each translation used in evaluating the equations. Thus \(U\) is open.

Suppose the action \(\alpha\) has a clopen solution on a compact metrizable zero-dimensional extension \(Y\). We can arrange that \(Y\) is Cantor.

* In \(\mathcal A\) take the product with a Cantor space on which the action is trivial. Pull the solution back by the first projection. The product has no isolated points.
* In \(\mathcal M\) take a minimal nonempty closed invariant subset of \(Y\). It exists because any descending chain of such sets has nonempty intersection by compactness. It projects onto \(X\), since its image is nonempty, closed and invariant. Restriction preserves the solution. An open singleton there would have translates covering the space by minimality. A finite subcover would make the space finite, impossible since it projects onto \(X\).

Keep the notation \(\pi:Y\to X\) and denote the action upstairs by \(\beta\). Given a basic neighborhood of \(\alpha\), take the finite clopen partition formed by all the constants in our system and **both sides** of the prescribed neighborhood identities. Its atoms are the nonempty sets obtained by choosing each generating set or its complement and intersecting the choices.

For each atom \(C\) choose a homeomorphism \(\pi^{-1}C\to C\). Pasting these on their clopen domains gives a homeomorphism \(b:Y\to X\). Although \(b\) need not equal \(\pi\), we have \(b(\pi^{-1}D)=D\) for every union \(D\) of atoms. This is all we need. In fact if \(\alpha(g)C'=D'\) is prescribed, then

\[
 b\beta(g)b^{-1}(C')
   =b\beta(g)(\pi^{-1}C')
   =b(\pi^{-1}D')=D'.
\]

Thus the conjugate action \(g\mapsto b\beta(g)b^{-1}\) lies in the neighborhood. It is minimal if \(\beta\) is minimal. Taking images of the solution under \(b\) preserves every Boolean operation and translation for this conjugate action, and sends the lifted constants to the original constants. We have found an element of \(U\) in every neighborhood of \(\alpha\), so \(\alpha\in\overline U\).

**From approximation to a solution.** The boundary \(\overline U\setminus U\) is closed with empty interior. Indeed any open set meeting \(\overline U\) must meet \(U\). Outside this boundary, the implication just proved puts \(\alpha\) in \(U\) whenever a clopen solution exists on such an extension. Numbering the unknowns by integers, there are only countably many systems, since \(\Gamma\) and the clopen algebra are countable and expressions are finite. Discard all their boundaries. The Baire category theorem leaves a dense \(G_\delta\) with this implication for all systems at once.

**Encoding an arbitrary solution.** It remains to construct such an extension from arbitrary solution sets \(P_1,\ldots,P_r\subseteq\Omega\). Put \(L=\{0,1\}^r\) and record the answers along the orbit of \(\omega\) in a function \(c_\omega\in L^\Gamma\),

\[
             c_\omega(g)_i=\mathbf 1_{P_i}(g^{-1}\omega).
\]

Use the left shift \((hc)(g)=c(h^{-1}g)\). The inverse in the definition gives \(c_{h\omega}=hc_\omega\), since \(g^{-1}h\omega=(h^{-1}g)^{-1}\omega\). Thus \(\omega\mapsto(x_\omega,c_\omega)\) is equivariant. Its image has a compact metrizable zero-dimensional closure \(Y\subseteq X\times L^\Gamma\). The closure is invariant. It projects onto \(X\), since the projection is closed and contains the dense set of all \(x_\omega\).

On \(Y\) choose the \(i\)-th unknown by the test \(c(1)_i=1\) at \((x,c)\). This test is clopen. At \((x_\omega,c_\omega)\) it reads exactly whether \(\omega\) belongs to \(P_i\). Equivariance gives the corresponding statement for translated sets, so each equation holds on the dense set of these points. A disagreement between two clopens would be open and would meet that set. Hence the equations hold on all of \(Y\). The encoding needed no measurability of the sets \(P_i\). \(\square\)

**Variant with an invariant probability.** In the subspace of actions admitting an invariant Borel probability, a generic action converts every solution of a system by *Borel* subsets of \(X\) into a clopen solution.

This subspace is closed [Mel25, Proposition 4.4]. To see it, suppose \(\alpha_n\to\alpha\) and \(\mu_n\) is invariant for \(\alpha_n\). By weak compactness of probabilities on a compact metric space, pass to a subsequence with weak limit \(\mu\). For fixed \(g\) and clopen \(C\) we eventually have \(\alpha_n(g)C=\alpha(g)C\). The indicators of \(C\) and \(\alpha(g)C\) are continuous, so passing to the limit gives \(\mu(C)=\mu(\alpha(g)C)\). Clopens generate the Borel sets and two probabilities agreeing on this algebra agree everywhere.

For a solution by Borel subsets of \(\Omega=X\) the encoding map \(x\mapsto(x,c_x)\) is Borel, since each coordinate is Borel. It carries an invariant probability forward to one on \(Y\). The product with a trivial Cantor action preserves existence of an invariant probability by taking the product with a point mass. Conjugating transports this probability to \(X\). The approximations therefore stay inside the closed subspace, and deleting the relative boundaries there proves the assertion.

### 9.2. Ordinary matching tests on a generic action

Use a clopen vertex set \(V\) in finitely many numbered copies of \(X\). Each of finitely many labels is a map

\[
                  h_i(x,j)=(g_i x,k)
\]

on a clopen domain \(D_i\subseteq V\) in copy \(j\), with image in \(V\). Both copy indices may depend on \(i\). Exclude loops, but allow different labels to give the same edge.

**Corollary 9.2.** For every action in the dense \(G_\delta\) of Theorem 9.1, all such presentations satisfy the following equivalences.

* In a bipartite graph, where the sides can be arbitrary sets, a clopen perfect matching exists exactly when Hall's inequalities hold for every finite set in either side. For clopen coverage of one side that is clopen, only that side's inequalities are needed.
* In general, a clopen perfect matching exists exactly when deleting any finite vertex set \(S\) leaves at most \(|S|\) finite odd components.

**Proof.** Suppose the stated inequalities hold. Sections 1.1 and 1.4 give an ordinary matching that covers the requested vertices. No regularity is needed for this choice.

For each matched edge choose one realizing label and a direction in which that label takes its initial vertex to the other endpoint. Write \(P_i\) for the initial vertices assigned label \(i\). In the perfect case the requirements are

\[
           P_i\subseteq D_i,\qquad
           V=\bigsqcup_i \bigl(P_i\sqcup h_i(P_i)\bigr).
\]

Each set lies in its named copy. Reading the partition one copy at a time and dropping the tags gives finite Boolean equations on \(X\). For one-sided coverage keep the disjointness conditions and require only that the union contain the specified side. The matching just chosen solves the equations by arbitrary sets. Theorem 9.1 gives a clopen solution with the same moves. Conversely any matching covering the requested vertices gives Hall's inequalities on a covered side by counting distinct partners. In a perfect matching each finite odd component after deletion needs a partner in \(S\), distinct for different components. \(\square\)

### 9.3. The number of pieces

For a Cantor action let \(p_m(X)\) be the least number of nonempty clopen pieces making \(m\) copies as in §8.1. Let \(t_m(\Gamma)\) be the corresponding minimum for the left action on \(\Gamma\), allowing arbitrary pieces. Use \(\infty\) if no finite decomposition exists.

**Corollary 9.3.** On the same dense \(G_\delta\) as in Theorem 9.1,

\[
                       p_m(X)=t_m(\Gamma)\qquad(m\ge2).
\]

More precisely, any finite list of allowed pairs \((s,j)\) of a move and an output tag works on \(X\) with clopen pieces exactly when it works on \(\Gamma\) with arbitrary pieces. Listed pieces may be empty.

**Proof.** In one direction fix any \(x\in X\) and take inverse images of the pieces under \(h\mapsto hx\). Equivariance preserves the two partitions in §8.1. This argument works for every action, even when the orbit map is many-to-one.

For the converse let \(\Gamma\) act on \(\Omega=X\times\Gamma\) by \(g(x,h)=(gx,gh)\), and project to \(X\). Take the inverse images of the pieces of \(\Gamma\) under the second projection. This projection is equivariant, so the inverse images satisfy the two partitions in §8.1 with the same moves and output tags. The partitions are finitely many equations between subsets of \(\Omega\). Theorem 9.1 gives a clopen solution on \(X\). Empty pieces can be left out, and pieces with the same pair can be combined. So minimizing the length of the list gives the equality. \(\square\)

**Example.** If \(\Gamma\) contains a free group on \(a,b\), then \(t_m(\Gamma)=2m\) for every \(m\ge2\). To see why two pieces per copy can suffice, put \(s_j=a^jba^{-j}\) for \(1\le j\le m\). These freely generate a subgroup. Indeed, in a nonempty reduced word first combine consecutive powers with the same index. Substituting the expressions in \(a,b\) then leaves nonzero powers of \(b\) separated by powers \(a^{j'-j}\) with \(j'\ne j\). The word cannot reduce to the identity.

Identify each orbit of this subgroup on \(\Gamma\) with the reduced words in \(s_1,\ldots,s_m\). Let the identity move to copy \(j\) all words that begin with \(s_j^{-1}\), and to copy 1 also the words \(1,s_1,s_1^2,\ldots\). Let \(s_j^{-1}\) move to copy \(j\) all other words that begin with \(s_j\). Every word is sent exactly once.

For the arrivals, note that \(s_j^{-1}\) takes the words that begin with \(s_j\) bijectively to the words that do not begin with \(s_j^{-1}\). For \(j\ge2\) these and the words sent by the identity fill copy \(j\) without overlap. For \(j=1\) the words \(s_1^k\) with \(k\ge1\) are not sent by \(s_1^{-1}\). So of the words that do not begin with \(s_1^{-1}\) exactly \(1,s_1,s_1^2,\ldots\) are missing, and the identity supplies them.

Conversely, a piece that alone fills a copy is a translate of the whole space, so it is the whole space. This leaves no source for a second copy. So \(2m\) is also a lower bound.

### 9.4. Fixing the domains and ranges

There is a version in which the two sides and the sets where each label is available are fixed. Only the maps between these sets vary.

**Proposition 9.4.** On a Cantor space \(X\) fix two disjoint clopen sides and a finite list of pairs \(D_i,R_i\) of clopen subsets of opposite sides. Vary the homeomorphisms \(h_i:D_i\to R_i\) with uniform convergence of maps and inverses. Generically every clopen set of vertices covered by an ordinary matching is covered by a clopen matching. In particular the ordinary Hall inequalities on both sides suffice for a clopen perfect matching, and those on either side alone suffice for clopen coverage of that side. All this also holds relative to each of the following subspaces whenever nonempty.

1. Tuples giving a forest without parallel edges.
2. Such tuples with no invariant Borel probability.

Here a probability is invariant if each \(h_i\) preserves it on every Borel subset of \(D_i\).

**Proof.** Extend \(h_i\) to an involution \(T_i\) on \(X\) by using \(h_i^{-1}\) on \(R_i\) and fixing the remaining points. Invariance for the partial maps is equivalent to invariance for these involutions, by splitting a set among the three clopen regions.

Let \(\Gamma\) be the free product of one two-element group per index. The involutions \(T_i\) make \(\Gamma\) act on \(X\). In this way the tuples correspond to the actions of \(\Gamma\) in which the \(i\)-th generator exchanges \(D_i\) with \(R_i\) and fixes all other points. These are closed conditions. The topologies agree too. Indeed \(T_i\) is pasted from \(h_i\), \(h_i^{-1}\) and the identity on fixed clopen sets, and uniform convergence of the generators implies it for every group element. So the full parameter space is Polish by Section 9.1 when it is nonempty. To impose the first restriction, fix a nonempty word in the indices with consecutive indices distinct. Forbid any point from returning to itself along that word with the indicated edge present at each step. The forbidden condition on a tuple and starting point is closed. All intermediate points depend continuously on these data, presence is a clopen test and equality of the endpoints is closed. Projection along the compact space \(X\) preserves closedness. Thus avoidance is open for this word.

A pair of parallel edges would give a return of length two, and a simple cycle gives a return using successive distinct labels. Conversely, in a simple forest an actual closed walk of positive length reverses an edge immediately somewhere. Indeed at a vertex of greatest distance from the start both adjacent steps in the walk must use its unique edge towards the start. With no parallel edges those steps use the same label. Thus avoidance for all the words describes exactly the first restriction. It is a \(G_\delta\). The second restriction is relatively open by the weak compactness argument for invariant probabilities in §9.1. All three parameter spaces are therefore Baire spaces.

Fix a clopen set \(W\) of vertices to be covered. By §1.3 the pieces of a clopen matching covering \(W\) need only be clopen in the matched set. Keep just the pairs meeting \(W\). The new source piece for label \(i\) is
\[
             (P_i\cap W)\cup h_i^{-1}\bigl(h_i(P_i)\cap W\bigr).
\]
Both intersections with \(W\) are clopen in \(W\), hence in \(X\). Since \(h_i\) is a homeomorphism between clopen sets, the new piece and its image are clopen in \(X\). The retained pairs still cover \(W\).

Consequently the tuples with a clopen matching covering \(W\) form a relatively open set \(U\). The images of these finitely many clopen pieces persist in a neighborhood. Suppose now that an ordinary matching covers \(W\) for some tuple. We show that this tuple belongs to the relative closure of \(U\).

Encode the pieces for the action of \(\Gamma\) by the orbit coordinates in the proof of Theorem 9.1. This gives a compact zero-dimensional metrizable extension with clopen solution sets for the lifted equations. Over the complement of \(D_i\cup R_i\) the lifted involution fixes each point. It fixes the encoded points there by equivariance, and these are dense in that clopen region. Over \(D_i\) it maps onto the preimage of \(R_i\) by equivariance and the inverse rule. Thus we really have a tuple of partial homeomorphisms upstairs. Any forbidden return with present edges would project to one below. Any invariant probability would likewise project to one below.

Take the product with a trivial Cantor action and use the atom homeomorphisms of §9.1, including \(W\), all domains and all ranges in the partition together with the neighborhood tests. The conjugation keeps the domains and ranges exactly as prescribed. It approximates the original tuple arbitrarily closely because images and inverse images of small clopen cells determine a neighborhood. The resulting tuple stays in the chosen parameter space and has the required clopen solution.

There are only countably many clopen sets \(W\). Discard the relative boundaries of all the corresponding open sets \(U\). On the remaining dense \(G_\delta\) the closure implication gives the first assertion. For the others take \(W\) to be the union of the sides or one side, and use Section 1.4. \(\square\)

For instance, suppose the fixed domain and range data put at least two labels at every vertex. In a simple forest each nonempty finite one-sided \(F\) then has at least \(2|F|\) edges in the induced graph on \(F\cup N(F)\). A finite forest with \(b\) components has its number of vertices minus \(b\) edges. Therefore

\[
                  |N(F)|\ge |F|+b\ge |F|.
\]

Every tuple in either restricted subspace then satisfies ordinary Hall. The open set of clopen perfect matchability is dense there.

### 9.5. An extension leaving selected orbits unchanged

Return to a fixed action of a countable group \(\Gamma\) on a nonempty compact metrizable zero-dimensional space \(X\). Fix a countable dense invariant set \(D\subseteq X\). To include any prescribed countable family of orbits, add one point of each orbit to a countable dense set and take all its translates. Their union is still countable because the group is countable.

**Theorem 9.5 (prescribed singleton fibers).** There is a compact metrizable zero-dimensional extension \(\pi:Y\to X\) with the following properties.

1. Every fiber over \(D\) is a singleton. These lifts form a dense subspace of \(Y\) homeomorphic to \(D\) by projection.
2. For every finite system with clopen constants on \(Y\), a clopen solution on \(Y\) exists exactly when a relatively clopen solution exists on the lifted copy of \(D\).
3. For presentations as in §9.2 on finitely many copies of \(Y\), the strict Hall condition on both sides gives a clopen perfect matching, and on one clopen side it gives clopen coverage of that side. A positive Tutte margin gives a clopen perfect matching without sides. It suffices in each case to assume the indicated inequality on the restriction to the copies of \(D\).

If \(X\) is Cantor then \(Y\) is Cantor. Freeness and minimality each pass from \(X\) to \(Y\).

**Proof.** There may be uncountably many relatively clopen subsets of \(D\). For instance, let the free group \(\Gamma\) on two generators act by left shifts on the closure of the singleton indicators in \(\{0,1\}^\Gamma\). These indicators form a countably infinite dense orbit. Each is isolated in the orbit by its one nonzero coordinate, so every subset of the orbit is relatively clopen. We will use only countably many, keeping one solution for each solvable system. Adding those solutions creates new constants with which further systems can be written. This is why we repeat the construction.

**Choosing the coordinates.** Let \(\mathcal B_0\) consist of the traces on \(D\) of the clopens of \(X\). This family is countable. Suppose we have a countable family \(\mathcal B_n\) of relatively clopen sets. There are countably many systems on \(D\) with constants in \(\mathcal B_n\). For each that admits a relatively clopen solution choose one, and let \(\mathcal B_{n+1}\) consist of \(\mathcal B_n\) and the sets in the chosen solutions. This family is countable too. Put \(\mathcal B=\bigcup_{n\ge0}\mathcal B_n\).

The family \(\mathcal B\) is an invariant Boolean algebra. Indeed, for \(B,B'\in\mathcal B\) and \(g\in\Gamma\) consider the three systems \(P=D\setminus B\), \(P=B\cap B'\) and \(P=gB\) with one unknown \(P\). Their constants lie in some \(\mathcal B_n\), and each has just one solution. So this solution was chosen and belongs to \(\mathcal B_{n+1}\).

Now record the answers along orbits as in Section 9.1. For \(x\in D\) put

\[
 c_x(g)_B=\mathbf1_B(g^{-1}x)\quad(g\in\Gamma,\ B\in\mathcal B),\qquad
 \iota(x)=(x,c_x),
\]

\[
 Y=\overline{\iota(D)}\subseteq X\times\bigl(\{0,1\}^{\mathcal B}\bigr)^\Gamma .
\]

The second factor is a countable product of finite spaces. Thus \(Y\) is compact, metrizable and zero-dimensional. The group acts on \(X\) and by the left shift on the second factor. This gives \(g\iota(x)=\iota(gx)\), so \(Y\) is invariant by continuity. Write \(\pi:Y\to X\) for the first projection. Its image is closed and contains \(D\), so it is \(X\). For \(B\in\mathcal B\) let \(Y_B\) be the clopen set of all \((x,c)\in Y\) with \(c(1)_B=1\). Thus \(\iota(x)\in Y_B\) exactly when \(x\in B\).

**The fibers over \(D\).** The coordinate with index \((g,B)\) of \(\iota(x)\) tells whether \(x\) belongs to the relatively clopen set \(gB\). So \(\iota\) is continuous in the original topology of \(D\). Hence \(\pi\) restricts to its continuous inverse on \(\iota(D)\).

For \(x\in D\) and one of these coordinates, choose an open neighborhood \(U\) of \(x\) in \(X\) on whose trace on \(D\) the coordinate is constant. Every point of \(\pi^{-1}U\) has that coordinate value by density of \(\iota(D)\) and continuity of the coordinate. This holds for each coordinate, so \(\pi^{-1}\{x\}=\{\iota(x)\}\). The neighborhoods may depend on the coordinate.

In fact the base points with singleton fibers form a dense \(G_\delta\). For a compatible metric on \(Y\), the points whose fiber has diameter at least \(1/n\) are the image under \((y,z)\mapsto\pi(y)\) of the compact set of pairs with \(\pi(y)=\pi(z)\) and distance at least \(1/n\). Their complement is open. Intersecting these open sets over \(n\ge1\) gives precisely the singleton fibers, including all of \(D\).

**Why every system is covered.** Every clopen subset of \(Y\) is one of the sets \(Y_B\). To see this, write it as a finite union of basic cylinders relative to \(Y\), by compactness. Each cylinder prescribes a clopen subset of \(X\), whose trace on \(D\) belongs to \(\mathcal B_0\), and finitely many coordinates, which test membership in sets \(gB\). On \(\iota(D)\) membership in the clopen set is therefore given by a finite Boolean combination of members of \(\mathcal B\), hence by a single \(B\in\mathcal B\). The clopen set equals \(Y_B\), since the two clopens agree on a dense subset.

In any one system on \(Y\) its finitely many constants are thus represented by members of one \(\mathcal B_n\). If the restricted system on \(D\) is solvable by relatively clopen sets, we chose a solution when forming \(\mathcal B_{n+1}\). The corresponding sets \(Y_B\) solve the system. Indeed the equations hold on \(\iota(D)\) by equivariance, and disagreement would be open. Conversely, a clopen solution on \(Y\) restricts to a relatively clopen solution on \(D\). This proves 2. It requires extending one chosen solution for each system, without asserting that every individual solution extends.

**Applying the matching theorems.** Every allowed edge from the lifted copies of \(D\) ends in those copies, in either direction, because \(D\) is invariant. The restriction is consequently a union of components. In particular neighbors of its finite sets stay inside it and its finite odd components after a cut are still components after the same cut in the full graph. Thus the strict inequalities on the full graph imply those on the restriction. The restricted vertex space is countable, regular and Hausdorff, and the list of labels is finite with relatively clopen domains and ranges.

If the restriction is empty, the empty matching suffices there. Otherwise the strict Hall condition on both sides gives a positive Tutte margin by Lemma 3.1, and Theorem O applies. Without sides apply Theorem O directly. For one clopen side use Corollary 2.1. Part 2 applied to the matching equations in §9.2 gives the clopen matching on \(Y\).

**Properties of the action.** A fixed point of a nonidentity element upstairs would project to one downstairs. Under minimality of \(X\), any nonempty closed invariant subset of \(Y\) projects onto \(X\). It must then contain every unique lift of \(D\), hence their closure \(Y\). Finally, if \(X\) has no isolated points neither does \(D\). Every neighborhood in \(X\) of a point in \(D\) contains a nonempty open set missing the point, and that open set meets \(D\). An isolated point in \(Y\) would lie in \(\iota(D)\) by density and be isolated there. This proves the Cantor assertion. \(\square\)

**Paradoxical extensions.** Suppose \(\Gamma\) is nonamenable and acts freely on \(D\). By Corollary 8.2 the space \(D\) has a relatively clopen decomposition into \(m\) copies for every \(m\ge2\). By part 2 the single extension \(Y\) has clopen decompositions into \(m\) copies for all these \(m\).

### 9.6. What descends to the original action?

Suppose a system on \(X\) has a clopen solution on *some* compact Hausdorff extension with singleton fibers over \(D\). The inverse section on \(D\) is continuous. Indeed the complement of an open neighborhood of the unique lift is compact. Its projection is closed and misses the base point, giving a neighborhood on which the section takes values in the original open set. The section is equivariant by uniqueness, so it pulls the given solution back to a relatively clopen one on \(D\). Theorem 9.5 gives a converse for all such systems with one and the same extension.

Now lift a presentation to a compact extension, and write \(p\) for the projection in each copy. Take a clopen matching on a set \(U\) of vertices upstairs, with pieces \(P_i\) and \(h_i(P_i)\). This very matching, including its signed labels, is the inverse image of a clopen matching on the base exactly when each \(P_i\) is a union of fibers of \(p\). Inverse images are unions of fibers, so the condition is necessary. Suppose that it holds. The labels carry fibers to fibers. So each \(h_i(P_i)\) is a union of fibers too, and so is \(U\).

The map \(p\) is continuous from a compact space to a Hausdorff space, so it takes closed sets to closed sets. For closed \(C\) we have \(p(U\cap C)=p(U)\cap p(C)\), since \(U\) is a union of fibers. Thus \(p\) takes relatively closed subsets of \(U\) to relatively closed subsets of \(p(U)\). Apply this to a piece and to its complement in \(U\). Both are unions of fibers, so their images are disjoint. Hence the image of each piece is relatively clopen in \(p(U)\), and these images form a partition of \(p(U)\). Finally \(p(h_i(P_i))\) is the image of \(p(P_i)\) under the corresponding label on the base. This is the required matching. Theorem C(a) tests for a clopen perfect matching on the whole base.

**Why ordinary Tutte is insufficient with prescribed singleton fibers.** Consider the compact space of \(3\)-adic integers, in which the residue classes modulo powers of 3 form a clopen base. Addition by one, \(T(x)=x+1\), has the ordinary integers \(D=\mathbb Z\) as a countable dense orbit. The graph of \(T\) is a disjoint union of doubly infinite paths. Choosing alternate edges separately on each path gives an ordinary perfect matching.

Suppose a compact extension keeping singleton fibers over \(D\) had a clopen perfect matching along the lifted \(T\)-edges. Pulling back its set of starting points to \(D\) gives a relatively clopen \(P\) with \(D=P\sqcup TP\). So \(n+1\) belongs to \(P\) exactly when \(n\) does not. It follows by induction that \(2m+1\in P\) exactly when \(0\notin P\), for every integer \(m\ge0\). The odd integers \(3^k\) tend to 0, contradicting relative clopenness at 0. Ordinary Tutte therefore cannot replace the positive margin in this extension result.

## References

**[BZ12]** Silvia Barbina and Domenico Zambella, [*Generic expansions of countable models*](https://doi.org/10.1215/00294527-1722728), Notre Dame Journal of Formal Logic **53** (2012), no. 4, 511-523. Cited by the numbering of arXiv:1011.0120.

**[CGH99]** Tullio Ceccherini-Silberstein, Rostislav I. Grigorchuk and Pierre de la Harpe, [*Amenability and paradoxical decompositions for pseudogroups and for discrete metric spaces*](https://archive-ouverte.unige.ch/unige:12574), Proceedings of the Steklov Institute of Mathematics **224** (1999), 57-97. Russian edition: Trudy Matematicheskogo Instituta imeni V. A. Steklova **224** (1999), 68-111.

**[CM17]** Clinton T. Conley and Benjamin D. Miller, [*Measurable perfect matchings for acyclic locally countable Borel graphs*](https://doi.org/10.1017/jsl.2016.44), Journal of Symbolic Logic **82** (2017), no. 1, 258-271.

**[DF94]** Randall Dougherty and Matthew Foreman, [*Banach-Tarski decompositions using sets with the property of Baire*](https://doi.org/10.1090/S0894-0347-1994-1227475-8), Journal of the American Mathematical Society **7** (1994), no. 1, 75-124.

**[DI22]** Karol Duda and Aleksander Ivanov, [*Computable paradoxical decompositions*](https://doi.org/10.1142/S0218196722500400), International Journal of Algebra and Computation **32** (2022), no. 5, 953-967. Cited by the numbering of arXiv:2203.07730v1.

**[DMT25]** Michal Doucha, Julien Melleray and Todor Tsankov, [*Dense and comeager conjugacy classes in zero-dimensional dynamics*](https://arxiv.org/abs/2507.05474), arXiv:2507.05474 (2025).

**[GH17]** Rostislav Grigorchuk and Pierre de la Harpe, [*Amenability and ergodic properties of topological groups: from Bogolyubov onwards*](https://doi.org/10.1017/9781316576571.011), in: Groups, Graphs and Random Walks, Cambridge University Press, 2017, 215-249. Cited by the numbering of arXiv:1404.7030v2.

**[Hall35]** P. Hall, [*On Representatives of Subsets*](https://doi.org/10.1112/jlms/s1-10.37.26), Journal of the London Mathematical Society, first series **10** (1935), no. 1, 26-30.

**[Kie83]** Henry A. Kierstead, [*An effective version of Hall's theorem*](https://doi.org/10.1090/S0002-9939-1983-0691291-0), Proceedings of the American Mathematical Society **88** (1983), no. 1, 124-128.

**[KL23]** Alexander Kastner and Clark Lyons, [*Baire measurable matchings in non-amenable graphs*](https://arxiv.org/abs/2310.20047), arXiv:2310.20047v3 (2023, revised 2026).

**[KST99]** A. S. Kechris, S. Solecki and S. Todorcevic, [*Borel chromatic numbers*](https://doi.org/10.1006/aima.1998.1771), Advances in Mathematics **141** (1999), no. 1, 1-44.

**[LMW26]** Chunlin Liu, Xin Ma and Jianchao Wu, [*Groupoid strict comparison for ample groupoids: fiberwise supramenability and topological amenability*](https://arxiv.org/abs/2610.08511), arXiv:2610.08511v1 (2026).

**[Mar16]** Andrew S. Marks, [*A determinacy approach to Borel combinatorics*](https://doi.org/10.1090/jams/836), Journal of the American Mathematical Society **29** (2016), no. 2, 579-600.

**[Mel25]** Julien Melleray, [*Clopen type semigroups of actions on 0-dimensional compact spaces*](https://doi.org/10.4171/GGD/844), Groups, Geometry, and Dynamics **19** (2025), no. 3, 957-987.

**[MU16]** Andrew Marks and Spencer Unger, [*Baire measurable paradoxical decompositions via matchings*](https://doi.org/10.1016/j.aim.2015.11.034), Advances in Mathematics **289** (2016), 397-410.

**[QW22]** Long Qian and Felix Weilacher, [*Descriptive combinatorics, computable combinatorics, and ASI algorithms*](https://arxiv.org/abs/2206.08426), arXiv:2206.08426 (2022).

**[Tho25]** Riley Thornton, [*Topological weak containment*](https://arxiv.org/abs/2510.10882), arXiv:2510.10882 (2025).

**[Tut50]** W. T. Tutte, [*The factorization of locally finite graphs*](https://doi.org/10.4153/CJM-1950-005-2), Canadian Journal of Mathematics **2** (1950), 44-49.

**[TW16]** Grzegorz Tomkowicz and Stan Wagon, [*The Banach-Tarski Paradox*](https://doi.org/10.1017/CBO9781107337145), second edition, Encyclopedia of Mathematics and its Applications **163**, Cambridge University Press, 2016.
