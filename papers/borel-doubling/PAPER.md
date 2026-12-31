The goal is truth, not credit.

# Finite Borel Doubling, Pairing and Compression

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

Three copies of a Cantor space can be rearranged into two by finitely many clopen pieces even though two copies cannot be packed into one by finitely many Borel pieces. More generally the least number of copies admitting Borel doubling can be any prescribed positive integer. For each threshold greater than one we obtain a free minimal action of the free group of countably infinite rank. This gives negative answers to the plain paradoxes question of Bernshteyn, Bowen and Weilacher and to the finite paradoxicality part of a problem of Frisch, Kechris, Shinko and Vidnyánszky.

For a compact metrizable action of a finitely generated group without invariant probability, the square of every orbit graph coming from a finite symmetric generating set has a Borel perfect matching. Two steps are sometimes necessary. We characterize finite Borel compression by bounded-step partitions into rays and give quantitative restrictions on such partitions on the test spaces. Whether a compression always exists remains unresolved here.

## 1. Can we cancel a copy?

A rearrangement turns three copies of a space into two. Set the third source copy aside. The first two now fit into two, leaving room for the third. Can we instead fit two into one?

A piece of the third copy may have gone to either target. Following it through another use of the rearrangement can take arbitrarily many steps. We require one finite list of moves, chosen before we look at the point. Even if we let the pieces be arbitrary Borel sets, the answer can be no.

### 1.1. The threshold

Let a countable group \(\Gamma\) act by Borel automorphisms on a standard Borel space. For a nonempty Borel subset \(X\) write \(iX=X\times\{1,\ldots,i\}\). A **finite Borel packing** of \(iX\) into \(jX\) is an injection given on each of finitely many Borel pieces by
\[
               (x,a)\longmapsto(gx,b)
\]
with \(g\in\Gamma\) and fixed input and output labels \(a,b\) on that piece. We write \(iX\preceq_B jX\) for such a packing and \(iX\sim_B jX\) when there is such a bijection. For an action by homeomorphisms the subscript \(c\) requires clopen pieces, meaning both closed and open. All group actions are on the left. A word acts from right to left.

The action is **finitely paradoxical** on \(X\) if \(2X\preceq_B X\). More generally \(k\) copies admit **doubling** if \(2kX\preceq_B kX\). The threshold is the least positive such \(k\), or infinity if there is none.

**Theorem A (exact Borel thresholds).** For each \(n\geq2\) there is a free minimal action by homeomorphisms of \(F_\infty\), the free group on countably infinitely many generators, on a Cantor space \(K_n\) such that
\[
 (n+1)K_n\sim_c nK_n,\qquad
 (k+1)K_n\npreceq_B kK_n\quad(1\leq k<n).
\tag{1}
\]
The same conclusions about packings hold on two explicit compact metrizable zero-dimensional spaces \(X_n,\mathcal T_n\) for the free product \(\mathcal I_n\) of \(4n+1\) groups of order two. These are the tree and array spaces of Sections 3 and 4.

Here *free* means that no nonidentity group element fixes any point, and *minimal* means that every orbit is dense. A Cantor space is nonempty, compact, metrizable, zero-dimensional and has no isolated points.

The first relation in (1) gives \(rK_n\sim_c sK_n\) whenever \(r,s\geq n\). Indeed add unchanged copies and compose the resulting adjacent bijections. If \(r>s\) and \(s<n\), a packing would restrict to one of \((s+1)K_n\) into \(sK_n\). Thus one gets the entire packing relation for positive counts. At \(n=2\), \(3X\sim_c2X\) implies \(4X\sim_c2X\), but \(2X\npreceq_B X\) in our examples. No invariant Borel probability exists, since adding masses in the clopen bijection would give \(n+1=n\). For threshold one the tree construction itself works with one incoming and two outgoing arrows.

In the Borel type semigroup an element records a Borel set of labeled points up to such finite rearrangements. Addition puts sets on separate labels and the order allows an unused remainder. Thus \(\alpha=[X_2]\) satisfies \(3\alpha=2\alpha\) but \(2\alpha\nleq\alpha\). This answers [BBW26, Question 7.7] negatively. The tree space \(X_2\) alone suffices. Sections 3.1–3.5 prove the two relations using Borel determinacy, without the free minimal construction. The example also shows that in [FKSV26, Theorem 4.32 and Problem 4.36] one cannot remove the amplification in clause (iv). An amplification on \(k\) copies uses the product with the permutation group on the \(k\) labels. A change of one label on a piece always extends to such a permutation.

In Euclidean space a positive result holds. Li [Li26, Theorem 1.1] proves that for \(d\ge3\) any two bounded Borel subsets of \(\mathbb R^d\) with nonempty interior and equal Lebesgue measure are equidecomposable with finitely many Borel pieces and orientation-preserving isometries. Indeed, if \(2A\sim_B2B\), add the volumes of the disjoint pieces separately on each tag. Every isometry preserves volume, so the source and target sums give \(2|A|=2|B|\). Cancel the factor two and apply Li’s theorem to obtain \(A\sim_BB\). Theorem A shows that this step fails for general Borel actions. The sets \(A=2X_2\) and \(B=X_2\) satisfy \(2A\sim_B2B\), but \(A\not\sim_BB\). Li refers to [BBW26, Question 7.7] for the general case.

### 1.2. Pairing and compression

For an action by homeomorphisms and a finite symmetric generating set \(S\), join \(x\) to each distinct \(sx\), ignoring loops and repetitions. This is the **orbit graph**. Its square joins distinct points of distance at most two. A Borel perfect matching is a Borel partition into adjacent pairs. A map has radius at most \(R\) if it moves each point at most \(R\) graph steps. For Borel maps this is equivalent to using words of length at most \(R\) on a finite Borel partition. Take the first word giving the required image.

**Theorem B (pairing every point).** Let a finitely generated group act by homeomorphisms on a nonempty compact metrizable space \(K\) without an invariant Borel probability. Fix any finite symmetric generating set.

(a) The square of the orbit graph has a Borel perfect matching on the whole space. If \(K\) is zero-dimensional the word carrying each point to its partner can be chosen of Baire class one, that is, a pointwise limit of continuous choices of words.

(b) On \(X_n\) of Theorem A, with its indicated generators and \(n\ge2\), radius two is best possible for the matching. No finite clopen choice of words gives a perfect matching at any radius.

(c) On \(K\) there is a Borel automorphism moving points at most four steps with all its orbits infinite. For each \(k\ge2\) there is a Borel partition into ordered lists of \(k\) points with consecutive distances at most six. There is also a Borel permutation with cycles of length \(k\) moving points at most ten steps.

The conclusions of (a) and (c) hold for a countable group with a suitable finite symmetric set of moves. In this case we measure distances inside components of the graph of those moves.

A **finite Borel compression** is a Borel injection of the space into itself given by finitely many group moves whose omitted set meets every orbit. A set meeting every orbit is a **complete section**. A packing of two copies into one gives a compression on restricting to the first copy. The image of the second contains a point from every orbit. A matching leaves no point unused.

**Theorem C (the compression tests).** For Borel actions with a finite symmetric generating set, finite Borel compression is equivalent to a Borel partition into one-sided infinite simple rays with a uniform bound on successive distances. For the two test actions of Theorem A let \(r_X,r_{\mathcal T}\) be their least compression radii, allowing infinity. Then
\[
 3\le r_X\le r_{\mathcal T}\le2r_X,\qquad r_X\ge4\quad(n\ge3).
\]
On either test space the image of every finite-move Borel self-injection is dense. For a compression on \(X_n\), whatever the bounded Borel choice of words, some edge in an actual tree is crossed in both directions even after shortening every path to its geodesic.

Every nonempty compact metrizable action by homeomorphisms of a countable group without invariant probability admits a finite Borel compression if and only if all the \(X_n\), \(n\ge2\), do. This is the question in clause (iii) of [FKSV26, Problem 4.36]. Our radius bounds do not decide it.

What if three steps suffice on \(X_2\)? After exchanging destinations as in Section 15.3, a particular meeting of two paths must occur frequently. Proposition 6 gives one tree in which, at any prescribed depth, at least two fifths of the predecessors of a suitable vertex have this meeting.

### 1.3. How the arguments fit together

For the short counterexample read Sections 2 and 3. A finite partition gives paths of bounded length in a tree. Counting all paths at once loses the crucial integer obstruction. We introduce the paths in order of the height of the destination. Games on the branches force a sequence of integers that cannot get from zero to one. Sections 5–7 preserve this calculation while making the action free and minimal.

For the positive result go directly to Section 8. A surplus of outgoing arrows gives a forest in which every vertex has a finite past. Pairing uses only the parity of these pasts. In Sections 9 and 10 we obtain uniformly short steps on long lists and identify the extra condition needed in the limit.

Sections 11–15 treat the possible omissions of a compression. In particular, on both test spaces one step suffices after deleting an invariant meager set. The last two sections explain why a bound of two cannot work everywhere.

**Formal proofs.** The [proof index](lean/README.md) gives the Lean statements for Theorems A–C and the six numbered results, their dependencies and the scope of the checks. All nine have proofs with no extra mathematical premises. For the comparisons in Sections 1.1, 2.2 and 7.6 the index identifies the results used as hypotheses.

## 2. What the absence of a probability buys

### 2.1. Two ways of using the spare places

If \(u:A\to B\) and \(v:B\to A\) are finite Borel packings of sets with labels, put \(A_0=A\setminus v(B)\), \(A_{i+1}=v(u(A_i))\) and \(A_*=\bigcup_{i\ge0}A_i\). Images are Borel by taking images piece by piece. Since \(A_*=A_0\sqcup v(u(A_*))\), we have \(A\setminus A_*=v(B\setminus u(A_*))\). Use \(u\) on \(A_*\) and \(v^{-1}\) on its complement. This is a Borel bijection using only the original finite lists and their inverses. In particular
\[
  jX\preceq_B nX,\quad j>n
     \quad\Longrightarrow\quad nX\sim_B(n+1)X .
\]
Restrict to \(n+1\) source copies and use inclusion for the reverse packing. The countable union in this argument need not be clopen.

When does a finite-move Borel self-injection \(F\) suffice? Write \(D=X\setminus F(X)\). If \(X\) is covered by \(s\) translates of \(D\), send each point into \(D\) by the first available inverse move, using the index of that move as its label. Thus \(X\preceq_B sD\). The sets \(D,F(D),\ldots,F^{2s-1}(D)\) are disjoint by injectivity, so \(2sD\preceq_B X\). This proves doubling. Conversely, the unused second image of a doubling has finitely many translates covering \(X\). This is [FKSV26, Remark 4.31].

Consequently on the free minimal example in Theorem A every finite Borel self-injection of \(mK_n\), \(1\le m<n\), has dense image. Otherwise the omitted set contains a nonempty open set. Each orbit is dense in every copy because the group moves the underlying point along a dense orbit and the permutations in Section 1.1 can send its label to any label. Thus translates of the open set cover the amplified space, and finitely many suffice by compactness. The resulting doubling contradicts (1). For the two nonminimal test spaces a different argument will be needed.

### 2.2. More departures than arrivals

Suppose \(\Gamma\) acts by homeomorphisms on a nonempty compact metrizable space \(K\) without invariant Borel probability. We first allow moves from all of \(\Gamma\). Only finitely many will occur. Section 8.1 explains how to work in a prescribed symmetric generating set.

Let \(V\) be the real span in \(C(K,\mathbb R)\) of the differences \(h-h\circ s^{-1}\), \(s\in\Gamma\). If \(V\) contains no strictly positive function, it also misses the cone of strictly negative functions. That cone is open in the uniform norm by compactness.

Hahn–Banach separation gives a continuous linear functional \(L\) and a real number \(t\) with \(L(f)<t\le L(v)\) for strictly negative \(f\) and \(v\in V\). Scaling \(v\) gives \(L(v)=0\) and \(t\le0\). In particular \(L(-1)<0\). For \(h\ge0\), use \(f=-h-\delta\) and let \(\delta\) decrease to zero to obtain \(L(h)\ge0\). The Riesz representation theorem applied to \(L/L(1)\) now gives an invariant probability, a contradiction.

Take a strictly positive sum of differences in \(V\). Absorb the coefficients into the functions and add constants to make them nonnegative. Their differences are unchanged. By compactness there is a \(\delta>0\) with
\[
                 \sum_{i=1}^m (h_i-h_i\circ s_i^{-1})\ge\delta>0.
\]
Retain the finite symmetric set of the \(s_i\) and their inverses.

Choose an integer \(N\) with \(N\delta>2m\). Set \(a_i=\lfloor Nh_i\rfloor\). If \(K\) is zero-dimensional, we can instead take nonnegative locally constant integers \(a_i\) with \(|a_i-Nh_i|<1\), as follows. For each \(i\), the open sets \(\{|k-Nh_i|<1\}\) for nonnegative integers \(k\) cover \(K\), since the floor works at each point. Take a finite clopen partition refining this cover and use a permissible \(k\) on each cell. Draw \(a_i(x)\) arrows of label \(i\) from \(x\) to \(s_i x\). Number the copies at both ends alike. There are \(a_i(s_i^{-1}x)\) arrivals of this label at \(x\). Thus strictly more arrows start than end at every point. Loops and parallel arrows count with their multiplicities.

Write \(A(x)\) and \(B(x)\) for the departure and arrival counts. They are bounded and \(A(x)\ge B(x)+1\). Choose \(n\) at least the largest \(A(x)\). At \(x\) send the first \(A(x)\) of the \(n+1\) slots along the departures, using their arrival positions as output labels. Leave the other \(n+1-A(x)\) at \(x\), in order after the arrivals. This uses at most \(B(x)+n+1-A(x)\le n\) target slots. Every arrow has a unique arrival position, with ties resolved by its label and number. We have \((n+1)K\preceq_B nK\). By Section 2.1 this gives \(nK\sim_B(n+1)K\). Integration proves the converse obstruction to an invariant probability.

K. Slutsky uses the same separation of convex sets in his solution of the Borel Ruziewicz problem [Slu26, Lemma 3.2]. Let \(S\) be a nonempty finite symmetric set of homeomorphisms of a \(\sigma\)-compact metrizable space and \(m\) a Borel measure finite on compact sets. Suppose that for some \(\delta>0\) every Borel probability \(\nu\) carried by an \(m\)-null Borel set satisfies \(\max_{s\in S}\|s_*\nu-\nu\|_{\rm TV}\ge\delta\), where mutually singular probabilities have distance two. For each compact null set Slutsky obtains a nonnegative continuous flow \(c\) with \(\sum_{s\in S}\|c_s\|_\infty<4/\delta\) and divergence greater than one there. If \(m\) is also quasi-invariant, [Slu26, Theorem 4.1] combines such flows into one nonnegative Borel flow for any invariant null Borel set \(Y\). Its components vanish off \(Y\), are bounded by \(8/\delta\), and give divergence at least one throughout \(Y\).

### 2.3. A case in which one copy suffices

An action on \(K\) is topologically amenable if for each finite \(E\subseteq\Gamma\) and each \(\delta>0\) there is a continuous choice of probabilities \(p_x\in\ell^1(\Gamma)\) with \(\|p_{gx}-g p_x\|_1<\delta\) for all \(g\in E,x\in K\). Here the group translates the probabilities on the left.

**Proposition 1.** Suppose the compact action of Section 2.2 is topologically amenable. Then \(K\sim_B mK\) for every \(m\ge2\), with one piece of \(K\) an \(F_\sigma\) and the others \(G_\delta\). Keep topological amenability but allow an invariant probability. If \(B\subseteq K\) is Borel and \(nB\sim_B(n+1)B\) for some \(n\), then \(B\sim_B mB\) for every \(m\ge2\).

**Proof.** Let \(\mathcal A\) be a countable family of Borel subsets of \(K\) containing a base of open sets. Include all translates. Map each point \(p\) to the pair \(e(p)\) consisting of \(p\) and its membership bits for these sets. In \(K\times\{0,1\}^{\mathcal A}\) take \(X\) to be the closure of this graph. It is nonempty, compact and metrizable. The diagonal action on the first coordinate and on the indices of the bits leaves \(X\) invariant. The maps \(e\) and the first projection \(\pi\) commute with the actions.

The bits alone separate points of \(X\). Indeed, suppose two first coordinates \(p,p'\) differ. Take a basic open set \(U\) containing \(p\) with \(p'\notin\overline U\). On the graph, points above \(U\) have bit one at \(U\), while points above \(K\setminus\overline U\) have bit zero. Both implications persist in the closure. Thus the map to the bit coordinates is a continuous injection from a compact space into a Hausdorff space, hence an embedding. In particular \(X\) is zero-dimensional. The continuous probabilities at \(\pi(x)\) witness topological amenability at \(x\).

Write \(\widehat A\) for the clopen set where the bit at \(A\) is one. The map \(e\) is Borel because \(e^{-1}(\widehat A)=A\) and the bits generate the topology. Every finite Boolean identity between the named sets persists on their clopen copies, since it holds on the dense graph.

For the first assertion use the translates of a countable open base. An invariant probability on \(X\) would push forward under \(\pi\) to one on \(K\). Thus Section 2.2 gives a clopen packing of \((n+1)X\) into \(nX\) for some \(n\). For the second assertion add \(B\), all the prescribed pieces and their translates to the family. Finite Boolean operations and translations commute with hats, so the same labeled pieces now rearrange \(n\widehat B\) onto \((n+1)\widehat B\).

Write \(b\) for the clopen type of \(X\) or \(\widehat B\), respectively. In both cases \((n+1)b\le nb\), so \(rb\le nb\) for every \(r\ge n\) by addition and iteration. We use \(3a\le2c\Rightarrow a\le c\) for finite multiples of \(b\). This is the comparison implication of [LMW26, Theorem B]. We give its proof for these actions below.

Choose \(\ell\ge1\) with \(2^\ell\ge n\). Then \(3^\ell(2b)\le nb\le2^\ell b\). Apply the implication to \(a=3^{\ell-1}(2b)\) and \(c=2^{\ell-1}b\), then repeat until \(2b\le b\). This gives \(mb\le b\) by iteration.

Use Section 2.1 on the clopen set in question, taking \(u\) to be inclusion in the first of \(m\) copies and \(v\) the clopen packing just obtained. All the \(A_i\) are clopen. Thus the single inclusion piece is open and the restrictions of the inverse pieces to the remainder are closed. Pull them back by \(e\). Its image is invariant, so a piecewise translation and its inverse restrict to inverse bijections there. In the first case finite Boolean combinations of opens in a metric space are \(F_\sigma\). Thus the preimage of an open set is \(F_\sigma\) and that of a closed set is \(G_\delta\). In the second case the pieces are Borel. \(\square\)

**Clopen comparison for the action.** Let \(V\) and \(W\) be \(i\) and \(j\) tagged copies of the same clopen set, respectively, with \(j\ge1\). Suppose three copies of \(V\) pack into two copies of \(W\). At \(v\in V\) we have three choices. Each specifies a target in \(W\), a bit distinguishing the two copies and a group move. Two choices conflict if they have the same target and opposite bits. A choice has at most one partner, by injectivity. Choosing locally constantly at every vertex without a conflict proves the implication.

The presence of a partner is clopen, and where it exists the partner varies continuously. Indeed, each of the finitely many clopen pieces of the packing maps homeomorphically to a clopen piece by a group element and a change of tag. Invert these pieces at the other bit. If a choice at \(v\) has a partner at \(w\), write \(a\) for the move from the underlying point \(x_v\) to \(x_w\) obtained this way. The partner uses \(a^{-1}\) to return. The list \(E\) of these moves is finite.

Choose continuous probabilities \(p_x\) in the amenability condition with error less than \(1/10\) on \(E\). A finite set \(F\subseteq\Gamma\) has mass greater than \(9/10\) for every \(p_{x_v}\). Indeed, for each finite set the strict inequality defines an open set of vertices, and finitely many of these open sets cover \(V\). Take the union of their finite sets. Put \(D=F\cup EF\).

Consider pairs \((v,g)\) with \(g\in D\). Link each choice at such a pair to its partner at \((w,ag)\) if \(ag\in D\). The value \(g^{-1}x_v\) is constant along links. At any fixed value there are at most \(|D|\) pairs per input tag. Repeatedly delete all pairs with at most one choice linked to a surviving pair, recording this choice as forbidden if it exists. The size bound gives a common finite number of rounds after which no more pairs disappear. All these tests are clopen. Set aside the vertices \(v\) having some surviving \((v,g)\). Each such \(v\) belongs to a finite set \(S\) in which every vertex has at least two choices with partners inside \(S\). Take the projection of the survivors at that fixed value of \(g^{-1}x_v\).

Charge a choice at \(v\) the sum of \(p_{x_v}(g)\) over the \(g\) at which it was forbidden. The three continuous costs sum to at most one. Choose a cost below \(2/5\) locally constantly, by refining a finite clopen cover, and leave the vertices set aside unassigned. For conflicting choices at two assigned vertices and any \(g\in F\), at least one of the two choices was forbidden at \(g\) or \(ag\), since the first pair deleted still saw the other. The sum of the costs is at least
\[
 \sum_{g\in F} p_{x_v}(g) -
 \sum_{g\in F}|p_{x_w}(ag)-p_{x_v}(g)| > 4/5 .
\]
Thus no two assigned choices conflict.

We finish by the finite matching argument of [GL26, Lemma 3.2 and Proposition 3.3]. Start at an unassigned vertex. Propose a choice different from the current one. If its target is free, stop. Otherwise continue at the vertex using the partner. A walk with \(d\) continuations and a final free choice has depth \(d\). Reversing a continuation is unique, since the arrival vertex points back by its current choice. Thus a walk cannot repeat a vertex, and walks from different unassigned starts cannot meet at a vertex.

At depth \(d=0,1,\ldots\) make two passes, first for final bit zero, then for final bit one. In each pass take one such walk from every possible unassigned start, choosing by a fixed order of the finite lists of choices. Install all its proposals simultaneously. Within the pass the final free targets are distinct by the fixed bit and injectivity. Every earlier target is released by the next vertex on that walk. The new assignment is again locally constant, since both tracing a walk and checking in reverse whether a vertex lies on a selected walk require only finitely many clopen tests.

Suppose there was no walk of smaller depth before a pass. A walk of depth at most \(d\) from a still unassigned vertex either was already available or enters a changed vertex for the first time. Indeed a target released by a changed vertex is immediately reassigned. On first entry the walk uses the partner of a new choice. Unless the new choice was final, its partner was at the next changed vertex of the installed walk, contrary to first entry. If it was final, its target was free before the pass, giving a shorter old walk. This is impossible. The two passes therefore remove every walk of depth \(d\) without creating any shorter one.

If a vertex in a finite set \(S\) as above is still unassigned, start there and always propose an internal choice different from the current one. The walk stays in \(S\) and must end at a free target since it cannot repeat. Its depth is at most \(|S|\). Thus every vertex is eventually assigned. The decreasing clopen sets of unassigned vertices have empty intersection, so compactness gives a finite stage covering all of \(V\). This proves clopen comparison. \(\square\)

## 3. Why three copies can fit into two

We construct \(X_n\) for \(n\geq2\) and then transfer the obstruction to \(\mathcal T_n\). Each piece has one input tag and one output tag. The points of \(X_n\) are rooted trees. Moving a piece moves the root a bounded distance. On a single tree, draw the paths of all these moves. We count only paths whose destinations lie at or below a chosen height. Increasing the height one step at a time gives integer inequalities for a common sequence of bounds, although the trees realizing them may differ.

### 3.1. Matching the ranks at the two ends

Fix \(n\ge2\), put \(d=2n+1\), and use \(2d-1=4n+1\) colors. Consider all rooted trees with the following rules.

- At each vertex exactly \(n\) edges point in and \(n+1\) point out.
- Each edge has a single color in \(\{1,\ldots,2d-1\}\). Edges at the same vertex have distinct colors.

Two trees represent the same point of \(X_n\) if there is an isomorphism preserving the root, the colors and the directions. The topology is agreement on finite rooted balls. There are finitely many types of balls at each radius. A compatible sequence of balls determines a tree by taking their union, since an edge color specifies at most one next vertex. The space is therefore an inverse limit of finite discrete spaces. Equivalently, record the star seen after each finite word of colors, staying put when a color is missing. The entries on walks without stationary steps or immediate reversals recover the tree. All other entries are forced, since dropping a stationary step or an immediate reversal leaves the same vertex. Thus these coordinates give the same finite-ball topology. The space is nonempty, since any legal star can be extended recursively at each new vertex, respecting the one edge already present. In particular \(X_n\) is compact, metrizable and zero-dimensional.

The generator \(\sigma_c\) moves the root across the edge of color \(c\) if present, and fixes the point otherwise. Each generator is an involution. A ball of radius \(r+1\) determines the resulting ball of radius \(r\), so these are homeomorphisms and define an action of \(\mathcal I_n\).

At each vertex order the outgoing edges by color, and separately order the incoming edges by color. Send a point with tag \(i\) across its \(i\)-th outgoing edge, giving it the rank of that edge among the incoming edges at the other end. The inverse follows the indicated incoming edge back and reads its outgoing rank. Both rules are determined by balls of radius two. This proves the first assertion of (1) for \(X_n\).

![The second departure at the left vertex becomes the first arrival at the right.](figures/ranks.png)
*Figure 1. For \(n=2\) the edge of color 6 carries \((x,2)\) to \((y,1)\). The two labels record ranks in different lists.*

### 3.2. Counting moves on an actual tree

Conley, Jackson, Marks, Seward and Tucker-Drob [CJMST20, Section 3.3] count traversals in the two directions to exclude all finite amplifications on a Polish space. Here an amplification does work. To distinguish the smaller copy numbers we shall count only paths whose destinations lie below a moving cutoff.

Suppose \(1\le k<n\) and \(F:(k+1)X_n\to kX_n\) is an injection given by finitely many Borel pieces. Fix a word for each piece, with lengths bounded by \(R\). We apply words from right to left. In an actual colored directed tree \(T\) write \(x_v\) for its type rooted at \(v\). For each vertex \(v\) and each input tag \(i\), follow the word specified for \((x_v,i)\) starting at \(v\). A missing color is a stationary step. Keep the output tag and replace the walk by the unique simple path with the same endpoints, allowing length zero. Every path has length at most \(R\).

There are exactly \(k+1\) starts and at most \(k\) ends at each vertex, counting paths with their tags. To check the second assertion, suppose two paths end at the same actual vertex \(w\) with the same output tag. Their outputs under \(F\) coincide. By injectivity their input tags and rooted types agree. Thus the prescribed words are identical. Every color acts as an involutive permutation of the actual vertices of \(T\), including the stationary steps. Reversing the common word at \(w\) recovers a unique starting vertex. This proves the assertion even when several vertices of \(T\) have the same rooted type.

Give \(T\) an integer height \(h\) increasing by one along every arrow. It exists because \(T\) is a tree and is unique up to an additive constant. All comparisons below are independent of this constant.

For an edge \(e=u\to v\) and \(t\in\mathbb Z\), retain just those paths with destination \(w\) satisfying
\[
                         h(w)\le h(v)+t.
\]
Let \(p_t(e)\) be the number of retained paths crossing \(e\) forward minus the number crossing it backward. This is a bounded integer for fixed \(n,k,R\), uniformly in the tree, the edge and \(t\). Every crossing path starts and ends within distance \(R\) of \(v\). Index possible starts by the simple color paths of length at most \(R\) from \(v\). Each such path exists on a clopen set, and rerooting there is continuous. The word and tag assigned at the start are Borel functions of its rooted type. Once the word is known, the ball of radius \(2R\) about \(v\) suffices to evaluate the contribution. Equivalently, sum over pieces and step positions of their words. From the crossing edge and step position, reverse the preceding steps to find the unique possible start and test membership in the piece. Test the height cutoff on the remaining steps. A stationary step contributes nothing. Deleting an immediate reversal cancels two opposite contributions with the same destination, so this sum gives exactly \(p_t\) on the shortened paths. Either description shows that \(p_t\) is Borel. We have
\[
              p_t=0\quad(t<-R),\qquad p_t=p_R\quad(t\ge R).
              \tag{2}
\]

At a vertex \(z\) count all paths with destination height at most \(h(z)+t\). The correct parameter on an incoming edge is \(t\), and on an outgoing edge it is \(t-1\), since its head is one level higher. Each retained path contributes its end indicator at \(z\) minus its start indicator there. Interior passages cancel, including those against an arrow. Write \(E_t(z)\) and \(S_t(z)\) for the numbers of retained ends and starts at \(z\). Then
\[
 \sum_{e\ {\rm in\ at}\ z} p_t(e)-\sum_{e\ {\rm out\ at}\ z}p_{t-1}(e)
 = E_t(z)-S_t(z)
 \le \begin{cases} k & (t<R),\\ -1 & (t\ge R).\end{cases}
\tag{3}
\]
Indeed for \(t\ge R\) all \(k+1\) starts at \(z\) are retained and at most \(k\) paths end there.

![A common destination height gives parameters t and t minus one.](figures/cutoff.png)
*Figure 2. Both tests use the same cutoff \(h(z)+t\). On an outgoing edge the reference height is already one greater.*

### 3.3. Games on an edge

We use Martin’s Borel determinacy theorem [Mar75] and the method of combining strategies on branches from Marks [Mar16]. Bernshteyn, Bowen and Weilacher [BBW26] suggest the use of determinacy in their discussion of Question 7.7.

Start with a distinguished edge \(e=u\to v\) of color \(c\). Deleting it leaves a half at \(u\) and a half at \(v\). The first player builds the tail half, the second the head half. In round \(r=1,2,\ldots\) the first player adds layer \(r\) in the tail half, then the second adds layer \(r\) in the head half.

A layer consists of all edges from distance \(r-1\) to distance \(r\) from the endpoint in that half. At each vertex being extended, one edge is already prescribed, initially \(e\). The player chooses the colors and directions of the other \(d-1\) edges so that the star satisfies the two rules defining \(X_n\). Use increasing color order to record the new neighbors. There are finitely many legal moves at each turn and always at least one. Every play produces a legal tree with a distinguished edge. Its finite balls are determined by finite initial segments of the play.

For fixed \(t\) and integer \(a\), the first player wins if \(p_t(e)\ge a\). Compute the score on the actual tree built by the play. Section 3.2 counts paths there even if different vertices have the same rooted type. Since the play determines every finite ball continuously and the score is Borel, the winning condition is Borel. Let \(b_t(c)\) be the largest \(a\) for which the first player has a winning strategy. This integer exists by boundedness of the score. Determinacy at \(a=b_t(c)+1\) gives the second player a strategy forcing \(p_t(e)\le b_t(c)\).

Let \(b_t\) be the median of the \(2d-1\) integers \(b_t(c)\). We show that for every integer \(t\) some tree has a vertex \(z\) with
\[
\begin{aligned}
                p_t(e)&\ge b_t       && (e=u\to z),\\
            p_{t-1}(e)&\le b_{t-1}   && (e=z\to v).
\end{aligned} \tag{4}
\]

### 3.4. How to realize all the bounds at one vertex

For the incoming edges choose \(n\) distinct colors with \(b_t(c)\ge b_t\). For the outgoing edges choose \(n+1\) further distinct colors with \(b_{t-1}(c)\le b_{t-1}\). Each candidate set has at least \(d\) colors, so after the first choice at least \(d-n=n+1\) remain in the second set. Fix this star at \(z\).

*Playing the games together.* For each edge of the star, use the strategy of the player controlling the half away from \(z\). On an incoming edge this is the first player at parameter \(t\), forcing the lower bound. On an outgoing edge it is the second player at parameter \(t-1\), forcing the upper bound.

To see that these strategies are compatible, suppose the ball of radius \(r\) about \(z\) has been built, starting with \(r=1\). In each game, the first \(r-1\) layers of the remote half are known. The first \(r\) layers on the side of \(z\) are known as well, since they are just the other branches through distance \(r\) from \(z\). The remote first player uses only the first \(r-1\) layers of the opposing half. The remote second player can use its first \(r\) layers. Thus every remote move in round \(r\) is determined using only information already available, in the order required by its own game. These moves extend disjoint branches and fill the ball of radius \(r+1\). In the union every game follows its chosen strategy. This proves (4).

### 3.5. The integer step

Apply (3) at the vertex just constructed. There are \(n\) incoming edges and \(n+1\) outgoing edges, so (4) gives
\[
           n b_t\le (n+1)b_{t-1}+
              \begin{cases} k & (t<R),\\ -1 & (t\ge R).\end{cases}
           \tag{5}
\]
The integers \(b_t\) depend only on the games, so (5) holds for the same sequence at every step.

By (2), \(b_t=0\) for \(t<-R\). Whenever \(b_{t-1}\le0\), (5) gives \(n b_t\le k<n\). Integrality forces \(b_t\le0\). In particular \(b_R\le0\).

But (2) also gives \(b_{R+1}=b_R\), since the games then have identical payoffs. At \(t=R+1\), (5) gives
\[
                     n b_R\le(n+1)b_R-1,
\]
so \(b_R\ge1\). This contradiction proves the exclusion in (1) for \(X_n\).

For \(n=2\), the tree has five edges at each vertex. Among the nine colors at least five are available for the two incoming edges. At least five are available for the three outgoing edges, so at least three remain after choosing the incoming colors. With \(k=1\), \(2b_t\le3b_{t-1}+1\) keeps the integers nonpositive, whereas the final inequality \(2b_R\le3b_R-1\) makes the last integer positive.

The strict inequality \(k<n\) is essential. At \(k=n\) the clopen bijection in Section 3.1 sends one path forward along every edge, and its scores jump from zero to one at \(t=0\).

### 3.6. What changes if the number of moves is unrestricted?

Taking \(n=2\) and \(\alpha=[X_2]\) gives \(3\alpha=2\alpha\) but \(2\alpha\nleq\alpha\) in the Borel type semigroup. Indeed, an equality \(\alpha=2\alpha+\eta\) would restrict to the excluded injection on the two displayed copies. This answers [BBW26, Question 7.7] negatively. There is no invariant Borel probability on \(X_2\), since the clopen bijection would equate total masses three and two. The two-copy action of \(\mathcal I_2\times\operatorname{Sym}(2)\) on \(X_2\times\{1,2\}\) is finitely paradoxical. After refining by input and output tags, each tag change extends to a permutation. The original compact action fails finite paradoxicality. This rules out the proposed replacement of (iv) in [FKSV26, Theorem 4.32 and Problem 4.36].

In fact these two compact actions have Borel isomorphic orbit relations, although only one is finitely paradoxical. By [FKSV26, Theorem 4.32, (iv) implies (ii)] there is a Borel bijection \(2X_2\to X_2\) taking each \((x,i)\) to a point of the orbit of \(x\). It takes each orbit of the two-copy action onto an orbit of the original action. There is no requirement here that the bijection use only finitely many group elements. This gives the distinction for finite paradoxicality discussed in [FKSV26, Remark 4.37].

Here is a direct proof in this case. In the three-to-two bijection use the third tag to enter the two copies and the first two tags to iterate. All the visits are distinct across starting points and times. Indeed one can reverse each step uniquely, and no later arrival can be a first arrival since the input tags differ. For each starting point choose the first tag visited infinitely often. This splits \(X_2\) into two Borel parts. For either part the successive visits to its chosen tag, with the tag dropped, embed countably many copies of that part disjointly in \(X_2\). All the maps are Borel, since testing for infinitely many visits and locating visits use countably many Borel tests.

Shift these visits forward by one place, fixing points outside the visit sets. The inserted points occupy the first visits, and every later visit receives its predecessor. Thus each insertion fills the whole space exactly once. Insert the two parts successively, applying the second insertion to the entire space already occupied after the first. The visit sets are Borel by the Borel injection theorem. We have obtained an orbit-preserving bijection from two copies to one. If finitely many moves sufficed, choosing the first available move at each input would give the forbidden packing.

Part (iii) asks for a finite-piece Borel injection of the space into itself missing a point of every orbit. A vertex can then have as many ends as starts, so the bound \(-1\) in (3) fails. The argument leaves this question open.

## 4. Two universal tests for compression

### 4.1. Arrays recording a rearrangement

Let \(S_n=\{1,\sigma_1,\ldots,\sigma_{4n+1}\}\) in \(\mathcal I_n\), and put \([n]=\{1,\ldots,n\}\). An array
\[
 y:\mathcal I_n\times[n]\longrightarrow S_n\times[n+1]
\]
belongs to \(\mathcal T_n\) if for every \(h\in\mathcal I_n\) and every \(j\in[n+1]\) exactly one pair \((s,i)\in S_n\times[n]\) satisfies \(y(hs,i)=(s,j)\). The rule is closed and invariant under the shift \((gy)(h,i)=y(g^{-1}h,i)\). Thus we have a compact metrizable zero-dimensional space.

If \(y(1,i)=(s,j)\), send \((y,i)\) to \((sy,j)\). For an output \((z,j)\) the unique possible input is \((s^{-1}z,i)\) where \(z(s,i)=(s,j)\). This gives a clopen bijection \(n\mathcal T_n\to(n+1)\mathcal T_n\).

To see nonemptiness, use the inverse of the bijection for \(X_n\) in Section 3.1. Let \(L(x,i)=(s,j)\) record the generator and output tag it uses on \((x,i)\), so it sends \((x,i)\) to \((sx,j)\). Put
\[
                       \Phi(x)(g,i)=L(g^{-1}x,i).
\]
This is continuous and equivariant. The condition \(\Phi(x)(hs,i)=(s,j)\) describes an input mapping to \((h^{-1}x,j)\), namely \((s^{-1}h^{-1}x,i)\). There is exactly one such pair, by bijectivity and the unique prescribed label on each input. Thus \(\Phi(x)\in\mathcal T_n\).

Here is a useful general observation. Suppose \(\phi:V\to W\) is an equivariant Borel map. A finite Borel packing on \(W\) lifts to one on \(V\) by using the word and output tag specified at the image of each input. If two outputs agree, their images agree. Injectivity downstairs gives equality of input types and tags. They therefore used the same word, which we cancel to get equal inputs upstairs. The omitted set is the full preimage of the omitted set downstairs. Indeed, given a preimage downstairs, apply the inverse of its prescribed word to the proposed output upstairs and restore the input tag. Equivariance gives the desired type, so the rule sends this input to that output. Every orbit maps onto an orbit, so completeness of the omissions lifts too.

Applying this to \(\Phi\) proves the remaining exclusion of Theorem A for arrays. A packing on arrays would lift to the one ruled out in Section 3. Before lifting a map of radius \(R\), list the products of words of length at most \(R\), choosing one such word for each product. At each input use the first listed product giving the required image. This is Borel and keeps the radius at most \(R\).

### 4.2. Turning arbitrary pieces into an array

Suppose \(nX\sim_B(n+1)X\) for a Borel subset \(X\) in any Borel action of a countable group \(\Gamma\). Let \(P_{t,i,j}\) be the sets on which \((x,i)\mapsto(tx,j)\), for \(t\) in a finite list \(T\). For each \(i\) the sets partition \(X\) as \(t,j\) vary. For each \(j\) their images partition \(X\) as \(t,i\) vary.

Use an edge occurrence for each input \((x,i)\), joining \(x\) to \(tx\) when \(x\in P_{t,i,j}\). Keep parallel edges and loops distinct. Every \(x\in X\) belongs to exactly \(n\) of the sets \(P_{t,i,j}\) and to exactly \(n+1\) of the sets \(tP_{t,i,j}\). Thus each vertex has \(2n+1\) incident slots, counting a loop twice. Form the graph whose vertices are the occurrences, with two distinct occurrences adjacent if they share an endpoint. At each endpoint of an occurrence at most \(2n\) other slots remain. Its maximum degree is at most \(4n\). Applying the vertex coloring theorem of Kechris, Solecki and Todorcevic [KST99, Proposition 4.6] to this graph colors the occurrences with \(4n+1\) colors in such a way that edges with a common endpoint have different colors and the edges of each color form a Borel set. Let \(\sigma_l\) exchange the endpoints of every edge with the color \(l\) and fix all other points. A loop fixes its vertex. In this way \(\mathcal I_n\) acts on \(X\) by Borel automorphisms, and for every \(g\in\mathcal I_n\) the space \(X\) can be divided into finitely many Borel sets on each of which \(g\) agrees with an element of \(\Gamma\).

We will use this coloring argument several times. In a Borel graph of degree at most \(D\) with finite Borel neighbor lists, fix an injective Borel binary code. Assign each point to the first finite string in a fixed enumeration that is a prefix of its code and of no neighbor's code. Such a prefix exists by finiteness. The resulting countably many classes are Borel and independent. Start with a default color and process the classes in order. Recolor each point in the current class with the first of \(D+1\) colors absent at all its current neighbors. Each point changes at most once, and the later class separates each adjacent pair. These tests are Borel. The same procedure on the graph of edges meeting at an endpoint colors edges. To obtain a maximal independent set, start with the empty set and add the points of each class having no previously added neighbor. Every omitted point has such a neighbor.

For each move \(x\mapsto tx\) in the partition write down the involution of its color, which acts as the identity there in the case of a loop. Keeping its output tag gives a Borel rule \(L(x,i)\) with the very same outputs. The formula for \(\Phi\) in Section 4.1 now gives an equivariant map to \(\mathcal T_n\). Each involution is piecewise one of the finitely many \(T\cup T^{-1}\cup\{1\}\) moves. Thus a lifted word of length \(R\) needs at most \(R\) such moves. The new orbits lie inside the old ones.

It follows that a compression on \(\mathcal T_n\) is equivalent to the assertion that every \(X\) as above has a finite Borel compression relative to the orbits intersected with \(X\). Necessity uses the lift. For sufficiency take \(X=\mathcal T_n\). Write \(\mathrm{FC}(n)\) for this assertion.

Adding an unchanged copy to both sides of \(nX\sim_B(n+1)X\) gives
\[
                    \mathrm{FC}(n+1)\ \Longrightarrow\ \mathrm{FC}(n).
\]
The universal compression question of Theorem C has a positive answer exactly when all these tests hold. Necessity follows from the clopen rearrangement on each compact test space, which precludes an invariant probability. For sufficiency use Section 2.2 to get \(nK\sim_B(n+1)K\) for some \(n\), and apply the equivalence.

Why is a single test at two copies insufficient for this argument? For instance \(3X\sim_B 4X\) gives \(4X\sim_B 6X\), so the second test would give a compression of \(2X\). To repeat the reduction at a smaller index by Section 2.1 we would need a packing of \(3X\) into \(2X\). A doubling of \(2X\) would suffice. On \(\mathcal T_3\) even a finite Borel packing of three copies into two is excluded by Theorem A. Already on \(\mathbb Z\) shifting the nonnegative integers one step to the right and fixing the rest compresses the translation action. Yet no positive number \(m\) of copies admits doubling. With displacements at most \(b\), the \(2m(2b+1)\) inputs above \([0,2b]\) would have to land in the \(m(4b+1)\) places above \([-b,3b]\). We obtain no reverse implication between successive tests.

### 4.3. Comparing the two radii

Fix \(n\ge2\). Let \(r_X,r_{\mathcal T}\) be the least radii of finite Borel compressions of \(X_n,\mathcal T_n\) for their indicated generators. Use \(\infty\) when there is no such compression. We have
\[
                          r_X\le r_{\mathcal T}\le 2r_X .
\]
The first inequality is the pullback through \(\Phi\) in Section 4.1. For the other we make the inverse bijection of the arrays into a graph to which a rule on rooted trees applies.

**Eliminating loops for the converse.** Consider any Borel directed multigraph with exactly \(n+1\) outputs and \(n\) inputs at each vertex, with the positions in both lists numbered Borelly. We will replace it by a loopless one on the same vertices with the same degrees, each new arrow of undirected length at most two in the old graph. Parallel arrows are permitted. A nonloop neighbor exists everywhere because at most \(n\) outputs can be loops.

Ignore the loops for a moment. Properly color the nonloop edge occurrences by the procedure of Section 4.2. In each color the edges form a matching. In the following exchanges always interchange the full targets, including their slots.

First remove pairs of adjacent loops. For each color and ordered pair of output positions, test both orientations of every edge of that color. Whenever both positions carry loops, exchange their targets. If both orientations qualify, the two pairs of slots are disjoint or identical. Exchange each pair just once. The two new arrows go to neighbors. Since no loop is created, the vertices still carrying loops form an independent set \(A\) in the original graph.

Now run through the colors and output positions once more. For a loop at \(u\in A\) in the given position and a neighbor \(v\) of that color, exchange the loop target with the first output at \(v\) whose target differs from \(u\). There is such an output since \(v\) has \(n+1\) outputs and only \(n\) slots can receive arrows at \(u\). The arrow from \(v\) now goes to \(u\). Thus all arrows with tails outside \(A\) stay within one original step, even if a vertex helps several times. The new arrow from \(u\) takes at most two steps and is never a loop.

Each pass exchanges disjoint pairs of positions, since the color is a matching and in the second pass at most one end belongs to \(A\). Every loop has been removed since each vertex has a nonloop neighbor. The finite tests are Borel and all target counts are preserved.

**Coloring and lifting.** Apply this to the arrows on the points of \(\mathcal T_n\) given by the inverse clopen bijection \((n+1)\mathcal T_n\to n\mathcal T_n\) of Section 4.1. Each original arrow costs at most one generator step. Properly edge-color the loopless multigraph with \(4n+1\) colors by the same greedy procedure. Each individual arrow occurrence has at most \(4n\) competitors at its two ends combined. Use an involution for each color, interchanging its endpoints and fixing absent vertices. Each involution is Borel and moves at most two original generator steps.

Send a vertex to the colored directed rooted tree of all finite nonbacktracking walks from it. The reverse of a traversal uses the same edge occurrence. This is the universal cover with the prescribed slots, even for parallel arrows. Every finite ball is a Borel function of the starting point. Crossing a color reroots the tree at that neighbor, as is seen by prefixing the connecting edge and canceling immediate reversals. The type map \(\phi\) therefore intertwines these new involutions with the generators on \(X_n\).

As in Section 4.1 let \(F(y)=w(y)y\) be a compression on \(X_n\), using chosen words. Put \(F'(x)=w(\phi(x))x\) using the new involutions on \(\mathcal T_n\). Coincident outputs have the same image under \(\phi\). By injectivity the two input types coincide, so their chosen words agree, and inverting that word gives the same array. The omitted set in \(\mathcal T_n\) is exactly the inverse image of the omitted set. Indeed if \(\phi(x)=F(y)\), applying the inverse word \(w(y)^{-1}\) to \(x\) gives a point of type \(y\) sent to \(x\). Every orbit of the chosen involutions maps onto the orbit of its type. These new orbits can be smaller than the original array orbits, which only strengthens coverage. A lifted word of length \(R\) uses at most \(2R\) old steps. Borel first-word selection among that finite list implements the map in the original action. This proves the bound. \(\square\)

Consequently, by Section 4.2, the universal compression question is equivalent to finite Borel compressibility of all the \(X_n\), \(n\ge2\). This conclusion allows the bound to depend on \(n\). The case \(n=1\) already follows by using one of the two source copies in the defining bijection.

### 4.4. Halving the number of copies

There is another equivalent question. For every compact metrizable action of a countable group, does finite Borel compression of two copies imply it for one? On copies we allow permutations of the labels. An invariant probability on one copy would give one on two, whereas the omitted set of a compression would have measure zero and countably many translates covering the space. This proves one implication. Conversely, for an action without invariant probability Section 2.2 gives \((n+1)K\preceq_B nK\) for some \(n\). Add unchanged copies until \(n\) is replaced by a power of two. Dropping the last source copy of this packing gives a compression, since the dropped image meets every amplified orbit. To justify the repeated halving, suppose \((2m+1)K\preceq_B2mK\). Add one tag and compose with the original packing to get \((2m+2)K\preceq_B2mK\). Group tags in pairs. This gives \((m+1)(2K)\preceq_B m(2K)\), since a change within a pair extends to a permutation after subdivision by input and output tags. Induction on the exponent first gives a compression on \(2K\), and the assumed implication gives one on \(K\). At exponent zero we have doubling itself. All intermediate actions are compact. This reduction asks for an implication for arbitrary actions, whereas the single test at index two asks only for a construction on \(X_2\).

## 5. Making every pattern recur

The space of Section 3 lets two players finish a tree independently on its opposite sides. If we simply pass to a minimal closed invariant set, those completions might leave the set. We build recurrence into the rules instead. Extra arrows bring the root to every requested pattern. A price must be paid for these arrows in the estimate (5). The trick is to allow very many of them to arrive at the same pattern. The bound on total arrivals will then give a small upper bound for a departure of our choice.

### 5.1. Signed directions and blank edges

Fix \(n\ge2\). Number a free basis of \(F_\infty\) and divide it into successive levels, with \(d_0=4n+1\) generators at level zero and \(d_j\) at each positive level, chosen below. At every vertex \(v\) of the right Cayley tree there are \(m_i=2d_i\) slots of level \(i\). Slot \(g\) leads to \(vg\) and is paired there with slot \(g^{-1}\). At a single vertex we call \(\{g,g^{-1}\}\) an unsigned pair. Each edge is blank or carries one arrow. An arrow in direction \(g\) uses slot \(g\) at its tail and \(g^{-1}\) at its head.

The star of level \(i\) at a vertex records all its slots of that level and an extra bit. Bits will allow us to recognize free plays. A new bit is unrestricted when its level is first introduced. At level zero require \(n\) arrivals and \(n+1\) departures. We use the left shift on decorations. Thus the configuration \(z_v=v^{-1}z\) reads \(z\) from \(v\), and a step in slot \(g\) acts on this configuration by \(g^{-1}\). Record an arrival by its direction \(g\) from its tail. Thus an arrival recorded as \(g\) conflicts with a departure recorded as \(g^{-1}\).

Deleting all edges above level \(j\) and keeping the root component, including its blank edges, gives the truncation at \(j\). At level \(j\ge1\) require the following.

- Each vertex has exactly one outgoing edge of that level. It can have any number of incoming edges of that level subject to distinct incident slots.
- A vertex can receive a level \(j\) edge only if its truncation at \(j-1\) belongs to a prescribed nonempty cylinder \(U_j\). This cylinder specifies a particular finite pattern \(P_j\) rooted at the vertex.

![Several arrows land at a copy of the prescribed older pattern.](figures/levels.png)
*Figure 3. Every vertex sends one level \(j\) arrow. Many such arrows may arrive at the root of \(P_j\), leaving a slot for its own departure.*

The space \(Z_j\) of configurations through level \(j\) is a closed subset of the product of finite star alphabets over the vertices of the tree through that level. All requirements are closed local tests. Here is a way to produce configurations. Give each generator a permutation of an auxiliary set of states. Starting at one state, trace the reduced word of a vertex, using inverse permutations for inverse letters. Two adjacent vertices then have the prescribed transition even when the last step cancels a letter. Read the stars from the states. It suffices to check edge agreement on each transition and the pattern requirements along the older transitions.

For level zero use states \((h,b)\in\mathbb N\times\{0,1\}\). For each \(r,b\in\{0,1\}\) use a separate generator whose permutation exchanges
\[
                  (h,1-b)\ \longleftrightarrow\ (2h+r,b)
                  \qquad(h\in\mathbb N)
\]
and fixes the remaining states. Use its positive direction as a departure precisely at states on the left, and record it as an arrival precisely at states on the right. Every state has two departures and one arrival from these generators, the latter determined by parity. Use \(n-1\) further generators in their positive direction everywhere. Each adds one departure and one arrival, occupying opposite slots. All unused slots are blank. This proves nonemptiness. Separately, any one slot at a fresh vertex may be prescribed blank, incoming or outgoing. Even after setting it aside, \(2d_0-1\ge 2n+1\) slots remain for the other incidences.

To extend any configuration at the preceding stage, put countably many disjoint copies of it and of a witness for \(P_j\) on each of two sides. Use their vertices as states, with the earlier generators moving inside each copy as before. For each side assign its states injectively to roots of witness copies on the other side. Dedicate one new generator to that side. Its permutation exchanges each state on the side with its assigned root and fixes all other states. Use its positive direction as a departure at each source and record the corresponding arrival at its assigned root. Each state sends exactly once. All arrivals land at witnesses, and all other new slots are blank. Start at the root of a copy of the given configuration. The earlier component there is unchanged, so every stage projection is onto.

### 5.2. Closing the finite requests

We now specify the cylinders \(U_j\). A request is a finite list of observations, each naming a vertex by a word, a level and the full star wanted there, including its bit and blank slots. These requests are countable since the stars use finite lists of signed generators. Schedule each request arbitrarily late, for instance by enumerating pairs consisting of a request number and a repetition number. At stage \(j>0\) replace the request by the empty one if a word uses a generator outside the earlier levels or an observation names a level at least \(j\). Choose a witness in \(Z_{j-1}\) if one exists. If the requested values are impossible, keep the sites but read their stars from any point of \(Z_{j-1}\).

The pattern \(P_j\) is a finite connected patch with stars **through a specified level at each vertex**. Include the root and all prefixes of the requested words, with their stars through level \(j-1\). At each of these vertices, for each \(0<i<j\), also include the sites and levels of the pattern \(P_i\) based there. Read all values from the chosen witness, even when there is no level \(i\) arrival there. In particular, at an actual arrival the values agree with \(P_i\).

Inductively each attached patch already includes the sites and levels of every older test at each of its stars. Thus the union is finite and has the same property. At overlaps use the greatest specified level. Each path used to form the union includes the stars at both ends of each step through the level of that step. This accounts for every internal edge, since a connected subtree containing its two endpoints must traverse it. Word cancellations and repeated names of a vertex cause no conflict, as all values come from one witness. Let \(U_j\) be the resulting cylinder. Its number \(N_j\) of distinct vertices and all its older star data are fixed before \(m_j\) is chosen.

When using \(P_j\) as an interior, fill each unspecified star at its vertices with one departure and no arrivals. At the root we may instead put up to \(m_j-1\) arrivals of level \(j\) while reserving a slot for its departure. All internal edges have already been specified on both sides. Every positive-level arrival has its entire required pattern inside, even when the tail is outside. A departure towards a fresh exterior head requires its target pattern there.

The inverse limit \(Z\) is the closed shift space obtained by imposing the rules at all vertices. Indeed every finite set of coordinates belongs to some truncation, including the levels on the paths to those coordinates. Each stage witness extends to \(Z\) by surjectivity and compactness. A nonempty cylinder gives a request which at every sufficiently late occurrence uses only earlier levels and has a witness by truncation. At such a stage \(j\), following the unique level \(j\) departure from any vertex visits that cylinder. Thus every orbit meets every nonempty cylinder. The rank bijection of Section 3.1, now using a fixed order on the signed base directions at both ends, gives \((n+1)Z\sim_c nZ\). No orbit is finite, by restriction of this bijection. A minimal compact space with an isolated point would consist of one open discrete orbit and hence would be finite. Thus \(Z\) is a Cantor space. We still have to arrange freeness.

### 5.3. Choosing the parameters in advance

Two different measurements are needed. A player must learn the data for a target test before making a choice. In the counting argument the same data must be covered by estimates already proved at earlier times.

Assign a positive integer length \(l_i\) to level \(i\) for **revealing data**. Set \(l_0=1\). At stage \(j\) choose \(l_j>l_{j-1}\) larger than
\[
       {\rm dist}_l(o_j,v)+l_i
\]
for every star of level \(i\) prescribed at a vertex \(v\) of \(P_j\), rooted at \(o_j\). Only older lengths occur in these finitely many tests. Here \({\rm dist}_l\) is path distance with the specified lengths, including blank edges.

Independently assign **height increments** \(H_i\) to arrows. Put \(H_0=1\). On each tree let \(h\) increase by \(H_i\) along a level \(i\) arrow. Heights are constant across blank edges. Only differences are used. When \(P_j\) is fixed let \(E_j\) be the maximum absolute height difference from its root to one of its vertices. Choose an integer
\[
                 H_j\ge E_j+2+\max_{i<j} H_i .
\]

For example, let \(L_j\) be the maximum number of letters in the words used for the sites of \(P_j\), counting letters before cancellation. We may take
\[
 l_j=(L_j+1)\sum_{i<j}l_i+1,\qquad
 H_j=(L_j+1)\sum_{i<j}H_i+2 .
\]
Indeed each step costs at most the corresponding sum of older lengths, or of older height increments, and reduction can only shorten a path.

Finally put \(\varepsilon_j=2^{-j}/(4n)\) for \(j>0\), so \(\varepsilon=\sum_{j>0}\varepsilon_j=1/(4n)\). Put \(D_0=3(n+3)\), \(m_0=2d_0\). After choosing \(P_j\), put
\[
       T_j=n+3+2N_j+N_j\sum_{i<j}m_iD_i,\qquad D_j=3T_j .
\]
Take \(d_j=4n\,2^j T_j+3\) and set \(m_j=2d_j\). In particular \(d_j\ge3\) and \((d_j-2)\varepsilon_j>T_j\).

These choices are made successively. The target \(P_j\) involves only earlier levels. Its size \(N_j\), all its distances and all its height differences are known before \(l_j,H_j,d_j\) are chosen. None of the parameters depends on a proposed packing.

## 6. Forcing the play to be free

### 6.1. What is known at a player's turn?

Play a game at a prescribed arrow of level \(i\) in direction \(g\), or at a prescribed blank edge tested in that direction. The player at the initial vertex moves first and the player at the terminal vertex second in each integer round. Each builds the half at its endpoint. For an arrow with \(i>0\) the head must realize \(P_i\). In either half the level \(j\) star at a vertex \(v\) is announced in round
\[
                     {\rm dist}_l(\text{endpoint},v)+l_j .
\]
Only finitely many stars occur per round since the lengths strictly increase and each level has a finite palette. Include the bit in each announcement. A move can therefore be coded by a natural number, with a fixed decoding for every number.

We allow all announcements and check legality as the play proceeds. Each half is responsible for its own tests.

1. On announcing a star check its counts, slots and disjointness of occupied slots. At either endpoint of the distinguished edge check the prescribed status when its level is announced. Within a half check both directions of an edge as soon as both stars of its level have been announced.

2. At a positive-level star with an arrival check the required pattern. Every observation at a site \(u\) and level \(a\) in the test for a level \(j\) arrival at \(v\) has \({\rm dist}_l(v,u)+l_a<l_j\). In the same half the triangle inequality puts this observation in a strictly earlier round. In the other half the path from \(v\) to \(u\) crosses the distinguished edge, so measuring from the opposite endpoint only reduces the time further. For an edge within one half pointing farther from the endpoint, the head pattern uses only older edges and stays beyond the edge just announced. None of it has yet been announced, since reaching the head already costs the full length of that edge.

3. A half failing first loses. If both first fail in the same round, the result is a tie. Use opposite extreme scores for a loss on the two sides and zero for a tie, as specified below. When neither half fails, the stars agree across every edge and satisfy all local requirements, giving a point of \(Z\). Section 6.3 gives each player a fixed legal half regardless of the other's choices.

All these tests are Borel, since the tests through any round use only finitely many coordinates. For a bounded integer-valued Borel payoff the largest lower bound the first player can force is also an upper bound the second player can force, by Borel determinacy [Mar75] at the next integer.

**Simultaneous use.** Fix a finite connected interior with full stars at all levels, consistent on internal edges and with the entire required pattern inside for every positive-level arrival. Use a bounding strategy for the exterior player on each boundary edge. For an inward arrow the exterior is first and can ignore the current round's interior move. For an outward arrow or a blank tested outward the exterior is second. A blank can also be tested inward by reversing the roles.

The exterior halves partition the complement. Compute their moves round by round. In round \(r\), any observation needed from another exterior half has already been announced there by round \(r-1\). Indeed the path from the interior endpoint must first cross that other boundary edge, adding at least one to its length. Interior stars are known. Thus even with countably many boundary edges each move uses only finitely many previously determined entries. Use a fixed code for the interior-facing move in each game. The resulting plays all read the same decorated tree.

Suppose each exterior strategy rules out a loss by its own half. If all exterior halves pass their tests before round \(r\), every interior-facing half passes through round \(r\). For its interior stars this follows from the prescription. For stars and edges within another exterior half it follows from the strict time advantage just proved. Agreement across another boundary edge follows from the earlier status check at its exterior endpoint. An exterior failure in round \(r\) would therefore lose. Induction proves legality everywhere.

### 6.2. A direction on every nonfree orbit

Write \(Y\subseteq Z\) for the free part. It is an invariant \(G_\delta\), since for each nonidentity word its fixed point set is closed. We seek to exclude a packing defined just on \(Y\). The games, however, must have an outcome on every play.

On a nonfree configuration form the quotient graph whose vertices are the distinct \(z_v\) and whose slots at \(z_v\) are the signed generators, with opposite slots paired. Keep loops and multiple edges. The projection is locally bijective on slots. A nontrivial stabilizer gives a closed nonbacktracking walk and hence a finite simple cycle, allowing a loop or a pair of parallel edges.

Fix a countable open basis. Enumerate all finite tables which test membership in basic open sets of \(Z\) in a specified order, taking the signed slot at the first successful test, with a default slot if none succeeds. Each table defines a Borel direction at every vertex. Say it works at a point if successive applications there never reverse the preceding slot and some vertex repeats. This is Borel by countably many tests on finite iterates. A table that works at one vertex works at its successor under the table.

At any nonfree point some table works. Follow a nonempty reduced stabilizer word until the first repeated vertex and assign the traversed slots to the earlier distinct vertices. At the closing step a reversal is impossible. For a loop the slot differs from its own inverse. Otherwise the vertex just reached could point back along the closing edge only if its earlier successor was the last vertex before closure. That would make the two steps consecutive reverses in the reduced word. This also handles parallel edges. The assignments therefore give a path continuing periodically without reversal. List these vertices in any order. For each one choose a basic open set containing it and none of the vertices later on the list. The first successful test then gives the assigned slot.

At each nonfree point take the direction \(a\) of the first table that works there. This first successful index, and hence the chosen direction, is Borel. The index cannot increase on following \(a\). A reversal would return to the starting vertex, forcing equal indices and contradicting the test for that one table. Thus the lifted iterates are nonbacktracking rays. Along each such ray the index eventually stabilizes. The vertex types then follow a single working table and are eventually periodic. Consequently the **whole** ray uses only finitely many levels, and the bits at each fixed level are eventually periodic.

### 6.3. Keeping such rays out of a half

Either player can specify a legal half in advance which no such ray can enter through the distinguished edge. We describe the construction at one endpoint. Each step fills a finite patch with full stars at every level. Give the patch a bound \(i\) so that it receives no arrows above level \(i\) and every required landing pattern is internal.

At the initial cut, and later at any boundary edge of level \(i\) leading to a fresh branch, start at the endpoint on the new side. If \(i=0\), take a singleton with the prescribed slot status as in Section 5.1 and one departure and no arrivals at each positive level. If \(i>0\), take \(P_i\) rooted there, whether or not the edge brings an arrival. Fill its missing stars as in Section 5.2. At the root keep the level \(i\) departure on the given edge if required, and otherwise choose a different slot for it. Admit a level \(i\) arrival precisely when required by the given edge. The patch uses only older edges internally, so the given edge stays outside. In both cases the patch has bound \(i\).

At each boundary edge leading farther into the half repeat the rule, matching the status already specified. The tree property makes the new branches disjoint. Each vertex is reached after finitely many extensions along its path. Every arrival test in the half lies entirely in its own patch. Thus all bits at levels \(j\) at least the bound of their patch can be set freely, since the tests in that patch use only levels strictly below its bound. Set these bits equal to the indicator that the ordinary edge depth from the original endpoint is a perfect square.

If a nonfree ray enters, it cannot turn back. Take \(j\) at least the level of the distinguished edge and every level used on the ray. Every patch it visits has bound at most \(j\), since the edge by which it enters that patch lies on the path from the endpoint. Along the ray, bit \(j\) therefore reads the square indicator at successive depths \(0,1,2,\ldots\). This is not eventually periodic, since squares occur infinitely often with unbounded gaps. This contradicts Section 6.2.

For density of \(Y\), fix a nonempty cylinder in \(Z\) and a nonidentity word \(w\). Take a stage \(j\) late enough that all observations in the cylinder and all generators in its paths and in \(w\) occur earlier. In a witness through stage \(j\), set the new level \(j\) bits differently at \(1,w^{-1}\). This affects no test through that stage, since any required pattern there uses only earlier bits. Extend to \(Z\) by Section 5.2. The new point is in the cylinder and is moved by \(w\). Thus each nonidentity word moves a dense open set, and Baire's theorem makes their countable intersection \(Y\) dense.

### 6.4. A score for all plays

Suppose a finite Borel packing \((k+1)Y\to kY\) exists with \(1\le k<n\). On free plays lift the prescribed words to actual vertices as in Section 3.2. A word carrying \(z_v\) to \(wz_v\) ends at \(vw^{-1}\). Use the reduced path to this vertex. Index the possible routes by input tag and by the chosen move and output tag. There are \(k+1\) starts at each vertex. Two paths ending at the same vertex with the same output tag must come from the same tagged point by injectivity. Their moves then agree, so reversing the common word recovers the same starting vertex. Hence there are at most \(k\) ends per vertex.

Let \(R\) bound the sum of height increments along any route, counting each letter with multiplicity. For definiteness sum these costs over the finite route list and add the costs of the signed slots used and their reverses, counted once each. On an arrow with head \(v\) let \(p_q\) count forward crossings minus backward crossings by paths with destination \(w\) satisfying \(h(w)\le h(v)+q\). For a blank edge use the test orientation instead of an arrow. The two heights there agree. Reversing this test negates its score. Each possible crossing is detected by reversing a prefix of a route to recover its start and testing the Borel rule there. Thus the scores are Borel integers bounded in absolute value by the sum of the route lengths. Edges of generators outside the finite list of letters have zero score. At a crossing the remaining path changes height by at most \(R\), measured from either endpoint. Thus scores vanish for \(q<-R\) and stabilize for \(q\ge R\).

Let \(M\) be one plus the sum of the route lengths. For either kind of edge use \(M\) if the terminal half fails first, \(-M\) if the initial half fails first and zero if both first fail in the same round. For legal plays use \(p_q\) on free plays. On nonfree plays use \(M\) if the initial vertex points across by \(a\), \(-M\) if the terminal vertex points back, and zero otherwise. These cases are exclusive. Reversal negates the score of a blank edge, including on illegal plays.

The choice of bits in Section 6.3 prevents an \(a\)-ray from entering the player's half across the distinguished edge. The initial player can therefore prevent \(-M\), and the terminal player can prevent \(M\). By determinacy every game value lies strictly between them. Whenever the score on all free plays is zero the same strategies force lower and upper bounds of zero, respectively. In particular both signs of any generator absent from the word list have zero value, even on blank edges. All values are zero for \(q<-R\) and stabilize for \(q\ge R\).

Use the simultaneous strategies of Section 6.1, always forcing the appropriate bound for the exterior player. Since these bounds lie strictly inside the extremes, no such strategy can lose by failing first. Hence every completion is legal. It is also free. Otherwise follow \(a\) from any patch vertex. The lifted ray must leave the finite patch. An exit across a boundary arrow or blank edge gives \(M\) for an outward test or \(-M\) for an inward test. Either contradicts the exterior strategy. This is why the counting inequality may be applied at the prescribed vertices.

### 6.5. Removing the blank terms

At each vertex \(x\) use the same absolute cutoff on all incident edges, written as \(h(x)+t\). The number of retained ends minus retained starts is at most
\[
 C_t=\begin{cases}k&t<R,\\-1&t\ge R.\end{cases} \tag{6}
\]
As in (3) we can compute this difference using incoming scores at \(t\) minus outgoing scores at \(t-H_i\) on arrows of level \(i\), and subtracting outward blank scores at \(t\). Only finitely many slots have actual crossings. Every retained path contributes its end indicator minus its start indicator, since intermediate crossings cancel in pairs. There are at most \(k\) retained ends. When \(t\ge R\), all \(k+1\) starts at \(x\) are retained, proving (6).

For a signed direction \(g\) at level \(i\), let \(\beta_i(q,g)\) be the value for an arrow in that direction, and \(b_i^{\rm blank}(q,g)\) the value for a blank edge in that test direction. Play the two first-player strategies on a single blank edge, with opposite test orientations. Each needs only previous rounds of the other half. Exchange their moves after each round. The scores are negatives by Section 6.4, including for a tie on simultaneous failure. Thus
\[
             b_i^{\rm blank}(q,g)+b_i^{\rm blank}(q,g^{-1})\le0 .
\]
Majorize these values by antisymmetric integers \(u_i(q,g)\), taking the value itself on the positive sign and its negative on the inverse. Define
\[
 \begin{split}
 A_i(q,g)&=\beta_i(q,g)-u_i(q,g),\\
 B_i(q,g)&=\beta_i(q,g)-u_i(q+H_i,g).
 \end{split}                                                     \tag{7}
\]
At either end the sum of the two adjusted values over an unsigned pair equals the unadjusted pair sum. This follows by antisymmetry at the common parameter used in each pair.

For a patch \(P\) with common absolute cutoff, let \(s_x\) be the cutoff minus \(h(x)\). To fix these parameters before playing, normalize the height at the root of the patch. Take any completion, for instance by first setting the local cutoff parameter to zero at each interior vertex. Connectedness and the prescribed internal edges give the same heights in every completion. Denote the incoming and outgoing lists of arrows at \(x\) by \(I_x,O_x\), with entries \((i,g)\) giving level and direction. Simultaneous play gives
\[
 \sum_{x\in P}
 \left(\sum_{I_x} A_i(s_x,g)
       -\sum_{O_x} B_i(s_x-H_i,g)\right)
                    \le k\,|P| .                       \tag{8}
\]
The sums count **all arrow incidences**, including internal ones. Directions of arrows are read from their tails. For a singleton the right side can be replaced by \(C_{s_x}\). We will use this last bound with one unit of slack. Put \(\rho=R+1\) and let \(C'_t\) equal \(k\) for \(t<\rho\) and \(-1\) for \(t\ge\rho\). Then \(C_t\le C'_t\).

Indeed use lower values for incoming boundary arrows, upper values for outgoing ones and the upper bounds \(u_i(s_x,g)\) for outward blank tests. Insert the unadjusted values at both ends of internal arrows. They cancel because both use the same parameter at the head. Insert the two outward blank bounds on each internal blank edge. These cancel since its endpoints have equal heights. At each vertex the sum of \(u_i(s_x,\cdot)\) over all slots at a level is zero. Eliminating the blank terms now yields (7) and (8), because an incoming direction \(g\) occupies slot \(g^{-1}\). This order of cancellation avoids equating \(u_i\) at different times. Only finitely many levels contribute nonzero terms.

To see the sign explicitly, replace minus the sum over blank slots by plus the sum of \(u_i(s_x,\cdot)\) over occupied slots. An incoming arrow contributes \(\beta_i(s_x,g)+u_i(s_x,g^{-1})=A_i(s_x,g)\). An outgoing arrow contributes \(-\beta_i(s_x-H_i,g)+u_i(s_x,g)=-B_i(s_x-H_i,g)\). This explains the shifted argument in the second line of (7).

## 7. The threshold survives

### 7.1. An integer attached to a pair of signs

For an unsigned pair \(P\) put
\[
 v_i(q,P)=\max_{g\in P} A_i(q,g),\qquad
 w_i(q,P)=\min_{g\in P} B_i(q,g).
\]
Then \(w_i(q,P)\le v_i(q,P)\). Indeed the minimum is at most the average of the two \(B\)'s, which equals the average of the two \(A\)'s and hence is at most their maximum. An incoming sign supplies the adjusted lower bound \(v_i\), and an outgoing sign supplies an upper bound at most \(v_i\). We use different pairs at the same star so the sign choices never conflict.

Let \(M_t\) be the median of the \(4n+1\) integers \(v_0(t,P)\), and put \(W_t=k-M_t\). We prove that \(M_t\) is nonincreasing from zero. To do this we prove the following auxiliary assertions at the same step \(t\).

1. For each \(j>0\) and \(q=t-H_j\), at least two pairs satisfy \(v_j(q,P)\le\varepsilon_j W_{t-1}\). All entries of \(A_j,B_j\) at \(q\) have absolute value at most \(D_jW_t\).
2. At the base, all entries of \(A_0,B_0\) at \(t-1\) have absolute value at most \(D_0 W_t\). Also \(A_0(t,g)\le(n+3)W_t\) for every sign \(g\).

All assertions hold for \(t<-\rho\). Indeed the unadjusted values vanish below \(-R\). Even \(B_0(t,g)\) vanishes here, since its blank correction uses \(t+1<-R\). The correction in \(B_j(t-H_j,g)\) uses time \(t\). Thus the median starts at zero, and the asserted pair bounds hold with \(W_t=k\). Assume the assertions at all earlier steps. In particular the earlier \(W\)'s are nondecreasing and at least \(k\).

### 7.2. Testing many arrivals at one target

Fix \(j>0\). Use the patch \(P_j\) with parameter \(q=t-H_j\) at its root. For any vertex \(x\) in this patch,
\[
 s_x=q+h(o_j)-h(x)\le t-H_j+E_j\le t-2-\max_{i<j}H_i .
\]
The heights relative to \(o_j\) are known before choosing any exterior strategies. Every edge on the path to a patch vertex is internal and has its status fixed by \(P_j\). Compute the differences in any witness and use the resulting \(s_x\) for all completions. Fill unspecified stars at older positive levels with one departure, and no additional arrivals. At levels \(l\ge j\) also use one departure per vertex, leaving room at the root for the level \(j\) arrivals that we shall prescribe.

For each incidence of level \(i<j\), the bound on the absolute adjusted value in (8) comes from a strictly earlier step. For a base arrival at \(s_x\) use step \(s_x+1\), for a base departure use step \(s_x\). For \(0<i<j\) use steps \(s_x+H_i\) and \(s_x\), respectively. At a vertex, take the union of the departure slots and the inverses of the recorded arrival directions. The two sets are disjoint and inversion preserves cardinality. Thus there are at most \(m_i\) incidences of this level at each vertex.

For \(l\ge j\), step \(s_x<t\) supplies two pairs with a departure of cost at most \(\varepsilon_l W_{s_x-1}\le\varepsilon_l W_{t-1}\). Fix these departures before prescribing the arrivals, avoiding any one specified pair at the root at level \(j\). In total we spend at most \(N_j\varepsilon W_{t-1}\) on these departures. Indeed only finitely many levels contribute, and \(\sum_{l=1}^m\varepsilon_l=(1-2^{-m})/(4n)\). We may now prescribe arrivals on any collection of the remaining pairs of level \(j\) at the root, taking a sign realizing \(v_j(q,P)\) on each. By (8), the sum of their values is at most
\[
 kN_j+N_j\left(\varepsilon+\sum_{i<j}m_iD_i\right)W_{t-1}
 \le T_jW_{t-1}.
\]
Here we used \(W_{t-1}\ge k\) and \(\varepsilon<1\). For any specified pair choose the reserved departure on a different pair and prescribe just the maximizing arrival on the specified pair. Since there are no other arrivals of level at least \(j\) in the patch, this gives \(v_j(q,P)\le T_jW_{t-1}\) and hence \(A_j(q,g)\le T_jW_{t-1}\) for either sign.

Suppose fewer than two pairs satisfy the required bound on \(v_j(q,P)\). Reserve one outgoing pair at the root using the earlier step \(q\). Among the remaining pairs at least \(d_j-2\) violate the bound. For each of them use an incoming arrow attaining its maximum \(A_j\). This is legal because the root realizes \(P_j\). Their sum exceeds
\[
 (d_j-2)\varepsilon_j W_{t-1}>T_j W_{t-1},
\]
a contradiction. This proves the first assertion about pairs at step \(t\) for every positive level without using \(M_t\).

### 7.3. The median cannot rise

Take a single vertex with no positive-level arrivals. Choose \(n\) base pairs with \(v_0(t,P)\ge M_t\), then \(n+1\) other base pairs with \(v_0(t-1,P)\le M_{t-1}\). Each pool initially has at least \(2n+1\) pairs. Choose signs as in Section 7.1. For the remaining departures use Section 7.2. The singleton version of (8) gives
\[
 n M_t\le (n+1)M_{t-1}+C'_t+\varepsilon W_{t-1}.
\]
Subtract \(nM_{t-1}\) and use the definition of \(W_{t-1}\) to get
\[
 n(M_t-M_{t-1})\le(1-\varepsilon)M_{t-1}+C'_t+\varepsilon k . \tag{9}
\]
Since \(M_{t-1}\le0\) and \(\varepsilon k<1\), the right side is strictly less than \(C'_t+1\). The left side is an integer, so it is at most \(C'_t\le k<n\). Thus \(M_t\le M_{t-1}\le0\) and \(W_t\ge W_{t-1}\).

### 7.4. Closing the induction

We still owe the individual bounds. In a singleton reserve one outgoing pair at level \(j\ge0\) and choose the sign realizing its minimum \(w_j(t-H_j,P)\). Fill the remaining base slots by the median rule, avoiding the reserved pair if it is at the base. If so there are still \(2n\) eligible pairs in each pool before choosing the \(n\) incoming and \(n\) other outgoing pairs. If the reservation is higher we use all \(n+1\) base departures and omit just the reserved level from the remaining positive departures. Choose these other positive departures by Section 7.2. The incoming total is at least \(nM_t\), all other base departures cost at most zero and the other positive departures cost at most \(\varepsilon W_{t-1}\). Thus for either sign \(g\) of the reserved pair,
\[
 B_j(t-H_j,g)\ge w_j(t-H_j,P)\ge nM_t-k-\varepsilon W_{t-1}\ge-(n+3)W_t.
\]
Next reserve an incoming base pair, choosing the sign realizing its maximum. Use \(n-1\) further incoming pairs and \(n+1\) outgoing pairs. Indeed, after reserving one pair and taking the \(n-1\) arrivals, at least \(2n+1-1-(n-1)=n+1\) eligible outgoing pairs remain. This time for both signs
\[
 A_0(t,g)\le v_0(t,P)\le k-(n-1)M_t+\varepsilon W_{t-1}\le(n+3)W_t.
\]
For both estimates use \(0\le -M_t=W_t-k\le W_t\), \(k\le W_t\) and \(\varepsilon W_{t-1}\le W_t\). The first lower bound is at least \(-(n+2)W_t\) and the second upper bound is at most \((n+1)W_t\). Both fit the common constant \(n+3\).

Finally if two lists \(A,B\) on opposite signs have equal pair sums, \(A\le T\) and \(B\ge-T\) entrywise, then both lists lie in \([-3T,3T]\). Indeed the common sum lies in \([-2T,2T]\), and subtraction of the other sign gives the missing inequalities. Apply this at \(q=t-H_j\) with \(T=T_jW_t\), and at \(t-1\) on the base using its preceding upper bound and \(T=(n+3)W_t\).

This completes the induction. For \(t\ge\rho\), (9) gives \(n(M_t-M_{t-1})\le C'_t=-1\) by the same integrality argument. In particular \(M_{\rho+1}<M_\rho\). But the games defining \(M_t\) have identical payoffs for all \(t\ge R\), so these two medians are equal. This contradiction proves the exclusion on \(Y\).

### 7.5. A compact free extension

We use relatively clopen colorings to preserve freeness under closure, as in [Zuc19, Lemma 11 and the proof of Theorem 2]. We retain the original configuration as a coordinate so that the rank bijection and the free part both survive.

Enumerate the nonidentity words of \(F_\infty\) as \(w_j\), \(j\ge1\). For a fixed \(j\) let \(f(y)=w_j y\) on \(Y\). We construct a continuous finite coloring \(c_j\) with \(c_j(y)\ne c_j(f(y))\). Every point has a relatively clopen neighborhood disjoint from its image under \(f\), by freeness and zero-dimensionality. Take a countable such cover. Process the sets in order, adding to \(S\), initially empty, every point of the current set whose two neighbors under \(f,f^{-1}\) have not yet been added.

The set at each finite stage is clopen and contains no neighboring pair. Thus the union \(S\) is open and independent. Every point outside \(S\) has a neighbor in \(S\), since it was passed over at some stage. Hence \(Y\setminus S=f^{-1}(S)\cup f(S)\) is open too. Take \(c_j(y)=(1_S(y),1_S(f(y)))\). Equal colors at \(y,f(y)\) would give three equal bits at \(y,f(y),f^2(y)\). Three ones violate independence, and three zeros leave \(f(y)\) outside \(S\) with no neighbor in \(S\).

Let \(C_j=\{0,1\}^2\). Take \(K\) to be the closure of the equivariant embedding
\[
 \iota:Y\longrightarrow Z\times\prod_{j\ge1} C_j^{F_\infty},
 \qquad \iota(z)=\bigl(z,(c_j(v^{-1}z))_{j,v}\bigr).
\]

Projection is a continuous inverse on the image. The action on the additional coordinates is the left shift. For each nonidentity word \(w\), take \(j\) with \(w_j=w\). The \(j\)-th colors at coordinates \(1,w^{-1}\) differ on the graph and hence on its closure, since the alphabet is discrete. No point of \(K\) is fixed by \(w\).

Write \(K_n=K\). The projection \(\pi:K\to Z\) is onto since its compact image contains the dense orbit of any one of its points. The rank rearrangement lifts by clopen pieces, as in Section 4.1. A finite Borel packing on \(K\) would restrict to the invariant copy of \(Y\). Pulling the pieces back along \(\iota\) keeps them Borel and uses the same moves, so (1) holds.

For each \(z\in Y\) the fiber of \(\pi\) consists of one point. Indeed, in any sequence of graph points projecting to a sequence tending to \(z\), continuity of every coding coordinate on \(Y\) forces all limiting coordinates. The closure of each orbit in \(K\) projects onto \(Z\) by the same compactness argument. Hence it contains all these singleton fibers, which together are dense in \(K\). Thus \(K\) is minimal. Its orbits are infinite by freeness, so the argument of Section 5.2 shows that \(K\) is a Cantor space. This completes the proof of Theorem A. \(\square\)

In particular no finite Borel self-injection of \(K_n\) can have image in a proper closed subset, by Section 2.1. Even a finite open cover translated disjointly into a proper nonempty open set is impossible. A clopen partition refining the cover would give a compact image there. Topological amenability is impossible as well. The second assertion of Proposition 1 with \(B=K_n\) and \(m=2\) would give \(K_n\sim_B 2K_n\), contrary to (1).

### 7.6. What the clopen theory already gives

Failure of almost unperforation in the Borel order is already known [BBW26, Proposition 6.22]. Their example compares two types. Question 7.7 asks about multiples of a single type, here the type of the whole space.

Ara and Exel obtained clopen thresholds earlier, for a clopen subset of the space. Let \(n\ge2\), and take the commutative monoid with one generator \(u\) and the relation \(nu=(n+1)u\). Their embedding theorem [AE14, Theorem 7.11 and the proofs of Corollaries 7.6 and 7.12] represents \(u\) by a clopen subset \(A\) of a compact metrizable zero-dimensional space with an action of a finitely generated free group. The embedding reflects the order, so \((n+1)A\sim_cnA\) and \((k+1)A\npreceq_ckA\) for \(1\le k<n\).

The examples here also give both existence claims directly. Keep only the subgroup generated by the finitely many moves in the clopen bijection of (1). It is finitely generated and free by Nielsen–Schreier. The action remains free. Every packing using the subgroup is still a packing for the original action, so all the lower bounds persist, even for Borel pieces. Take the whole space as the clopen subset. At \(n=2\), writing \(u\) for its Borel type, set \(a=2u\) and \(b=u\). Then \(3a=6u=2u=2b\), yet \(a\nleq b\).

Boldrini and Prasad [BP26, Theorem 6.11 and Remark 6.15] give topologically free minimal Cantor actions with failure of plain paradoxes for clopen pieces. Topological freeness only requires that each nonidentity element have fixed point set with empty interior. Their method already yields arbitrary clopen thresholds, as the following specialization explains.

Start with the monoid \(\{0,\ldots,n\}\) under addition capped at \(n\). Adding any finite list gives its ordinary sum capped at \(n\), so this operation is associative. It is conical, since a sum can be zero only if both summands are zero. Its algebraic order, defined by \(a\le b\) if \(a+c=b\) for some \(c\), is ordinary order. Indeed adding cannot decrease a value and for \(a\le b\) the difference \(b-a\) is a witness. Every nonzero element is an order unit, since \(n\) copies already attain \(n\). Embed this simple cone by [Weh05, Corollary 2.7] into a simple normally divisible refinement cone. Unitarity ensures order reflection, since an additive witness between two embedded elements belongs to the image.

Keep a countable submonoid by starting with the embedded seed. At each successive stage, adjoin one half for every current element. For every equality \(a+b=c+d\) of current elements adjoin a two-by-two matrix with row sums \(a,b\) and column sums \(c,d\). For each current pair \(x\ne0,y\) adjoin a witness \(z\) to \(y+z=rx\) for some positive integer \(r\). Close under finite sums. These choices exist by divisibility, refinement and simplicity. Each stage is countable, so the union is countable. Any finite tuple of its elements occurs in a common stage, so the union has refinement, is simple and is divisible by two. Conicality is inherited. The embedding of the seed still reflects order, since any new witness would also be a witness in the ambient cone.

For the image \(u\) of \(1\), \(iu\le ju\) exactly when \(i\le j\) or \(n\le j\), and \(iu=ju\) exactly when \(\min(i,n)=\min(j,n)\). In particular \((n+1)(2u)\le nu\) but \(2u\nleq u\), since \(n\ge2\). Thus almost unperforation fails. It would give \(a\le b\) whenever \((r+1)a\le rb\) for some positive integer \(r\). The unit \(u\) has a half, necessarily nonzero and hence an order unit.

Apply the pointed realization [BP26, Theorems 5.3 and 5.5, Remark 5.4] with unit \(u\), then [BP26, Theorems 6.1 and 6.11 and Lemma 4.7] to pass to a dense subgroup isomorphic to \(F_\infty\) acting minimally and topologically freely on the Cantor space. Density preserves the type semigroup, since any single image of a clopen set can be matched by an element of the subgroup in the compact-open topology. Indeed, to reproduce \(gU\), require a homeomorphism to send \(U\) into \(gU\) and its complement into the complement of \(gU\). Both are open conditions since the two source sets are compact. Surjectivity forces equality. Replace the moves separately on each piece, keeping all target sets and labels. The whole space has type \(u\), so the capped order gives exactly the clopen threshold \(n\). This comparison concerns the clopen order. An order obstruction in that monoid alone does not exclude a packing by Borel sets. The games above give that exclusion and allow a free action.

Proper infiniteness of the reduced crossed product does not detect the threshold. For a countable group admitting an action on some Hausdorff space with two independent north–south elements, [Lup26, Theorem 5.1] applies to every action by homeomorphisms on a nonempty compact Hausdorff space. In the commutative case the absence of an invariant probability implies that the reduced crossed product has properly infinite unit.

Here is the auxiliary action for \(F_\infty\). On binary sequences use the prefix substitutions \(0w\mapsto00w\), \(10w\mapsto01w\), \(11w\mapsto1w\). The domain cylinders partition the space, as do their images, giving a homeomorphism. The two constant sequences are fixed. Outside a prescribed cylinder about the all-one sequence the initial run of ones has bounded length. Each step shortens this run until a zero leads, and every subsequent step adds a leading zero. Thus sufficiently large powers send the complement of any neighborhood of the all-one sequence into any neighborhood of the all-zero sequence. Inverse powers give the reverse assertion. Conjugating by the flip of the first bit gives a second such map with both poles different from the first pair. Send two free generators to these maps.

Consequently the unit of \(C(K_n)\rtimes_r F_\infty\) is properly infinite for every \(n\ge2\), since (1) excludes an invariant probability. Equivalently, the algebra contains two isometries with orthogonal ranges. They cannot arise from a finite Borel packing of \(2K_n\) into \(K_n\), since there is none.

## 8. Pairing in two steps

### 8.1. A forest with finite pasts

Let \(S\) be a finite symmetric generating set for the group acting on \(K\). Join distinct points \(x,sx\) for \(s\in S\). Use the resulting distance even at points with nontrivial stabilizer. We first produce a Borel function \(f\) taking each point to a neighbor, and a Borel function \(r\) with nonnegative integer values such that
\[
                         r(f(x))>r(x).
\]
The useful feature is that the entire set of iterated predecessors of each point will be finite.

Use the finite packing of Section 2.2, say from \(N+1\) copies into \(N\). Its moves need not belong to \(S\). In the countable group case we take those moves and their inverses for our finite symmetric set. No generation assumption is needed in this case.

**Following the latest visit.** At each point use slots \(0,1,\ldots,N\) for the input tags and \(1,\ldots,N\) for the output tags. Each input gives an arrow to its output slot, and no two arrows enter the same slot. Start at slot zero at every vertex and on arrival continue from the slot reached.

No slot occurs twice among all walks, counting all times. Indeed an arrival determines the previous slot uniquely, and slot zero has no predecessor. Trace two purported occurrences backward for the shorter of their two times. If the times differ, a starting slot has a predecessor. If they agree, the two launches coincide and determine the same walk. Thus each vertex \(x\) has only finitely many visits, including its own launch at time zero. Write \(\rho(x)\) for their largest time. A visit at a given slot and time is a Borel test, by tracing back to a launch using the finitely many possible inverse moves. The maximum is therefore Borel. Continue one visit at that time, fixing a choice for each possible set of tied slots, and write \(a(x)\) for its move and \(u(x)=a(x)x\) for the next vertex. It has a visit at time \(\rho(x)+1\), so \(\rho(u(x))>\rho(x)\).

**Returning to the prescribed generators.** If these are already single steps, take \(f=u\) and \(r=\rho\). Otherwise fix a word in \(S\) for each move, padding with identities to one common length \(L\ge1\). At \(x\) consider all occurrences of \(x\) just before a step of the chosen path from some \(y\) to \(u(y)\). If \(t\) steps have already been taken on that path, give this occurrence score
\[
                         L\rho(y)+t+1,\qquad 0\le t<L .
\]
There are finitely many candidates. For each move and offset, undo the first \(t\) steps at \(x\) and check whether the recovered source uses that move. The path starting at \(x\) provides at least one candidate. Take \(r(x)\) to be the largest score and \(f(x)\) the next point of a maximizing occurrence. Fix a choice for each possible table of moves and visit times. These choices are Borel. If the path continues, its score there has increased by one. At its last step the path starting at \(u(y)\) has score at least \(L(\rho(y)+1)+1\). Thus \(r\) strictly increases, so the chosen step cannot be a loop, even with the padding.

On \(X_n\) we can use the original arrows. Use the rank bijection of Section 3.1 with the slots just described. The lists at a rooted type are ordered by color. Reversing a color recovers the corresponding position at the other end even if several colors lead to the same type. The successor then always follows an arrow. On \(\mathcal T_n\) we may use the inverse of the defining bijection, with the copy indices as the positions in the lists.

### 8.2. Passing one unpaired point to a parent

Call \(f(x)\) the parent of \(x\), and write
\[
 P(x)=\{y:f^j(y)=x\text{ for some }j\ge0\},\qquad s(x)=|P(x)|.
\]
Every such \(j\) is at most \(r(x)\). Hence the past \(P(x)\) is finite and can be found Borelly. Removing the edge from \(x\) to its parent cuts off precisely \(P(x)\). Indeed, every point in it still reaches \(x\) by parent steps, and for \(y\ne x\) membership of \(y\) and \(f(y)\) in \(P(x)\) agrees. The parent of \(x\) lies outside by strict increase of rank. Thus every edge separates its endpoints, and we have a forest. Every infinite simple ray follows parents, since a step to a child would force steps to children forever, strictly decreasing rank. Forward paths in a component eventually meet, first for adjacent vertices and then by transitivity. In particular each component has one end. Several components may belong to the same group orbit.

The past of \(x\) is the disjoint union of \(\{x\}\) and the pasts of its children. Thus
\[
                         s(x)-\sum_{f(y)=x}s(y)=1.
\]
List the children with odd \(s(y)\) in the order of their chosen incoming arrows at \(x\). Pair them in order and, if one is left, pair it with \(x\). Exactly when the list has even length, \(s(x)\) is odd and \(x\) itself goes to its parent's list. Every point is paired once. The two points are adjacent or have a common parent. This gives the asserted perfect matching in the square of the graph.

![Three odd children are paired with one another and with their parent.](figures/pairing.png)
*Figure 4. Three leaves each have past size one. Pair the first two through their parent, then the third with the parent. The parent's past has size four, so it sends no point upward.*

**The choice of words.** In the zero-dimensional construction the word of length at most two taking a point to its partner can be chosen of Baire class one, with the finite set of words given the discrete topology. Use the clopen packing of Section 2.2. The test for a visit to a fixed slot at a fixed time is clopen by finite backward search. If only times up to \(j\) are tested, the resulting move and latest time are locally constant and eventually correct at each point. The finite table of moves and times used in the subdivision is then also eventually correct, since its sources are given by fixed homeomorphisms. Thus we have locally constant approximations to the parent label, eventually correct at each point.

At stage \(j\) use these approximate labels throughout. To list the children, reverse each incoming arrow and test whether its source chose that very arrow. This also deals with coincidences of endpoints. Compute the list of odd children recursively, stopping after \(j\) levels with empty lists. For each vertex \(x\), all sufficiently late approximations give the right list there whenever the depth allowed exceeds \(r(x)\). Indeed all child tests eventually agree, and the assertion for each actual child follows by induction on rank. Apply this at \(x\) and its parent. The resulting locally constant words therefore stabilize to the desired words. The approximations need not give matchings. \(\square\)

### 8.3. Why the radius and the regularity matter

**One step does not suffice.** Suppose that on \(X_n\), \(n\ge2\), a Borel matching pairs every point with a neighbor. For each pair use the least connecting color, the same in both directions. By reversal this gives a perfect matching of the vertices in each actual tree.

Play the game of Section 3 at a distinguished edge, asking whether the edge belongs to this matching. For either fixed role, tail or head, at most one color lets the player in that role force a match. Otherwise place two edges of those colors at one center, with the given role on the exterior side. There is room for both, since \(n\ge2\). Simultaneous play would match the center twice. Avoid the at most two exceptional colors in choosing a full star, possible since \(4n+1-2\ge2n+1\). At each edge the interior player cannot force a match. By determinacy the exterior player can force its absence. Their simultaneous play leaves the center unmatched. This proves the sharpness in Theorem B(b).

**A clopen obstruction.** For \(1\le m<n\) and \(k>m\), the space \(mX_n\) cannot be divided into \(k\) pairwise equidecomposable clopen parts by finitely many clopen pieces. At \(m=n\) all positive \(k\) work, by iterating the clopen rearrangement in Section 3.1 to get \(nX_n\sim_c knX_n\).

For the obstruction suppose there are such parts. Use a clopen piecewise bijection from the first part to each part, taking the identity for the first. Lift their words to the actual tree as in Section 3. If \(a(v)\) of the \(m\) labels at \(v\) belong to the first part, there are \(k a(v)\) starts and exactly \(m\) arrivals at \(v\), counting stationary paths. Indeed an actual target with a given label belongs to exactly one part. Use the inverse of that part's bijection at its rooted type and reverse the prescribed word at the actual target. This gives an arrival. Any second arrival must use the same part, input type, label and word, hence the same actual start. For the net flow \(p\) in the arrow direction this gives
\[
                         \operatorname{div}p(v)=k a(v)-m .
\]
Here and below divergence is outgoing minus incoming flow.

Modulo \(k\) the flow is determined by the edge color. Indeed it is continuous on the compact space with a distinguished directed edge, by the clopen word choices and a uniform length bound \(R\). Thus some number \(l\) of layers in the two halves determines it. If \(l>0\), vary the last layer on the tail side. For every other edge incident to the head the altered layer lies beyond its first \(l\) layers. The divergence at the head is fixed modulo \(k\), so the residue on the distinguished edge is unchanged. Reverse the roles and repeat. The two halves extend independently, so this removes all layers. Changing one outgoing color in a star now shows that all colors have the same residue. There is one extra outgoing edge, so it is \(-m\).

Cut the paths by destination height as in (3). With the median game values \(b_t\) of Section 3 the upper bound on arrivals gives
\[
                         n b_t\le(n+1)b_{t-1}+m.
\]
Starting from zero far below, the integers \(b_t\) stay nonpositive because \(m<n\). The eventual value \(b\) for the uncut game is at least \(-m\) by the same inequality. On any color the two optimal strategies played together realize its value, so \(b\equiv-m\pmod k\). Hence \(b=-m\). Every color must have that value. If one is higher, include it among the incoming colors of value at least \(b\), then choose the outgoing colors of value at most \(b\). For a lower value choose the outgoing list first. Each pool has at least \(2n+1\) colors. Either choice forces inward flow greater than \(m\), impossible.

Add \(m\) to the flow on every arrow. The new divergence is \(k a(v)\ge0\). On every edge leaving a prescribed ball the exterior player can force net flow into the ball or zero, using the corresponding optimal strategy for the old flow. Combine these strategies from the boundary inwards. At each noncentral vertex the flow toward the next vertex closer to the center must be nonnegative by nonnegative divergence. If this flow is zero, the divergence and each flow from a more distant neighbor are zero. At the center the same reasoning forces all terms to vanish. Working back out makes \(a\) vanish throughout the ball. Hence \(a\) vanishes on a dense set of rooted types. It is locally constant, so the first part is empty, a contradiction.

In particular no finite clopen choice of words gives a perfect matching on \(X_n\), at any radius. Otherwise write \(T\) for the continuous partner map. Around each point choose a clopen set \(U\) disjoint from its image, by distinguishing the point from its partner on a finite ball. Take a finite subcover. Start with \(D=\varnothing\) and for each \(U\) in turn add \(U\setminus T^{-1}D\) to \(D\). This keeps \(D\) clopen and selects at most one point per pair. At the end it meets every pair, giving a clopen division into two equivalent parts. This proves Theorem B(b).

The same two obstructions hold on \(\mathcal T_n\). In fact \(\Phi\) is injective. From the array we can read every incoming color and the color of every outgoing arrow by the inverse rule. Repeating this at each rerooted array reconstructs all finite balls of the tree. Thus a matching on arrays restricts to the invariant embedded copy of \(X_n\), with clopen word choices restricting to clopen choices.

### 8.4. Borel divisions

Return to the forest in Section 8. For each \(k\ge2\) it gives a Borel partition into sets of size \(k\) and diameter at most \(2(k-1)\). At a vertex collect the unused points of its children and add the vertex. If the collection has size \(r\) modulo \(k\), \(0\le r<k\), pass its \(r\) shallowest points to the parent. Order the rest and take consecutive groups of size \(k\). Fix all choices, including ties, for each finite set of words of child labels. Each computation in a finite past agrees with the computation in every larger past. By induction every passed point retains all its ancestors up to the present vertex, since these are strictly closer to that vertex. Each point passed up is therefore at depth at most \(k-2\) and reaches the next vertex from at most \(k-1\) steps away. None can remain unused forever. These finite computations give the diameter bound and Borelness.

The partitions can also be made compatible under divisibility if we allow a different diameter bound at each size. First pair, contract the pairs, group three contracted points, then four, and continue. Give a block its maximum rank and choose as parent the block containing the successor of a maximizing point, fixing the maximizing position for each list of ranks. The rank strictly increases. To work with the first entries as representatives, send each entry to the same position in the parent block. Each such step interchanges positions within the old block, takes one original step from the maximizing point, then interchanges positions in the new block. There are finitely many Borel choices of these bijections, each costing at most \(2d+1\) original steps if the old diameter bound was \(d\). The division above groups only equal positions. Use its groups of first entries and concatenate their blocks. This again bounds diameters. Splitting sufficiently large factorial blocks into consecutive \(k\)-blocks is independent of the stage, since \(k\) divides every intervening block size. The resulting partition refines the one for every multiple of \(k\). Positions in any one partition give pairwise equivalent Borel parts by finitely many group moves.

## 9. Infinite orbits and arbitrarily long lists

### 9.1. An automorphism moving at most four steps

The diameter bound in Section 8 grows with the number of points in a block. We now keep the distance between consecutive points bounded independently of that number. First we order the whole of each forest component.

**An automorphism.** Give the forest a proper Borel coloring \(b\) by a finite set of integers. If \(h\) is the number of possible child labels, give each vertex a color among \(0,\ldots,h\) unused by its children, fixing a choice for each list of child colors. This recursion on the finite past is Borel since child ranks strictly decrease.

Mark \(v\) if \(b(v)<b(f(v))>b(f^2(v))\). Marks cannot be consecutive. Every forward path meets a mark. Otherwise any rise in its colors would have to be followed by a rise forever, since a first subsequent fall would give a mark. With no rise the colors would strictly decrease forever. Both alternatives contradict finiteness of the palette. Give marks color two. Before the next mark on the forward path give color zero at odd distance from it and one at positive even distance. This is a proper Borel coloring \(c\) with colors \(0,1,2\).

At \(v\) arrange in a circle the place for the parent, a place for \(v\) itself and places for its children in order of their incoming labels. Read the circle forwards if \(c(v)<c(f(v))\), backwards otherwise. From a place take the next one and, if it stands for an edge, cross to the corresponding place at the other end. Starting at a vertex place, stop at the next vertex place. This defines the successor \(T\).

Here is why the search stops within four edge crossings. Give the starting place value four. On entering \(v\) from its parent give the arrival value \(2-c(f(v))\), and on entering from a child give it \(3-c(v)\). These values are nonnegative. After a step down we can only continue down, and only if \(c(v)>c(f(v))\). After a step up, to continue up requires \(c(v)<c(f(v))\). A turn from up to down decreases the value by one. Hence each crossing strictly decreases the value. Replacing \(c\) by \(2-c\) reverses every circle. This retraces the crossings between vertex places, giving the inverse of \(T\) with the same bound.

From any place we eventually cross to the parent. Indeed, every excursion to a child returns by induction on rank, so the circle advances to the parent place. In particular the ranks visited are unbounded and a return to the starting place is impossible. When we enter from the parent, we visit the entire past before crossing back. This gives the list for the past, with the vertex first or last according to the direction of its circle. These lists are intervals, since the parent edge is the only entrance and reentry would repeat a place. The nested lists along a forward path exhaust the component because forward paths meet. Thus \(T\) gives one infinite orbit on each component, and every interval between two points is finite.

All these searches are Borel. In the zero-dimensional construction the words for \(T\) and \(T^{-1}\) can also be chosen of Baire class one. As in Section 8, at stage \(j\) use the approximate parent labels and truncate the preliminary coloring at depth \(j\). This coloring stabilizes by the same induction on rank. Look ahead at most \(j\) steps for a mark, using a default color if none is found. The actual search for a mark stops in finite time, so the three colors stabilize too. Read the at most four letters for the successor or predecessor from these local data, stopping after four crossings in any case. Only finitely many tests are needed, and they all stabilize. This gives locally constant approximations in both directions.

### 9.2. Passing remainders between finite cells

Fix \(k\ge2\). Working up through each finite past, collect the vertex \(v\) together with all points passed to it by its children. If the collection contains no unbroken descending chain of \(2k\) edges starting at \(v\), pass the entire collection to the parent. Otherwise close a cell with top \(v\) and choose one such chain, fixing a choice for each collection of child-label words. If the collection has size \(r\) modulo \(k\), \(0\le r<k\), pass only the chain vertices of depths \(0,2,\ldots,2r-2\), passing none if \(r=0\). Keep all other points as a block at \(v\). It is nonempty since it contains the chain vertex of depth one, and its size is divisible by \(k\) by the choice of \(r\). The rule uses only finite lists in \(P(v)\) and so is Borel.

We check directly that the blocks partition the space and are connected in the square. Describe a point below \(v\) by its word of child labels from \(v\), with the empty word for \(v\). On passing points to a parent, prefix their words by the appropriate label. The following properties hold for the set of words passed from each vertex.

First, a nonempty set contains the empty word. On the path to a word in the set, no two consecutive prefixes are missing. At a fork along paths to words in the set, if the next prefix on one branch belongs to the set, so does the next prefix on every such branch. These assertions hold at closing because we pass alternating vertices of a single chain. They survive collection at the next vertex, since each contributing child passes its own empty word and forks below a child are handled within that child.
Also, for each passed word there is a depth \(d<2k\) through which all its prefixes are present and after which it has at most \(2k\) further letters. At closing take \(d=0\). At a vertex passing the whole collection choose zero for the empty word and increase the child's \(d\) by one for every other word. Reaching \(2k\) would have closed the collection. Therefore all passed words have length less than \(4k\). Each point is kept exactly once, since its word length increases by one whenever it passes up. At a closing vertex \(v\) the number passed is \(s(v)\) modulo \(k\), since all blocks already kept in \(P(v)\) have sizes divisible by \(k\).

When the alternating vertices are removed at closing, the words kept still have no two consecutive missing prefixes. Indeed, at a deleted prefix of positive depth the preceding prefix lies on the chosen chain and remains. The following prefix toward any kept word also remains. It is present by the fork property applied to the chosen chain, and its depth is odd. Thus each kept vertex can climb to depth zero or one by steps of at most two, skipping missing prefixes. All such endpoints are within two steps of one another. This proves connectivity in the square.

### 9.3. Six steps for lists and ten for cycles

Choose a spanning tree of this last finite graph and root it. Output a vertex before its ordered child lists at even depth and after them at odd depth. A leaf gives a one-point list. Inductively, the list at an even vertex starts there and, if it has children, ends at its last child since that child is odd. The list at an odd vertex ends there and starts at its first child when one exists, since that child is even. At joins between child lists at most one side costs an extra edge beyond the two through the parent. A join involving the parent costs at most two. Thus consecutive entries are within three tree edges, hence six original steps. Cut into consecutive \(k\)-lists. All the finite choices and searches can be made Borelly.

Every jump of three tree edges goes from an odd-depth vertex to an even-depth vertex. At an even parent it goes from one child to a child of the next child. At an odd parent it goes from a child of one child to the next child. Thus, writing \(e(x)\) for the parity of the depth of \(x\), the cost of a jump from \(x\) to \(y\) in tree edges is at most \(2+e(x)-e(y)\). Indeed distinct parities give odd distance, and a jump of three in the other direction is excluded. The middle parity cancels, so two consecutive jumps together cost at most five tree edges. Put each list in cyclic order by taking the even positions in increasing order from zero, followed by the odd positions in decreasing order. Each index gap, including the closing gap, is at most two. The resulting permutation has cycles of length \(k\) and moves at most ten steps. \(\square\)

## 10. Which limits give a compression?

Let \(G\) be the orbit graph of a Borel action on a standard Borel space with a finite symmetric generating set. Displacement and step bounds are uniform over the space. A Borel injection of bounded displacement is given by finitely many group moves on Borel pieces, by taking the first suitable word. We show that the following are equivalent.

1. A Borel injection of bounded displacement omits a point of every component.
2. The vertices admit a Borel partition into one-sided infinite simple rays with bounded step.
3. A Borel automorphism of bounded displacement has infinite orbits and a Borel transversal for its own orbits.
4. For each \(k\ge2\) there is a Borel partition into ordered lists of length \(k\), with a common finite step bound. At each vertex the positions, counted from zero, are bounded as \(k\) varies, and the successor is eventually defined and constant.

The position bound in 4 may depend on the vertex. A Borel partition into rays specifies the initial points and the successor Borelly. There can be many rays in one component. A transversal in 3 meets each orbit of the automorphism exactly once.

### 10.1. From omissions to a partition

Start with an injection of bound \(R\ge1\) in 1. The iterates of omitted points form disjoint rays with step at most \(R\). Indeed an equality between iterates of omitted points can be canceled back to equality of those points at equal times, or to an omitted point in the image. The latter is impossible. Their union \(U\) is Borel, since the image of a Borel set under an injective Borel map of a standard Borel space is Borel. At a point of \(U\) the index along its ray is the largest \(j\) for which it has a predecessor under the \(j\)-th iterate. Equivalently it is one less than the first missing predecessor length. Thus the index is Borel too. Outside \(U\) choose a parent one graph step closer to \(U\). This gives trees attached to the individual points of \(U\). Call an outside vertex infinite if it has infinitely many descendants in these trees, a Borel test by searching every finite depth. Every infinite vertex has an infinite child. At each such vertex select an infinite child, fixing a choice for each set of eligible child labels. These choices give additional disjoint rays covering all infinite vertices. Indeed there is at most one previous vertex, and tracing backwards decreases the distance to \(U\).

Call the points on all these rays sites. At each site take the finite rooted tree consisting of the site and the subtrees of its children with finite descendant sets. These trees partition the space, since every remaining vertex has a nearest site ancestor. Use the order of Section 9.3 on the tree itself, with the site at depth zero. Consecutive entries cost at most three original steps. Its list starts at the site and ends within one step of it. The next site is within \(R\) steps of the present site, so a join costs at most \(1+R\). Concatenate the lists along each ray. Give a site in \(U\) its index on its ray as rank and a site outside \(U\) its distance to \(U\). The rank increases along each site ray. On tracing predecessors the pair consisting of the rank of the site and the position in its list decreases in lexicographic order. Thus every point has a finite past. This gives 2 with bound \(\max(3,R+1)\). The distances and finite traversals are Borel by enumeration of finite paths.

From 2, number the entries on each ray from zero and take them in the order
\[
                         \ldots,7,5,3,1,0,2,4,6,\ldots .
\]
Successor in this order gives 3 with at most twice the step bound. The old initial points form the transversal. Conversely, from 3 shift forward on the nonnegative halves starting at the representatives and fix the rest. These halves are Borel by taking the union of the nonnegative iterates of the transversal. The omitted set is exactly that transversal and meets every original component. This gives 1.

Starting directly with the construction from 1, we can get 3 with bound \(2R+1\). Order the sites as just displayed. Substitute their finite lists, reversing the lists at odd indices. A join between two odd sites or two even sites costs at most \(2R+1\) since one end is the site itself. The join from 1 to 0 uses the sites themselves. Internal steps cost at most three.

### 10.2. Finite lists

![Initial positions and successors on lists cut from a fixed ray.](figures/lists.png)
*Figure 5. The point at index 2 starts a new list for length two, ends a list for length three and has its permanent successor from length four onward.*

Splitting the rays in 2 into consecutive \(k\)-lists gives 4, since each fixed vertex eventually lies in the first list of its ray. Conversely the eventual successor in 4 is a bounded Borel injection. A collision would occur on all sufficiently late lists. A vertex with \(j\) successive predecessors in the limit has position at least \(j\) on all sufficiently late lists, by simultaneous stabilization of those finitely many steps. Thus each predecessor chain terminates at an omission. This proves 1. In fact tracing back to the first missing predecessor gives a Borel index on each of the resulting rays.

There is also a weaker sufficient and necessary condition. Allow finite lists of lengths at least \(k\), retain the common step bound and the requirement that every successor is eventually defined and constant, and replace the position bound by the following requirement. In every component some vertex is first infinitely often. Indeed all possible predecessors of a vertex belong to a fixed finite ball. After their successors stabilize, the vertex is always first or never first according as the limit omits it or covers it. Necessity again follows by splitting rays.

The weaker test need not give a ray partition by the limiting successor itself. On the integer line take the even integers in increasing order and two rays of odd integers running outwards from \(1\) and \(-1\). Cut the odd rays into lists of length \(k+2\). Cut the even line into lists of length \(2k+2\) with one starting at \(-2k\). Every step costs two. The odd starting points are always first and each fixed even integer is eventually internal to the list containing zero. Yet zero has position \(k\) and has predecessors of every length in the limit.

### 10.3. Why stabilization alone is insufficient

For example take addition by one on the dyadic integers. End lists of length \(2^{k+1}\) at the points congruent to \(2^k\) modulo \(2^{k+1}\). On each orbit these points occur at exactly the prescribed spacing. The end sets are disjoint, so each successor stabilizes to addition by one. The position of zero is \(2^k-1\). Yet this action preserves the probability assigning mass \(2^{-j}\) to every residue class modulo \(2^j\). A finite Borel self-injection preserves total mass by additivity on its pieces. An omitted complete section would therefore have measure zero and countably many translates covering the space.

Even under the hypotheses of Theorem B the choice of initial points matters. In fact let \(T\) be any Borel automorphism of a standard Borel space with every orbit infinite. We can approximate \(T\) by finite lists of lengths greater than \(k\), using only steps of \(T\), with every position tending to infinity.

Start with every point marked as a cut. At stage \(k\ge1\) use Section 4.2 to give a finite proper Borel coloring to the graph joining points at distances \(1,\ldots,k\) along a \(T\)-orbit. Among the preceding cuts retain just the strict color minima compared with other cuts at these distances in either direction. The new cuts are more than \(k\) steps apart. From any old cut move, when possible, to a lower-colored old cut within \(k\) steps. With \(h\) colors this reaches a new cut within \(hk\) steps of the starting point. Thus on every orbit the cuts remain unbounded in both directions.

The intersection of the nested cut sets has at most one point per orbit. Remove this Borel intersection from all stages. Cuts still occur arbitrarily far in either direction. Take lists from each cut up to but excluding the next, using the order of \(T\). The lengths and positions are Borel by finite searches in the two directions. Each point eventually ceases to be a cut, as do its successor and any fixed finite set of predecessors. Consequently each point is eventually internal, its successor stabilizes to \(T\), and its position tends to infinity. For the automorphism in Section 9 all steps cost at most four.

On \(X_n\) use the original arrows for the forest of Section 8 and take its automorphism \(T\) from Section 9. Even a Borel set meeting each original orbit and meeting each orbit of this \(T\) at most once would give a one-step compression. Follow \(f\) from each chosen point. Strict increase of rank makes these simple rays. They are disjoint since distinct starting points lie in different forest components. Their union is Borel as the image of the Borel injection sending a starting point and a time to the corresponding iterate. Shift along them and fix the other points. Section 15 will exclude such a compression. Thus the existence of the automorphism in Theorem B(c) leaves a genuine choice of initial points to be made.

## 11. Why every finite Borel self-injection has dense image

We return to the spaces in Theorem A. Put \(Y=X_n\) or \(\mathcal T_n\), with \(n\ge2\). Let \(F:Y\to Y\) be a Borel injection with \(F(x)\in Sx\) for some fixed finite \(S\subseteq\mathcal I_n\), and put \(D=Y\setminus F(Y)\). A *complete section* is a set meeting every orbit. If \(D\) is a complete section, we call \(F\) a *finite Borel compression*. The question concerning (iii) in [FKSV26, Problem 4.36] asks for such a compression whenever a compact metrizable action has no invariant Borel probability.

**Dense image.** Every such injection \(F\) has dense image, whether or not \(D\) is a complete section. Consequently, for a finite Borel compression, \(D\) cannot be \(F_\sigma\) and \(F\) cannot be of Baire class one. In fact \(F\) must be discontinuous at every point of some nonempty open set.

The map \(\Phi:X_n\to\mathcal T_n\) in Section 4.1 will suffice for transferring the distance estimates below. For density we need to deal directly with arbitrary open sets in \(\mathcal T_n\). For both spaces we shall prove that for every finite set of group elements the points whose translates by all these elements are covered by \(F\) are dense.

### 11.1. Trees for the arrays

Use the Cayley tree of \(\mathcal I_n\) with edges of color \(c\) joining \(g\) to \(g\sigma_c\). The array \(y\in\mathcal T_n\) gives a bijection
\[
 \mathcal I_n\times\{1,\ldots,n\}\ \longrightarrow\
 \mathcal I_n\times\{1,\ldots,n+1\},\qquad
 (g,i)\longmapsto(gs,j)\quad\text{if } y(g,i)=(s,j).
\]
Draw the arrows of the inverse bijection. At each vertex \(n\) arrows enter and \(n+1\) leave. Loops and parallel arrows are allowed, and arrows can go both ways along an edge. Call an edge *simple* if it carries just one arrow in all, and *unused* if it carries none. For \(X_n\) use the tree itself as in Section 3, with all edges simple.

For arrays record the two directions on each edge separately. Give the arrows in each bundle of one direction distinct indices from \(0,\ldots,n-1\), using the same index at both ends. When decorating a given array we can use zero for a singleton. Include loops as a local bundle. At a vertex assign the \(n+1\) outgoing tags bijectively to the outgoing occurrences and the \(n\) incoming tags to the incoming occurrences, counting loops on both lists. A star records a symbol in \(S_n\) and an index for each tag, with symbol \(1\) for loops. At neighboring stars the index sets of corresponding bundles must agree, and the two loop index sets agree at each vertex. These finite tests suffice. Matching the incidences reconstructs the bijection and its inverse. Conversely any array has such a decoration, since the input tags in the displayed bijection distinguish the members of each bundle. Each array coordinate is read from at most two stars. To complete the next star, copy both bundles on the given edge. In each direction put the indices still unused in that direction on one other color, the same color for both directions. This gives \(n\) incoming and \(n\) outgoing occurrences. Add one more outgoing occurrence of index zero on a third color. Iteration extends the decoration.

**Counting paths.** Write \(x_v\) for the point rooted at an actual vertex \(v\), so \(x_v=v^{-1}y\) in the array model. Write \(H(v)=\mathbf 1_D(x_v)\). Choose the first applicable move in \(S\) at each point, with word lengths bounded by \(R\ge1\). As in Section 3 follow the prescribed word from each vertex. Retracing an edge contributes zero to every signed count below, since both crossings have the same destination. Thus we may use the walk or its simple path. On the Cayley tree the walk may use any edge, including unused edges. There is one start and exactly \(1-H(v)\) ends at \(v\). Indeed equal outputs give equal input types and hence the same word, whose inverse recovers the actual start. Conversely, given any preimage of \(x_v\), reversing its word at \(v\) gives a start of that type.

Take height \(h\) increasing by one on simple arrows and constant across all other edges. Define \(p_t(e)\) as in Section 3, using a reference direction on each edge that is not simple. Thus the score on \(e=u\to v\) counts forward crossings less backward crossings with destination height at most \(h(v)+t\). The scores are bounded Borel integers and satisfy (2), since all contributing starts and ends are within distance \(R\) of \(v\). Put \(p=p_R\). At a vertex \(z\) incident only to simple and unused edges, direct the unused edges away from \(z\). With the common cutoff \(h(z)+t\), ends less starts give
\[
 \sum_{\rm in}p_t-\sum_{\rm out}p_{t-1}-\sum_{\rm unused}p_t
 \ \begin{cases}
 \le 1 & (t<R),\\
 =-H(z) & (t\ge R).
 \end{cases}
\]
The first two sums use simple arrows. With no cutoff, at any vertex the net outward flow of \(p\) is \(H(z)\), counting each tree edge just once regardless of the arrows it carries.

### 11.2. Strategies at the boundary

On a simple edge of color \(c\) play the game of Section 3 with the tail player first. In the array game prescribe on the common edge just the simple arrow with index zero. The decoration above shows that the plays realize every array with this prescribed arrow. Each player completes the stars in the next layer of that half, including the local tag assignments, allowing all legal choices. On an unused edge the second player can copy the first player's layers by reflection across the edge. The resulting reflection preserves colors, tag data and heights, and reverses the edge. It carries the prescribed paths to one another, so \(p_t=0\).

Fix a connected part of either tree with the stars there specified. For arrays we use the argument only at a single central star. Suppose the edges leaving it are simple or unused. On each such edge choose a strategy for the player controlling the exterior half, making this player second on unused edges. These strategies can be played simultaneously, even for an infinite connected part. Indeed, after \(r-1\) rounds on all exterior halves the first \(r\) layers of each opposing half are known. It takes at least one step to enter another exterior half. This gives the history required even by a second player in round \(r\), and all the new moves fill disjoint halves. In \(X_n\) we also use Borel families of such parts. We take fixed exterior strategies by color or, when all boundary arrows point out, by color and a countable-valued Borel vertex label preserved by rerooting. For Borel stars and internal steps this completion is Borel and independent of where the given part is rooted. Each finite history is obtained by the same recursion using only finitely many stars and previous moves.

For each space separately define \(b_t(c)\) and the median \(b_t\) using simple edges as in Section 3. By [Mar75] the tail player can force \(p_t\ge b_t(c)\) and the head player can force \(p_t\le b_t(c)\). At a vertex choose \(n\) incoming colors with \(b_t(c)\ge b_t\) and then \(n+1\) other outgoing colors with \(b_{t-1}(c)\le b_{t-1}\). Each list has at least \(d\) candidates. For arrays leave every other edge unused and assign the central tags in color order separately for each direction. Play the exterior strategies, including reflection on unused edges. The preceding count gives
\[
                   n b_t\le (n+1)b_{t-1}+\mathbf 1_{\{t<R\}}.
\]
Starting with \(b_t=0\) below \(-R\), integrality and \(n\ge2\) give \(b_t\le0\) by induction. Since \(b_{R+1}=b_R\), the same inequality at \(R+1\) gives \(b_R\ge0\).

In fact \(b_R(c)=0\) for every color. If one value were positive, include it in the incoming list with all incoming values nonnegative and outgoing values nonpositive. If one were negative, choose the outgoing list first and include it there. Both choices are possible by the same count. Either would give strictly positive net inward flow, contradicting \(-H(z)\le0\). Thus at each simple boundary edge the exterior player can force nonnegative net flow into the given part. Call these strategies *neutral*.

### 11.3. Covering the root of any prescribed ball

In \(X_n\) take any prescribed legal ball. Enlarge it if needed to contain the endpoints of all words from a prescribed finite list, and complete the stars on its boundary. All edges leaving the prescribed part are simple. Apply the exterior strategies. As in Section 8.3, combine them from the boundary inwards. Indeed a prescribed finite half with one edge toward the center forces nonnegative flow toward the center, and at equality all its prescribed vertices are covered. For the empty half this is neutrality. For the induction step attach the prescribed star and the strategies of the smaller halves. Since the divergence at the star is \(H\ge0\), the flow on the edge toward the center is at least the sum of the nonnegative flows from the other halves. Equality to zero forces \(H=0\) at the star and equality for each smaller half. At the center \(z\), therefore,
\[
                         0\le-H(z)\le0.
\]
Thus all incoming contributions vanish. In particular the root and all the requested translates are covered. This proves the stronger density assertion on \(X_n\).

**Realizing a finite array window.** Take \(y\) in any nonempty cylinder of \(\mathcal T_n\) and choose a finite ball \(E\) about \(1\) in the Cayley tree containing its prescribed coordinates. We construct another Borel action of \(\mathcal I_n\) on \(X_n\), denoted by \(\ast\), whose generators use finitely many moves of the original action. It will have an equivariant Borel map \(\Psi\) to \(\mathcal T_n\) agreeing with \(y\) on \(E\) throughout a nonempty open set. The action and the map may depend on the window.

In the displayed bijection of Section 11.1 keep all assignments with source or target vertex in \(E\), including their tags. Let \(V\) consist of \(E\) and all vertices involved. Choose group elements \(s_g\), \(g\in V\), for which the translates \(s_g U\) of one nonempty open set \(U\subseteq X_n\) are disjoint. Indeed every original orbit is infinite, since the bijection of Section 3.1 restricts to it. Choose distinct translates of a point and then shrink its neighborhood. For \(x\in U\) realize each kept assignment \((g,i)\mapsto(h,j)\) by
\[
                     (s_g x,i)\longmapsto(s_h x,j).
\]
Different choices of assignment and \(x\) give distinct source slots and distinct target slots.

Begin with a Borel bijection \(nX_n\to(n+1)X_n\) using finitely many moves, obtained from the packing of Section 3.1 by Section 2.1. Choose one additional translate of \(U\) per assignment, with a fixed target tag. These additional translates can be made mutually disjoint and disjoint from both the old and desired targets by the same infinite-orbit argument, since only finitely many old moves occur. Shrink \(U\) once for all. Exchange each old target with the additional slot indexed by the same assignment and \(x\), then each additional slot with the corresponding desired target. Each round is a permutation of the target space, Borel with finitely many original moves, fixing everything outside the indicated pairs. This works even when old and desired targets overlap. The resulting bijection realizes all the assignments.

Let \(W=\bigcup_{g\in E}s_g U\). Every occurrence of the new bijection incident to \(W\) has been prescribed, since we kept all incoming and outgoing slots there. Keep its symbol from \(y\). For each generator \(\sigma_c\) interchange \(s_g x\) and \(s_{g\sigma_c}x\) on every prescribed edge of that color and also whenever both indices belong to \(E\), even on an unused edge. These are consistent partial involutions, since the distinct translates are disjoint and the Cayley tree has one neighbor of each color. The identity symbol leaves each point fixed.

Color all remaining occurrences, distinguishing parallel occurrences. Each meets at most \(4n\) others, since there are only \(2n+1\) incidences per vertex. Apply the greedy procedure of Section 4.2 using \(4n+1\) colors and avoiding the colors of all incident prescribed occurrences. All incidence tests are Borel using the bijection and its inverse. No new occurrence touches \(W\). Outside \(W\) every already prescribed nontrivial interchange is accounted for by a prescribed occurrence. Thus the new colored edges extend the involutions without conflict, fixing all remaining points and treating a newly colored loop as a fixed point of its color. Each generator uses finitely many original moves, as does its inverse.

These involutions define \(\ast\). Recording the symbols and output tags of the bijection as in Section 4.1 gives \(\Psi\). For \(g\in E\) and \(x\in U\), following a shortest path from \(1\) to \(g\) shows that \(g^{-1}\ast(s_1x)=s_gx\). Thus \(\Psi(s_1x)\) agrees with \(y\) on \(E\), as claimed.

**Transferring density.** Lift \(F\) along \(\Psi\) as in Section 4.1. This gives a Borel self-injection on \(X_n\) using finitely many original moves. Each of the finitely many requested translates under \(\ast\) also uses finitely many original moves. By simultaneous density on \(X_n\), some point in \(s_1U\) has all those original translates covered by the lifted injection. Its image under \(\Psi\) belongs to the cylinder and has all requested translates covered by \(F\). This proves the assertion on \(\mathcal T_n\).

**Regularity of a compression.** If \(D\) is a complete section, its countably many translates cover \(Y\), so \(D\) is nonmeager. Every dense \(G_\delta\) contains an entire orbit, by intersecting all its translates. Hence the dense image cannot be \(G_\delta\), so \(D\) cannot be \(F_\sigma\). Now
\[
           D=\bigcap_{g\in S}\{y:F(g^{-1}y)\ne y\}.
\]
In particular \(D\) is Borel. For a Baire class one map each equality \(F(g^{-1}y)=y\) defines a \(G_\delta\) set. Indeed, for each positive rational distance there must be arbitrarily late continuous approximations at \(g^{-1}y\) within that distance of \(y\), and this condition suffices by convergence. The finite intersection defining \(D\) would then be \(F_\sigma\).

For each \(y\in D\), at least one \(g^{-1}y\) with \(g\in S\) is a point of discontinuity. Otherwise all the inequalities persist near \(y\), contrary to density. Thus the discontinuity set meets every orbit. The continuity set is \(G_\delta\), so it cannot be dense. This gives a nonempty open set of discontinuity. \(\square\)

## 12. Distances to the omitted set

Give each orbit the graph distance for the generators \(\sigma_c\). For a complete section \(A\), let \(d_A(x)\) be the shortest length of a word moving \(x\) into \(A\). In \(X_n\), \(d_A(x_v)\) is the tree distance from \(v\) to the nearest vertex whose rooted type belongs to \(A\). Every word lifts to a walk and every tree path reads as a word, even if different vertices have the same rooted type.

**Theorem 2 (distance to omissions).** Let \(F\) be a finite Borel compression of \(Y=X_n\) or \(\mathcal T_n\), with omitted set \(D\). There are \(x_*\in Y\) and an integer \(C\) such that for every sequence of nonnegative integers \(a_0,a_1,\ldots\) with
\[
             a_0=0,\qquad |a_{j+1}-a_j|\le1,
\]
there is a walk \(x_0=x_*,x_1,\ldots\), each step given by one generator, with
\[
                    a_j+1\le d_D(x_j)\le a_j+C
                    \qquad(j\ge0).
\]
In \(X_n\) the walks lift to simple rays following arrows backwards in one tree. We do not require distinct vertices to give distinct points of \(Y\).

### 12.1. A bound in the edge games

Work first on \(X_n\) with the paths and scores of Section 11. For every Borel complete section \(A\) there is an integer \(K_A\ge0\) with the following property. For each color and either endpoint \(u\) of a simple edge the player on the side of \(u\) can force positive net flow from that half into the other, or zero net flow with \(d_A(x_u)\le K_A\).

Indeed, suppose for some color and role no such bound works. For every \(k\), determinacy gives the opponent a strategy forcing nonnegative flow toward the half at \(u\), with \(d_A(x_u)>k\) at equality. The distance test uses finitely many words and is Borel.

Prescribe a simple path \(v_0\to v_1\to\cdots\) using two alternating colors different from the tested one. Extend the alternation by one arrow entering \(v_0\). At \(v_j\) prescribe a side edge of the tested color with \(v_j\) in the role of \(u\). There is room for either role since \(n\ge2\). Complete these stars and play the opponent's strategy for \(k=2j\) on the tested edge, with neutral strategies on the other exterior edges. Let \(p_j\) be the flow along the path arrow entering \(v_j\), and \(s_j\ge0\) the inward flow on the tested edge there. All other side flows are nonnegative inward. Since \(H(v_j)\ge0\),
\[
                          p_{j+1}\ge p_j+s_j .
\]
The bounded nondecreasing integers \(p_j\) are eventually constant. Thus \(s_j=0\) for all large \(j\), giving \(d_A(x_{v_j})>2j\). But \(d_A(x_{v_j})\le d_A(x_{v_0})+j\), a contradiction. Take the maximum over the finitely many colors and roles to obtain \(K_A\).

### 12.2. One tree for all the walks

We construct a connected part of a tree, called the interior, and use a probability on its rootings to obtain a single completion in which every interior vertex is covered. For now the injection need only have finitely many moves.

Give each interior vertex a type \(w\), a finite binary word. Every vertex of type \(w\) receives \(m_i\) arrows from vertices of type \(wi\), where \(m_0=1,\ m_1=n-1\). At nonempty type \(w\), let \(b(w)\) outgoing arrows go to vertices of the parent type, obtained by deleting the last letter of \(w\). Put \(b(\varnothing)=0\). Reserve all remaining outgoing positions for exterior branches. Independently at every word \(w\) allow \(b(w0)=n\) or \(n+1\), and set \(b(w1)=n+1\). We will use two particular choices. The first has \(b(w)=n+1\) at every nonempty word. For the second give the types labels
\[
 L(\varnothing)=0,\qquad
 L(w0)=\max\{0,L(w)-1\},\qquad L(w1)=L(w)+1 .
\]
At nonempty \(w\) take \(b(w)=n\) if \(L(w)=0\), and \(b(w)=n+1\) otherwise. For every allowed assignment each internal connection has positive multiplicity at both ends. The typed uncolored interior is then determined up to rooted isomorphism by the root type. At each new vertex, remove the arrival slot from the prescribed lists and continue with the remaining slots. Following internal outgoing arrows from a nonempty type leads in finitely many steps to the empty type.

**Coloring the slots.** Take \(c\) to be the first color and identify the remaining \(4n\) colors in order with the residues modulo \(4n\). For each word \(w\) and each offset \(o\) modulo \(4n\) make a star. Use successive residues starting at \(o\) for the \(n\) inputs, first the one of kind zero and then the \(n-1\) of kind one. Continue with the \(b(w)\) internal outputs. If there are reserved positions give one of them color \(c\). At the empty word fill the other \(n\) reserved positions by continuing the sequence of residues. All the required colors are distinct, since at most \(2n+1\) residues are used.

For each pair \((w,o)\) take a separate half-open interval \([0,W(w))\), where
\[
                  W(\varnothing)=1,\qquad
                  W(wi)=W(w)\frac{m_i}{b(wi)} .
\]
The sum of these lengths is finite, since
\[
        \frac{W(w0)+W(w1)}{W(w)}
        \le \frac1n+\frac{n-1}{n+1}
        =1-\frac{n-1}{n(n+1)}<1 .
\]
Call a point of this disjoint union a state and normalize length to a probability. Thus the root word has probability proportional to \(W(w)\) and, given the word, the offset is uniform.

**Matching the intervals.** Fix a color other than \(c\), a word \(w\) and a bit \(i\). As the offset varies, each input slot of kind \(i\) at \(w\) receives this color exactly once. Each internal output slot at \(wi\) receives it exactly once as well. Concatenate the \(m_i\) corresponding intervals at \(w\) in slot order. Do the same with the \(b(wi)\) intervals at \(wi\). Their lengths agree by
\[
                         m_i W(w)=b(wi)W(wi).
\]
Exchange points with equal coordinates in the two concatenations. For a fixed color these exchanges over all \(w,i\) are disjoint, since at any state at most one slot has this color. Fix all remaining states. The resulting involution preserves the probability, being a translation between intervals on each of countably many half-open pieces. For \(c\) take the identity.

From a root state make an actual interior tree by following the internal slots to the states specified by the exchanges, always adding a fresh vertex except for the edge just traversed. Reversal gives the previous state and the opposite role on that edge. A state reached twice can represent two different physical vertices. The stars on any fixed finite ball are Borel functions of the root state. Replacing the root state by its neighbor along an internal color gives exactly the rerooted interior, since every subsequent nonbacktracking color path reads the same states.

### 12.3. Balance at the root

For any bounded Borel quantity on a distinguished directed internal edge, the expected sum on the incoming edges at the root equals the expected sum on its outgoing internal edges. Indeed, for each color its involution exchanges the states with that incoming color and those with that internal outgoing color, preserving the edge with its direction and the probability. Extend each test by zero off the directed internal edges of that color. Integration gives the same expectation for the incoming and outgoing tests. Sum over colors. This identity still holds after any Borel completion independent of the choice of root.

Use the same exterior strategy at every reserved position of a given color, forcing \(p\le0\) there. For a compression use the preceding game bound with \(A=D\), so that at equality the exterior endpoint is within \(K_D\) of an omitted vertex. Otherwise use neutral strategies. The simultaneous play of Section 11.2 gives the required Borel completion. At an interior vertex \(z\),
\[
 H(z)=\sum_{\rm internal\ out}p-\sum_{\rm in}p
                             +\sum_{\rm reserved}p .
\]
At the root the first two terms cancel in expectation. The left side is nonnegative and every reserved term is nonpositive. Therefore the root is covered and every reserved flow there is zero almost surely.

This holds simultaneously at every interior vertex. Indeed, for a null set of root states its inverse image under each color involution is null. Take the union over all finite words in these involutions. Outside this null set the conclusion holds at every vertex reached by an internal path. Choose such a state and follow internal outgoing arrows until its word is empty. The same conclusion holds throughout the interior after this change of root.

In particular, taking \(b(w)=n+1\) at all nonempty types gives an infinite covered region for **every** finite-piece Borel self-injection of \(X_n\). With height zero at empty type the interior has height \(-|w|\) at type \(w\), and only vertices of height zero have edges leaving it. These all go to height one. Thus the region is a component of the subgraph of height at most zero. From the empty type follow incoming arrows backwards indefinitely. At depth \(j\) a ball of radius \(j\) stays in this component, so all its rooted types are covered. The centers have distinct types. Indeed, color \(c\) distinguishes the empty type from all positive depths. If two vertices at different depths had the same rooted type, follow the same outgoing arrows from both until the shallower one reaches depth zero. This is impossible, since all outputs at positive depth are internal and lead one level up.

### 12.4. Realizing the distances

Now suppose \(D\) is a complete section and set \(K=K_D\). Use the second choice of multiplicities and labels \(L\) of Section 12.2. A vertex has a reserved edge exactly at label zero. Use the interval construction with these multiplicities and fix one realization with the almost sure properties just proved. At every interior vertex \(z\) of type \(w\) we have
\[
                    L(w)+1\le d_D(x_z)\le L(w)+1+K .
\]
Indeed the labels change by at most one across each internal edge. Reaching an omitted vertex requires reaching label zero and then leaving the interior. Conversely by appending zeros one can reach label zero in \(L(w)\) steps. Cross a reserved edge there. Its flow is zero, so its exterior endpoint is within \(K\) of an omitted vertex.

Fix a vertex of empty type and let \(x_*\) be its rooted point. For a prescribed sequence \(a_j\), take the least integer \(s_j\ge a_j\) congruent to \(j\) modulo two. We have \(s_0=0\) and \(a_j\le s_j\le a_j+1\). Consecutive terms have opposite parity and differ by at most two, hence by exactly one. Follow an incoming arrow backwards to type \(w1\) for an increase and \(w0\) for a decrease. Both are always available. This gives a simple ray with successive labels \(s_j\), proving the bounds with \(C=K+2\). Only the choice of the ray depends on the sequence.

**Transfer to arrays.** Suppose \(F(y)=g(y)y\) compresses \(\mathcal T_n\) with the move chosen from a finite list. For \(\Phi\) from Section 4.1 set
\[
                           F'(x)=g(\Phi(x))x .
\]
Equal outputs have equal projections, so their projected inputs agree by injectivity of \(F\). Canceling the common move proves injectivity of \(F'\). Its omitted set is \(\Phi^{-1}D\). Indeed \(\Phi F'=F\Phi\), and if \(F(y)=\Phi(x)\), then \(g(y)^{-1}x\) projects to \(y\) and maps to \(x\). By equivariance a word takes \(x\) into \(\Phi^{-1}D\) exactly when it takes \(\Phi(x)\) into \(D\). Thus completeness and distances transfer exactly. Project the walks just constructed to obtain the distance theorem on \(\mathcal T_n\). \(\square\)

### 12.5. A binary test on one orbit

Taking \(a_j=0\) or \(a_j=j\) gives walks from the same point staying within bounded distance of \(D\) or escaping at speed one. More generally put \(B=C+1\). For each successive bit of an arbitrary binary sequence use a block of \(2B\) steps, starting at zero. Keep the sequence \(a_j\) at zero for a zero bit. For a one bit increase by one for \(B\) steps and then decrease by one for \(B\) steps. At the block midpoints the test \(d_D(x)>C\) recovers all the bits exactly.

Even the finite strings can be read backwards by one fixed continuous map moving points within their orbits. On \(X_n\) follow the outgoing edge of least color other than \(c\). At every nonempty interior type this goes to the parent type, since the only possible reserved edge there has color \(c\). Thus, from the endpoint after \(2Bm\) steps, test after \(B,3B,\ldots,(2m-1)B\) iterations of this map. The parent types retrace the original word prefixes even if the actual vertices differ. The distance bounds hold at every vertex of each type, so the tests give the first \(m\) bits in reverse order.

On \(\mathcal T_n\) use the least color other than \(c\) carrying an outgoing arrow of the inverse bijection, staying put if there is none. These are clopen tests on the star. On \(\Phi(X_n)\) the outgoing colors are exactly those in the original tree by the rank rule of Section 3, so the map intertwines with the one just used on \(X_n\). In either space there are consequently at least \(2^m\) distinct points in this one orbit within \(2Bm\) steps of \(x_*\), distinguished by their finite records.

All these restrictions are necessary for a finite Borel compression. The covering conclusion concerns the interior. At a reserved edge of flow zero we have a bound on the distance from the exterior endpoint to the omitted set.

## 13. Growth and the exceptional set

### 13.1. Cutoffs and colors

For either space and every injection as in Section 11 all the medians \(b_t\) are zero. At any height there is at most one color of value \(1\), at most one of value \(-1\), and all other values are zero. If \(b_t(c)=1\) and \(b_{t-1}(c')=-1\), then \(c=c'\). Positive values can occur only for \(0\le t<R\), negative ones only for \(-1\le t<R-1\).

In fact, at \(t<0\) the cutoff excludes every path ending at the center. Thus the upper bound for the net inward count is \(\varepsilon_t=\mathbf 1_{\{0\le t<R\}}\). Section 11 gives \(b_t\le0\) and \(b_R=0\). Working backwards from \(R\), the inequality \(n b_t\le(n+1)b_{t-1}+\varepsilon_t\) and integrality give \(b_{t-1}\ge0\) whenever \(b_t=0\). Above \(R\) the scores are unchanged.

Choose the incoming colors first, taking up to two positive values at \(t\) and completing the list with nonnegative ones. At least \(2n+1\) choices have nonpositive value at \(t-1\), so there are enough left for the outgoing list. Play the exterior strategies. The sum of the chosen positive values is at most \(\varepsilon_t\). Choosing the outgoing list first proves the same bound for the absolute values of up to two negative entries at \(t-1\). These are the asserted ranges and multiplicities. If the two exceptional signs occur at \(t,t-1\) on distinct colors, assign those colors to the respective lists and fill out both lists as before, avoiding at most one wrong sign per list. This forces an inward count of at least two. The negative value actually occurs for the involution \(\sigma_1\) on \(X_n\). On an edge of color \(1\) only the backwards crossing survives at cutoff \(-1\).

**Other Borel bounds.** On \(X_n\) the game bound of Section 12 holds with \(d_A\) replaced by any Borel function \(\psi:X_n\to\mathbb N\) such that \(\psi(x_v)\le f(\psi(x_u))\) on each arrow \(u\to v\), for one function \(f:\mathbb N\to\mathbb N\). Take \(h(m)=\max_{i\le m}f(i)\). In the proof use \(k_j=h^{\,j}(j)\) in place of \(2j\), with the exponent denoting iteration. Eventual zero flow on the tested side edge would force \(\psi(x_{v_j})>k_j\), whereas the arrow bound gives \(\psi(x_{v_j})\le k_j\) as soon as \(j\ge\psi(x_{v_0})\).

**Category and growth on an orbit.** On either space write \(B_r(x)\) for the orbit ball. For every finite \(r\) the set of \(x\) with \(B_r(x)\cap D=\varnothing\) is dense. Apply simultaneous density in Section 11 to all words of length at most \(r\). If \(D\) meets every orbit, its Baire property and nonmeagerness give a nonempty clopen set on which it is comeager. The image of the injection is dense and meager there.

### 13.2. Growth of a complete section

**Proposition 3.** Let \(A\) be any Borel complete section of \(X_n\) or \(\mathcal T_n\). Put \(q=2n\). For every positive summable sequence \((w_r)_{r\ge1}\) there is a point \(x_*\) such that, for some \(c>0\),
\[
    |B_r(x_*)\cap A|\ge c\,w_r q^r\quad(r\text{ sufficiently large}),\qquad
    \lim_{r\to\infty}|B_r(x_*)\cap A|^{1/r}=q.
\]
If \(A=D\) for a compression, we can take the same point for the distance theorem. In particular the full growth rate is compatible with the existence in that orbit of balls of arbitrarily large radii missing \(D\).

Work first on \(X_n\). Use the compression when \(A=D\), and otherwise use the identity as the injection. Take \(K=K_A\) in the boundary games of Section 12. Use the interior, labels and weights of the distance proof. At every interior vertex of type \(0^j\), \(j\) positive and odd, insert a finite piece in its reserved branch, starting at the exterior neighbor \(z\). We specify full stars at the vertices of the piece. On its outer boundary and at all unchanged reserved edges use the exterior strategies for \(A\).

Viewed from the interior, the prescribed piece with its outer strategies gives a single exterior strategy at the reserved edge. In round \(s\), the new layer of the piece is fixed wherever its stars have been prescribed. At each outer edge the opposing layers required in that round are determined by the interior history already supplied and earlier exterior layers, just as in Section 11.2. Thus these rules work for every legal opposing play. Their dependence on the word causes no measurability issue since there are countably many words.

The reserved flow \(p_{\mathrm{res}}\) into such a piece is still nonpositive. As in Section 11.3, work back toward the interior from the outer boundary of the piece, using nonnegative divergence at each star. Flow toward the interior is nonnegative, and equality forces equality for every branch farther out. At \(p_{\mathrm{res}}=0\) the exterior endpoints on the outer boundary are therefore within \(K\) steps of \(A\). The rules use just the interior word and color, so the interval balance of Section 12.3 applies unchanged. Choose a realization with a root of empty type in which every reserved flow vanishes and every interior vertex is covered.

In the compression case the walks of Theorem 2 from this root retain the same bound \(C=K+2\). Their first step goes to type \(1\), since \(s_1=1\). Thereafter all their words begin with \(1\), even after appending zeros to reach label zero for the upper bound. Thus the ordinary reserved edge is still available there and at the empty root. The lower bound uses only that leaving the interior requires reaching label zero. Taking \(a_j=j\) gives balls of radius \(j\) missing \(D\) on this same orbit.

Here are the pieces. At \(z\) exclude the arriving color and divide the remaining \(4n\) colors into two palettes of size \(q\) in order. Give the \(q\) child edges at each specified vertex one entire palette, alternating with depth, starting at depth zero at \(z\). In color order direct the first \(n-1\) child edges inward if the parent edge points in, and the first \(n\) inward if it points out. Direct the rest outward. Distinct specified vertices at one depth in this piece have distinct rooted types. An isomorphism would preserve the unique incident color outside the child palette and hence the step toward the parent. Repeating back to \(z\) would give identical color words from \(z\).

Increase \(w_r\) by \((r+1)^{-2}\). For successive odd \(j\) choose strictly increasing integers \(N_j\) with \(N_j\ge 2j+K+2\) and \(\sum_{r\ge N_j}w_r\le q^{-j-2}\). In the piece for \(j\) use the finite interval \(N_j\le r<N_{j+2}\) and put
\[
       d_r=\lceil\log_q(1/w_r)\rceil-j,\qquad l_r=r-j-K-2 .
\]
Choose words of lengths \(d_r\) in the \(q\) child positions, none a prefix of another. Indeed \(w_r\le q^{-j-2}\) gives \(d_r\ge2\), and \(\sum_r q^{-d_r}\le q^j\sum_r w_r\le q^{-2}\) on this interval. In increasing order of lengths each previous word of length \(e\) excludes a fraction \(q^{-e}\) of the choices. Thus an available word exists at each choice. Fix these finitely many words separately for each interval. For each \(r\) with \(l_r\ge d_r\) prescribe the path from \(z\) to its word and the entire subtree below that word through depth \(l_r\) from \(z\). Include \(z\) in any case. For all sufficiently large \(r\) we have \((r+1)^2<q^{r-K-2}\). Since \(w_r\ge(r+1)^{-2}\), this gives \(d_r+j\le r-K-2\) as required.

From the empty root follow the \(j\) zero choices. One more step reaches the reserved neighbor \(z\), giving a walk of length \(j+1\) even if the orbit distance is shorter. The \(q^{l_r-d_r}\) specified terminal vertices for \(r\) have all their child edges on the outer boundary by the prefix condition. Their types are distinct and within \(K+1\) steps of \(A\). Thus the points of \(A\) so reached lie within \(j+1+l_r+K+1=r\) steps of the root. Each accounts for at most \((4n+2)^{K+1}\) terminal types by reversing words padded with the identity. Since \(q^{l_r-d_r}\ge w_r q^{r-K-3}\), this proves the estimate. The added polynomial term gives the lower exponential rate. In the actual tree each layer of positive depth \(j\) has at most \(2q^j\) vertices. The first has \(q+1\) and each subsequent layer has at most \(q\) successors per vertex of the preceding layer. By induction there are at most \(4q^r\) vertices within \(r\) steps. This bounds the number of rooted types there and gives the upper rate.

For arrays use the inverse image of \(A\) under \(\Phi\), pulling the injection back as in Section 12. The map is injective since the array and its inverse give both lists of colors at every rerooting and hence recover the entire colored directed tree. It identifies each orbit with the full orbit of its image, preserving word distances. This gives both assertions. \(\square\)

### 13.3. One step on a comeager set

For \(Y=X_n\) or \(\mathcal T_n\), \(n\ge2\), call a compression of *radius at most \(r\)* one whose moves have word length at most \(r\). We allow the identity.

**Proposition 4.** There is an invariant comeager \(G_\delta\) set \(C\subseteq Y\) on which two copies of \(C\) can be mapped bijectively onto \(C\) by single generators on finitely many relatively clopen pieces. The complement \(M=Y\setminus C\) is a dense meager \(F_\sigma\) set. For every \(r\ge1\), \(Y\) has a finite Borel compression of radius at most \(r\) if and only if \(M\) does.

**Proof.** Join each point to its distinct neighbors under the generators, omitting loops. We first find an invariant comeager \(G_\delta\) set \(Z\) on which the components are regular trees of degree \(q\), where \(q=2n+1\) for \(X_n\) and \(q=4n+1\) for \(\mathcal T_n\).

In \(X_n\) take trees in which different vertices give different rooted types. For each nonempty reduced color path \(w\) from the root, the condition that it exists and its endpoint gives the original rooted type is closed. It has empty interior. Indeed, in a tree with this coincidence extend \(w\) without reversal by a continuation \(v\) of length \(r\), where the stars through radius \(r\) are to be kept. The star reached after \(w\) and then \(v\) agrees with the star reached by \(v\) alone from the root. The former is at depth \(|w|+r\). Change one of its colors other than the arriving color to a fresh color, retaining directions, and extend outwards as in Section 3. All strictly shorter observations are unchanged, including the one along \(v\) alone. This breaks the coincidence. Exclude these closed sets and their translates by all group elements. This rules out a return at any root. Indeed, from either of two vertices with the same rooted type the path to the other would be such a return. We thus obtain the required \(Z\), since rerooting now identifies each tree with its orbit graph.

For arrays take the free part. Fix \(g\ne1\) and any array \(y\) in a prescribed nonempty cylinder. If \(gy=y\), choose a site \(u\) outside the window and exchange two input tags at \(u\), possible since \(n\ge2\). This permutes the domain of the bijection in Section 11.1 and preserves legality. Its two outputs differ by injectivity, so the array changes at \(u\) and nowhere else. Since \(g^{-1}u\ne u\), the new array does not have period \(g\). Thus every nonidentity element has nowhere dense fixed set, and on the free part each orbit graph is the Cayley tree.

For a finite \(A\subseteq Z\) let \(N(A)\) be its set of neighbors. We claim
\[
                         |N(A)|\ge(q-1)|A|.
\]
Count ordered adjacencies from \(A\) to \(B=N(A)\) and from \(B\) to \(A\). Each ordered edge in the union is counted at most once, except for edges in the intersection, which may be counted twice. The two induced forests give
\[
                    2q|A|\le 2|A\cup B|+2|A\cap B|=2|A|+2|B|.
\]
Now take two copies on the left and one on the right, still using adjacency. A finite set on the left projects to a set of at least half its size. A finite set on the right has its neighbors in both left copies. Since \(q\ge5\), on either side every finite set has at least twice its size in neighbors.

**Matching off a meager set.** This is a locally finite Borel bipartite graph on a Polish space. By [MU16, Theorem 1.3] it has a Borel perfect matching on a comeager invariant Borel set. We give the needed case directly. Write \(W\) for the disjoint union of the three copies of \(Z\). For each left copy and each generator, exchange the points of that copy with their distinct neighbors under this generator on the right, fixing all other points. These are finitely many continuous involutions. On the regular part of \(X_n\) a generator moves precisely where its color is present, a clopen test. On the free part of \(\mathcal T_n\) every generator moves. The nontrivial exchanges give exactly the edges of the bipartite graph.

Visit a countable basis of \(W\) in order. At the start of stage \(j\) the unmatched set \(U\) will be clopen. Write \(N_U(A)=N(A)\cap U\) for the neighbors of \(A\) still in \(U\), now using adjacency on \(W\). Maintain Hall's inequality \(|A|\le |N_U(A)|\) for every finite \(A\subseteq U\). Call a nonempty finite set a cluster if it is connected by pairs sharing a neighbor in the original graph on \(W\). Its points lie on one side. For clusters \(A\subseteq U\) require also
\[
                         (1+2^{-j})|A|\le |N_U(A)|+j .
\]
At \(j=0\) take \(U=W\). Both conditions hold by expansion, adding the bounds on the two sides whose neighbor sets are disjoint.

If the next basic open set misses \(U\), do nothing. Otherwise put \(k=2^{j+1}(j+1)\). In the intersection with \(U\) choose a nonempty clopen set \(S\) whose distinct points are more than \(4k+6\) graph steps apart. Also require that all equalities between words of length at most \(2k+3\) in the involutions, and all tests for their values to belong to \(U\), agree throughout \(S\). To do this, shrink successively through nonempty open sets. Each of the finitely many tests is closed, so it or its complement contains a nonempty open subset of the current set. For separation, for each word of length at most \(4k+6\) either it fixes every point of the current open set or a smaller nonempty open subset is disjoint from its image. Finally take a nonempty clopen subset.

Hall's inequalities on \(U\) give an ordinary perfect matching there. Indeed, take two copies of \(U\). Finite Hall and compactness of the product of finite neighbor sets give an injection along edges from each copy into the other. The Schröder–Bernstein construction gives a bijection between the copies using only these edges. On \(U\) take this bijection on one side of the original bipartition and its inverse on the other. This is a matching since each edge switches sides. Choose \(x\in S\) and an involution \(\tau\) matching \(x\) to its partner. Removing this one pair preserves Hall, since the remaining matching is perfect on the remaining vertices. The same exchange matches every \(z\in S\) to a distinct neighbor in \(U\) by the common tests. These pairs are disjoint by separation. Match them and let \(U'=U\setminus(S\cup\tau S)\).

To check the next inequalities, let \(A\subseteq U'\) be a cluster, \(a=|A|\), and let \(m=|N_U(A)\setminus N_{U'}(A)|\). Each lost neighbor comes from a different pair, since all neighbors lie on the same side. From one lost neighbor, start with an adjacent member of \(A\) and add members one at a time sharing a neighbor with the part already reached. Connectivity allows this up to \(\min(k,a)\) members, all within \(2k+1\) steps of the lost neighbor. These groups for distinct losses are disjoint, since their centers in \(S\) are more than \(4k+6\) apart. Thus \(m\le1\) or \(km\le a\). In particular \(m\le1+2^{-(j+1)}a\). The old quantitative bound gives
\[
                  (1+2^{-(j+1)})a\le |N_{U'}(A)|+j+1 .
\]
This implies Hall if \(a\ge k\).

For \(a<k\) at most one neighbor was lost. If one was lost, the whole cluster lies within \(2k+2\) steps of the corresponding center \(z\in S\). Hall for this cluster after removing the single pair at \(z\) is a test on this ball and its one-step enlargement. Indeed describe its vertices by words from \(z\), and all their neighbors by one further letter, omitting fixed steps. Equalities and membership in \(U\), including which points are the removed pair, are the same at \(x\). Hall therefore follows from deletion of the matched pair at \(x\). No other deleted pair affects the neighbor count. If no neighbor was lost the old Hall inequality suffices. For an arbitrary finite set add the inequalities for its clusters, whose neighbor sets are disjoint. This completes the induction.

The matched pairs now have dense open domain in \(W\), since every nonempty basic open set meets a matched pair. Their graph is Borel as the union of the graphs on the successive clopen pieces. On each left copy choose a generator for each matching edge by a fixed order, a Borel choice. For each generator take an open set agreeing with its domain up to a meager set. The agreement sets and the matched domains of all three copies are comeager in \(Z\). Take a dense \(G_\delta\) in their intersection and intersect all its group translates to obtain \(C\). It is invariant and comeager \(G_\delta\) in \(Y\), since \(Z\) itself is dense \(G_\delta\) and the group is countable and acts by homeomorphisms. Invariance keeps both endpoints of every matching edge over \(C\) together. The generator sets on each left copy form a finite relatively open partition of \(C\), so they are relatively clopen.

Use the matching on the first copy and the identity on \(M\) to get a Borel injection on \(Y\). Its omitted set \(D\) is the image of the second copy. This is relatively clopen in \(C\), since both images are finite unions of translates of relatively clopen sets. Write \(D=V\cap C\) with \(V\) open in \(Y\). Every point of \(C\) has a neighbor in \(D\). By Section 11 the injection has dense image, so \(M\cap V\) is dense in \(V\). The invariant closed set \(\overline M\) therefore contains \(D\), hence \(C\), and is all of \(Y\). Since \(C\) is nonempty and comeager, the set \(D=V\cap C\) is a nonmeager \(G_\delta\) set with empty interior. Thus it cannot be \(F_\sigma\).

Any compression of \(Y\) restricts to one of the invariant set \(M\). Conversely, combine a compression of \(M\) with the matching on the first copy of \(C\). The latter omits a neighbor of every point of \(C\), so the combined map has the required radius and omits a complete section. \(\square\)

**Rays in \(X_n\).** A compression of radius at most one on \(X_n\) is equivalent to a Borel choice in each tree of a nonempty family of pairwise vertex-disjoint infinite simple rays. Here the rays are directed from their initial vertices and may traverse the original arrows in either direction. The choice must be preserved by isomorphisms and independent of the root. Borel means that for each color the test that the edge of that color leads from the root to its successor on a chosen ray is Borel.

Indeed, from each omitted rooted type follow its forward iterates. Injectivity and the absence of a predecessor at the start make these sequences disjoint and simple. On them choose the color giving each step, and choose no color elsewhere. Membership at index \(j\) is tested by having a predecessor of length \(j\) and none of length \(j+1\), with length zero always allowed. These tests are Borel by finite backward search. Lift the chosen colors to the actual vertices. Each used vertex has a successor and at most one used predecessor, since the predecessor type determines its color and this color determines the actual neighbor. The indices increase by one at each step. Each positive index has an actual predecessor, obtained by reversing the corresponding step on types. Thus these choices give disjoint simple rays, with at least one initial vertex in each tree by completeness. Rerooting preserves every decision.

Conversely, at a used rooted type the successor has a well-defined color and is used. At most one color can lead into a given vertex from a used predecessor, by disjointness. Every used vertex is reached in finitely many steps from an initial vertex, and every tree has at least one initial vertex. These are exactly the used vertices with no such incoming color. Send each vertex on a ray to its successor and fix all others. This is injective on the actual vertices and omits exactly the initial vertices. At a used image type the unique incoming color recovers the preimage type, and an unused image type is its own only preimage. Thus the induced map on rooted types is injective as well. It is Borel by the color tests. The initial types form a complete section, as required.

Theorem C, proved below, excludes this family on the whole space even when the rays may use arrows in either direction.

## 14. Forcing successive meetings on a tree

Suppose \(F\) is a Borel compression of \(X_n\) for some \(n\ge2\), with a Borel choice of words of length at most \(R\). Write \(D=X_n\setminus F(X_n)\). We shall choose one outgoing arrow at each rooted type. Our aim is to find a path along which all the incoming arrows at each successive meeting have been chosen. To count the meetings we shall also need a probability law on such paths.

**The walks on an actual tree.** At each vertex \(v\) follow the word assigned to its rooted type \(x_v\), as in Section 3.2. There is one start at \(v\). There is one end if \(x_v\) is covered and none otherwise. Indeed, at a covered vertex reverse the word of the unique preimage type. This finds an actual start of that type, and any start giving this end must be the one just found.

We may replace every walk by the geodesic with the same physical endpoints. Read the word in travel order, skipping absent colors. Keep a list of the remaining steps. At a live step erase the last color on the list if it equals the new color, and append the new color otherwise. After each step the list leads to the current physical vertex, since traversing a color twice undoes the move. The surviving walk has no immediate reversal, so in a tree it is the unique simple path between the endpoints. It has length at most \(R\). For a fixed input word the procedure reads a finite ball. Thus the new word is again a Borel function of the starting type.

Write \(p(e)\) for forward minus reverse traversals of an arrow. Count with multiplicity if the original walks are used. To test a traversal at a given oriented edge, specify the word and the position of the traversal. Reverse the steps preceding it from the departure vertex. The resulting vertex must have that word assigned to its type. Conversely this test and the specified step suffice. This counts once at each physical lift of the edge, even if rooted types repeat. The finite list of tests gives bounded Borel counts. Interior visits cancel, so
\[
        \sum_{e\ {\rm out}}p(e)-\sum_{e\ {\rm in}}p(e)=\mathbf1_D(x_v)
        \qquad\text{at each vertex }v.
\]
A stationary path counts as both a start and an end. We evaluate functions of rooted types at the corresponding vertices.

The set \(D\) is Borel by injectivity and meets every orbit. Let \(\rho(v)\) be the least number of steps from \(v\) to a vertex with type in \(D\). This is finite and Borel in \(x_v\) by testing finite words. At every covered vertex let \(g(v)\) be the least color decreasing \(\rho\) by one. At vertices of \(D\) give \(g\) the least incoming color, so it selects no outgoing arrow there. We call an arrow \(e=u\to v\) **good** if
\[
            p>0\quad\text{or}\quad (p=0\text{ and }g(u)\text{ is the color of }e).
\]
A zero in this definition carries a specific direction of travel toward an omission.

### 14.1. Boundary strategies

On an incoming arrow of any color the exterior player can force goodness. We prove this using just two prescribed stars.

First recall how to play the exterior strategies simultaneously. Allow any collection of sites carrying legal stars. At a site each incident color is either reserved for an exterior half or paired with the same color at a neighboring site, with opposite incidence. Use the universal cover of a connected component. Its vertices can be described by nonbacktracking walks of internal edges from a fixed site. At the end of such a walk one may append an edge or undo the last edge. This gives a tree with exactly the prescribed internal incidences. Attach an exterior half at every reserved incidence.

We can give the same response to all lifts of a reserved incidence. For a specified edge at a site, the layer at round \(j\) on the site side consists of its other incidences and the layers through \(j-1\) beyond them. At an internal edge use this layer as the one seen from the opposite site. At a reserved edge the exterior strategy can now answer, even when it moves second. Thus the recursion uses only earlier layers in making the current site-side layers. It gives consistent views across each internal edge. At sites with Borel stars, Borel neighbor lists and one fixed exterior strategy per color, each finite observation is Borel by this same recursion. In particular the completed rooted type depends only on the site. All these statements allow parallel internal edges with distinct colors.

Fix a color \(c\) and play the game of Section 3.3, with the tail trying to make the arrow good. If the tail cannot force goodness, Borel determinacy gives the head a strategy forcing \(p\le0\) and, at equality, failure of the specified step from the tail.

Choose disjoint \(n\)-element color lists \(A,B\) avoiding \(c\). The first site has inputs \(A\) and internal outputs \(B\). The second has inputs \(B\) and internal outputs \(A\). Pair like colors between them. Give each site one additional outgoing arrow of color \(c\) and use the purported head strategy on both. The construction above gives two completed rooted types. Crossing any internal color interchanges them.

Add their divergence equations. The internal terms cancel color by color. The two omission indicators are nonnegative, and their sum is the sum of the two nonpositive reserved flows. All four quantities vanish. Both types are covered. At the one with smaller \(\rho\), choosing either in a tie, no internal step decreases \(\rho\). Its step \(g\) must therefore use \(c\). At zero flow this makes the reserved arrow good, a contradiction.

**Propagation.** Select a positive outgoing arrow whenever possible, using a Borel priority specified below. If none is positive and \(g\) points out, select \(g\). Choose the least outgoing color in the remaining cases. This defines a Borel selector everywhere.

Suppose all \(n\) incoming arrows at a vertex are good. Their flows are nonnegative, so if even one is positive the divergence equation requires a positive output. If no output is positive, all incident flows and the omission indicator vanish. Each incoming neighbor steps to this vertex by \(g\), decreasing \(\rho\). At the vertex itself \(g\) cannot step back to any of these neighbors. It therefore points out, and the selected arrow is good in this case as well. We call these two conclusions propagation. When all inputs are good the selected output is good, and it is positive if at least one input is positive.

### 14.2. Successive meetings

**Lemma 5 (successive meetings).** For any Borel selector on rooted types satisfying propagation, there is a probability space carrying a sequence \(e_0,e_1,\ldots\) of consecutive good selected arrows in completed physical trees. For each realization these arrows lie on one directed path in a single tree. At level \(j+1\), all \(n\) incoming arrows to the tail of \(e_{j+1}\) are selected and good. They can be indexed starting with \(e_j\) so each has the same law as \(e_j\) for any Borel observation of the rooted colored edge. No independence is asserted. In particular
\[
                            \Pr[p(e_j)>0]\longrightarrow 1.
\]

It is important to obtain a single infinite process. Arbitrarily deep finite mergers would allow distance to \(D\) to grow with the chosen depth.

**Proof.** We use the equal-factor case of Marks's theorem [Mar17, Theorem 1.2, p. 4]. For a free product of finitely many copies of a countable group, partition the free part of the shift on a Cantor alphabet into Borel sets indexed by the factors. For some factor there is a continuous injection of the free part of its own shift into the corresponding set, equivariant for that factor. We need continuity to choose all levels at once.

### 14.3. The forest before completion

Use words on \(n+1\) letters. For every nonempty finite word \(w\) take a generator \(s_w\) of order \(n\). Impose just these order relations and commutation for distinct indices comparable by prefix. This defines a countable group
\[
     G=\mathop{*}_{i=1}^{n+1}(\langle s_i\rangle\times G_i),
       \qquad G_i\cong G,\quad s_v\mapsto s_{iv}.
\]
Here the first letters range from \(1\) to \(n+1\) and \(G_i\) is generated by the strict descendants of \(i\). The presentation separates by first letter. Inside each factor the first generator commutes with the copy below it. For the inverse map on generators, send \(s_i\) to the cyclic generator in factor \(i\) and send \(s_{iv}\) for \(v\ne\varnothing\) to \(s_v\) in the copy of \(G\) there. This respects the relations, and the composites are the identity on generators. For each word \(w\), including the empty one, let \(H_w\) be generated by the nonempty prefixes. These independent commuting cyclic groups give \(|H_w|=n^{|w|}\). The strict descendants generate another copy of \(G\), commuting with \(H_w\) and intersecting it trivially. Indeed at each extension \(wi\) we split the descendant copy at \(w\) in the same way. The new cyclic coordinate and the next descendant copy form a direct product inside it.

Let \(Z\) be the free part of the left shift of \(G\) on \((2^{\mathbb N})^G\). At tagged level \(w\) take the finite classes \([z]_w=H_w z\), represented Borelly by least elements in a Borel linear order. From \([z]_w\) draw arrows to \([z]_{wi}\) for all \(i\). The parents of this last vertex are
\[
                       [s_{wi}^{a}z]_w,\qquad 0\le a<n .
\]
The descendant copy of \(G\) acts freely on the level by commutation, trivial intersection and freeness on \(Z\).

At each bottom vertex, meaning a site at the empty word, add \(n\) incoming boundary incidences. We need a Borel proper coloring of the resulting stars. Use two disjoint sets of \(2n\) colors from the \(4n+1\) available. The parity of the length of the source word determines the set for an internal edge. Among edges using that set it conflicts with at most \(n\) others at its source and \(n-1\) at its target. The displayed parent formula and the list of children give Borel neighbor lists. As in Section 4.2, partition these edges into countably many Borel independent sets by the first finite prefix in a fixed enumeration that distinguishes the binary Borel code of an edge from the codes of all its neighbors. Use an injective code. Start with a default color in each palette and recolor one such class at a time, avoiding all current neighbor colors. The degree bound leaves an available color. At the bottom use \(n\) distinct colors of the opposite parity set for the boundary inputs.

Take the universal covering tree of each component as in Section 14.1. This is the forest we use. No acyclicity test on the auxiliary graph is needed, and the construction of the Borel views requires no choice of a root in each component. At the bottom inputs play the exterior tail strategies forcing goodness. The recursion gives the Borel type at every tagged site and respects rerooting along every internal color. In particular every physical vertex over \([z]_{wi}\) has exactly the \(n\) incoming edges listed by the parent formula, one of each of their distinct colors.

Every bottom vertex now has good incoming arrows and chooses a good outgoing arrow. Whenever all parents of a higher vertex have good selected arrows into it, that vertex also chooses a good outgoing arrow.

### 14.4. Choosing compatible layers

There is a continuous equivariant injection \(\psi:Z\to Z\) whose image has compact closure \(K\subset Z\). For each \(a\ne1\) consider the graph joining \(z\) to \(az\). As in Section 7.5, freeness and continuity give a countable clopen cover by independent sets. Process the sets in order, adding each point in the current set with no previously chosen neighbor. Each finite stage is clopen by continuity of the two neighbor maps. The union is open and independent. Every omitted point had a chosen neighbor when first considered. Thus the union is maximal independent, and its complement is open as the set of points with a neighbor in the union. If \(b\) is its indicator, then
\[
                         (b(z),b(az))\ne (b(az),b(a^2z)).
\]
Equality would give three ones, contrary to independence, or three zeros, contrary to maximality at \(az\). Thus we have a continuous proper three-coloring since the pair of ones is excluded.

Encode all these colors at \(z\), together with the original identity-coordinate label, in one Cantor label, using separate finite coordinates for each color. Read this label at \(h^{-1}z\) for coordinate \(h\). This is continuous and equivariant for the left shift and retains every original label. In the compact ambient closure the finite color coordinates witnessing inequality at the identity and \(a^{-1}\) remain different for every \(a\ne1\). Thus \(K\) consists of free points and is \(G\)-invariant. It is nonempty since the labeling that distinguishes the identity from all the other group elements is free.

Recursively choose prefixes \(w_j\) of length \(j\) and continuous maps \(D_j:Z\to Z\) intertwining the action of \(G\) with its copy strictly below \(w_j\). Require that for every \(z\) the point \([D_j(z)]_{w_j}\) has a full tree of selected good inputs down to the bottom level and chooses a good output. Begin at the empty word with the identity.

Partition \(Z\) by the child index chosen at \([D_j(\psi(z))]_{w_j}\). This is a Borel partition. Apply [Mar17, Theorem 1.2] to this partition and the displayed free product of the countable factors in Section 14.3. This gives \(i\) and a continuous equivariant injection \(\phi_j\) of the free shift of the factor \(C_n\times G_i\) into cell \(i\). Identify \(C_n\) with the residues modulo \(n\) and \(G_i\) with \(G\). Map \(Z\) into this factor shift by
\[
                          \iota_i(z)(b,h)=(b,z(h))
\]
with the right side encoded as a Cantor label. This map is continuous, intertwines \(G\) with \(G_i\) and has free image by the first coordinate and the freeness of \(z\). Set
\[
       F_j=\psi\circ\phi_j\circ\iota_i,\qquad
       D_{j+1}=D_j\circ F_j,\qquad w_{j+1}=w_j i .
\]
The \(n\) translates of \(\iota_i(z)\) by the cyclic coordinate all map under \(\phi_j\) into cell \(i\). Equivariance through \(\psi\) and \(D_j\) gives exactly the \(n\) parents of \([D_{j+1}(z)]_{w_{j+1}}\). Each chooses this child and has the required tree of inputs. The propagation rule completes the induction. Only the shift maps need equivariance. The coloring of the layered graph and the selector need not be equivariant for the auxiliary group.

The nonempty compact sets
\[
                     K_j=H_{w_j}D_j(K)
\]
are nested. Indeed \(F_j(K)\subset K\), and \(s_{w_{j+1}}\) moves through \(D_j\) as \(s_i\), which preserves \(K\). Thus \(K_{j+1}\subseteq K_j\). Each label in \(K_j\) belongs to the asserted depth-\(j\) tree as a bottom leaf. At each reverse step the class splits into the \(n\) parent classes, so the leaves are exactly the \(n^j\) elements of the class. In particular every label in \(K_{j+1}\) gives the designated choice from level \(j\) to level \(j+1\).

It follows that \(K_*=\bigcap_j K_j\) is nonempty and invariant under \(H_\infty=\bigcup_j H_{w_j}\), since each prefix subgroup preserves all sufficiently late sets. The nesting takes place in the label space. No limit of the Borel choices is used.

Choose a probability \(\nu\) on \(K_*\) invariant under \(H_\infty\). Indeed, the probabilities fixed by the first \(j\) prefix generators form a nonempty set. Start with a point mass and average successively over the \(n\) powers of each generator. Each average is fixed by that generator and retains the preceding invariances by commutation. These sets of probabilities are nested and weakly closed, since each generator acts continuously. Compactness of the space of probabilities on \(K_*\) gives a common member. For \(z\) of law \(\nu\), read \(e_j\) from \([z]_{w_j}\) to \([z]_{w_{j+1}}\). These are consecutive selected good arrows. The \(n\) actual incoming arrows at the next site are read in the same way at \(s_{w_{j+1}}^a z\), \(0\le a<n\). Their marginal laws agree. To see all the arrows on one physical tree, lift the path starting over the bottom site of \(z\). At each successive meeting the \(n\) incoming colors lift bijectively to the incident input edges. The finite predecessor trees lift in the same way. This counts physical parents even if types repeat.

A path with only zero selected flows would decrease the nonnegative integer distance to \(D\) forever. Positive flow, once seen, persists by propagation. The indicators of positive flow therefore increase to one. This proves the lemma. \(\square\)

**The counting rule.** If a property of \(e_j\) holds with probability tending to one, then with probability tending to one it holds at all the inputs for \(e_{j+1}\). The failure probability is at most \(n\) times the individual failure probability. For any fixed depth only finitely many applications are needed.

## 15. How far must a compression move points?

### 15.1. Why opposite crossings are necessary

We shall twice use the following consequence of Lemma 5. Give each edge a Borel integer score between zero and \(m\), positive exactly when its flow is positive. Select an outgoing edge maximizing the score, breaking positive ties by least color and using the zero case of Section 14.1. Suppose that for every \(1\le k\le m\), whenever all inputs have score at least \(k\), some output has score at least \(k+1\). This is impossible. The lemma starts the induction with probability tending to one for score at least one. The counting rule and the choice of a maximum give the same conclusion successively through score \(m+1\).

Return to the geodesics of Section 14. We have \(R\ge1\), since words of length zero give the identity. Assume no physical edge is traversed both ways. For a positive edge take as its score the largest position at which it occurs in a forward traversal, numbering steps from one. Give all other edges score zero. These scores are Borel by the finite tests described in Section 14, with \(m=R\).

If all incoming arrows are positive with scores at least \(k\), choose a witnessing arrival along each one at the same physical vertex. This is possible because reversing the preceding steps locates a start at every lift. The paths are distinct since a geodesic can enter a vertex only once. At most one ends there, so since \(n\ge2\) some path continues. It cannot leave along any incoming arrow since each is used positively and opposition is excluded. It leaves along an outgoing arrow, which is positive and has score at least \(k+1\).

The score argument proves that every bounded Borel choice of words for a compression has opposite crossings even after shortening to geodesics. At radius one the contradiction is already that a vertex cannot receive two last steps.

We record a version of the local argument for arbitrary words. Include stationary steps in the numbering, but only actual traversals in the score. If no witnessing arrival has a later live step, all are last live arrivals at the vertex. There is at most one such arrival since at most one walk ends there. Thus some witness continues, possibly after waiting, and the next live step again has position at least \(k+1\). This argument permits repeated visits.

### 15.2. Counting the crossings

Suppose a compression with Borel words of bound \(R\ge1\) exists on \(X_n\). Call a type marked if some edge incident to its root is traversed in both directions. There is one physical tree in which, for every integer \(d\ge R\), a vertex \(y_d\) has at least
\[
                           \frac{n^{d-R}}{2R}
\]
distinct marked types among its predecessors at a single depth in the actual tree between \(d-R\) and \(d-1\), following arrows toward \(y_d\). One fixed center in this orbit has at least \(c n^{r/2}\) distinct marked types within every sufficiently large radius \(r\), for some \(c>0\).

**Proof.** Use the preceding selector, counting positions on a positive edge by its forward traversals only. One may use the geodesics, or the original words with multiplicities. The local increase just proved still applies at every unmarked center. Indeed every edge used there is used in only one direction. In any full \(n\)-ary tree of selected predecessors over \(R\) generations with all bottom outputs positive, some internal vertex must be marked. Otherwise the output at the top would have score at least \(R+1\).

In the label space \(K_*\) of the proof of Lemma 5 call the depth-\(R\) block ending at level \(k+R\) bad if any of its \(n^R\) level-\(k\) outputs fails positivity. Its labels form a Borel set \(B_k\), since the inputs are read at a finite list of translates. By invariance and a union bound, \(\nu(B_k)\le n^R\nu[p(e_k)\le0]\to0\). Fix \(k\) with \(2\nu(B_k)<1\) and write \(B=B_k\).

There is a single label \(z\) for which at most half the blocks below level \(m\) are bad for every \(m\ge k+R\). To see this, list the \(n^{m-k-R}\) block tops by making the successive parent choices from level \(m\) back to \(k+R\). Each choice sequence gives a measure-preserving translate of the label. The bad fraction depends only on the level-\(m\) rooted type, since the input paths from there determine all the blocks. Each of the translates keeps the level-\(m\) site and every later site fixed. First restrict to \(m\le N\) and partition the labels where the fraction exceeds half by the largest violating \(m\). Each part is invariant under the translates for its own level. On that part the average of \(\mathbf1_B\) over those translates exceeds half. Integrating shows that the measure of the part is at most twice the measure of its intersection with \(B\). Sum and let \(N\) increase. The union of violations has measure at most \(2\nu(B)<1\).

Take \(m=k+d\) and let \(y_d\) be the lift of \([z]_{w_m}\) along the selected path starting over the bottom site of this one label. At least half its \(n^{d-R}\) disjoint blocks ending at level \(k+R\) are good. Each gives a marked vertex at some level from \(k+1\) through \(k+R\). Pigeonhole over these \(R\) levels. Distinct such sites at the same level have different types. Equal types would follow the same selected color word to \(y_d\) and reversing it would identify their starts. This is why the count is valid even in the presence of symmetries. From the fixed lift of \([z]_{w_k}\) on that path one can reach \(y_d\) in \(d\) steps, so all counted sites lie within \(2d\). For \(r\ge2R\) take \(d=\lfloor r/2\rfloor\). This proves the ball estimate with \(c=1/(2R n^{R+1})\). \(\square\)

For each \(d\) one can even get \(n^{d-R}/R\) at one depth on the same tree if the centers may be farther away. For fixed \(d\) the probability of any failure of positivity among the \(n^d\) inputs at level \(k\) to a vertex at level \(k+d\) tends to zero with \(k\). This follows from the equal laws and a union bound. Almost surely there are arbitrarily large \(k\) with all these inputs positive, since the event of failure at every \(k\) beyond any given index has probability zero. Intersect these full measure sets over \(d\) before choosing the preceding label. Now all the blocks count. In both bounds the depth is in the actual tree. The ball estimate counts distinct points in the orbit.

### 15.3. Exchanging destinations

We can change the compression while preserving its image and radius bound \(R\) so that each lifted path has distinct rooted types and satisfies the following condition. For two paths crossing an edge oppositely, let \(a,b\) count steps before and after that edge on one path, and \(c,d\) those on the other. Then
\[
                         \max(a+d,b+c)>R .
\]

![Oppositely traversed paths can exchange destinations on their two sides.](figures/exchange.png)
*Figure 6. Filled dots are starts. Deleting the two opposed traversals and exchanging destinations gives walks of lengths \(a+d\) and \(b+c\). Both must fit within the radius bound.*

We prove this by scheduling Borel changes with a decreasing integer cost. The cost counts departures at each rooted type. It is useful to include every step, even a stay, since we shall also remove loops of length one.

For a word \(w\) started at \(z\), let \(C_v(w,z)\) be the number of its steps departing from type \(v\). Count positions with multiplicity. For the current Borel assignment \(s\), write \(Q_R\) for the finite set of group elements represented by words of length at most \(R\), and put
\[
 \begin{aligned}
 S_v&=\{q^{-1}v:q\in Q_R\},\\
 T_s(v)&=\sum_{z\in S_v} C_v(s(z),z),&
 U_s(z)&=\sum_{q\in Q_R} T_s(qz).
 \end{aligned}
\]
Every start contributing to \(T_s(v)\) is in \(S_v\) by the bound on the word length. The first sum counts each starting type once. The second may count the same type several times. Both are finite Borel functions.

A template specifies a group element \(h\), the two current words at \(z,hz\), and two replacement words. Each of the four words has length at most \(R\). There is no length bound on \(h\). Require that the replacements exchange the two destinations as rooted types. When \(hz=z\) the two replacement words must agree. For each \(v\), require that the sum of the two costs \(C_v\) does not increase. There must be a strict decrease for some \(v\in Q_R z\) and for some \(v\in Q_R hz\). These witnesses may coincide. When the sources coincide we have counted the same change twice. All these tests are Borel. For the cost comparison it suffices to test the countable list of translates of \(z\), since other costs vanish.

Two particular improvements explain the choice of these tests.

- If a word visits the same rooted type twice, delete the intervening nonempty segment. This uses \(h=1\). The suffix starts again at the same type, so all its costs are unchanged. The deleted steps give a strict drop somewhere within \(R\).
- Suppose two different starting types have opposite traversals of the same edge and both exchanged lengths are at most \(R\). Follow the first initial leg, cross the common edge, and reverse the second initial leg. This color word supplies \(h\) taking the first start to the second. Exchange the remaining legs on the two sides as in Figure 6. They start at the required types. The four legs keep exactly their previous departure counts, and the two opposed steps disappear. Each end of the common edge is within \(R\) of both starts. This supplies the required strict decreases.

These changes apply consistently at all lifts. Following a fixed prefix and reversing it gives a bijection between the lifts of its starting and ending types. Thus a suffix continued at the same type contributes the same total traversals at each physical edge even when a different lift supplies its start.

For each template partition the possible first sources into countably many Borel classes separating \(z\) from \(hz\) whenever they differ. Use the independent classes of Section 4.2, testing \(hz\) alone and ignoring fixed steps. The test at \(h^{-1}z\) takes care of that neighbor. At a stage assigned to one template and one class perform all currently admissible changes with first source in that class. The pairs are disjoint since \(h\) is injective and two intersecting distinct pairs would have consecutive first sources. This is a Borel operation. The new destination map is the old one composed with the involution \(\pi\) interchanging the participating sources and fixing all other points. It remains an injection with exactly the same image.

Write \(s'\) for the new assignment. At any \(v\), sum the cost comparisons over the finite set \(S_v\cup\pi S_v\), pairing each summand with that at its partner. This counts \(2T_s(v)\) before the change and \(2T_{s'}(v)\) afterwards. A strict comparison at a participating pair makes this sum strictly decrease, since some old contribution there is positive. Thus every \(U_s(z)\) is nonincreasing, and the one at each participating source strictly decreases.

Schedule each template and class together infinitely often. There are only countably many such pairs. At each source the nonnegative integer \(U_s(z)\) permits only finitely many participations. The eventual words define a Borel assignment, since eventual equality to a given word is a countable union of countable intersections of Borel tests. Injectivity follows by waiting for any two sources to stabilize. For each destination \(v\), all its possible preimages lie in \(S_v\). Wait until all those sources have stabilized. Membership in the image is then exactly as before.

No improvement is left. If one remained, its two source words would eventually be fixed, and the corresponding class and template would come up again after both sources had stopped participating. The first improvement above therefore excludes all repeated types. In particular the two opposite traversals cannot belong to paths with the same starting type. The word of that type would visit an endpoint type twice. The second improvement now proves the displayed inequality.

At radius two every leg has length at most one, so the inequality excludes opposition. This contradicts Section 15.1, proving the radius-two bound.

At radius three any opposition must pair a last step and a first step of two length-three paths. Indeed one of the two sums in the exchange inequality must be four, requiring both legs there to have length two. The last step ends where the opposing first step starts. There is only one path ending there and one starting there. Every additional traversal would have to oppose one of these, with the same prescribed position. Thus an opposed edge carries exactly two traversals and has flow zero. Positive edges have only forward crossings.

### 15.4. Radius three with at least three incoming edges

We give a direct proof with signed counts. It applies to the original Borel words and allows opposite crossings. In particular, the lower bound four will be independent of the exchange construction.

Suppose the radius is at most three. Read each word in three rounds. For length two use rounds one and three, for length one use round one, and for length zero stay put throughout. An absent color is also a stay. On each arrow let \(F_0^+,M^+,L^+\) count actual forward traversals in the first, middle and last rounds. Use minus superscripts for the corresponding backward counts. Define
\[
 \begin{aligned}
 p&=F_0^+ + M^+ + L^+ - F_0^- - M^- - L^-,\\
 \ell&=L^+ - L^-,\qquad u=\min\{p,M^+ + \ell\}.
 \end{aligned}
\]
These counts are Borel by Section 14. We have \(p\le F_0^+ + u\), by comparing with both entries of the minimum. At each vertex
\[
  \sum_{\rm out} F_0^+\le1,\qquad
  \sum_{\rm in} L^+\le1,\qquad
  \sum_{\rm in}p\le\sum_{\rm out}p .
\]
The first two bounds count starts and ends, and the third is the divergence equation. In particular \(F_0^+\le1\) and \(\ell\le L^+\le1\) on each arrow.

**The available last steps.** Every walk arriving in the middle round either leaves in the final round or stays and ends here. There can be at most one end here, including the actual arrivals in the last round. Thus
\[
 \sum_{\rm in} M^+ + \sum_{\rm out} M^-
 \ \le\ \sum_{\rm in} L^- + \sum_{\rm out} L^+
             + 1-\sum_{\rm in} L^+ - \sum_{\rm out} L^- .
\]
Dropping the backward middle arrivals on the left and using \(u\le M^+ + \ell\) gives
\[
       \sum_{\rm in}u-\sum_{\rm out}\ell\le1,
       \qquad
       \sum_{\rm out}(1-\ell)\le n+2-\sum_{\rm in}u .
\]
The second inequality uses the \(n+1\) outputs. Its left side has only nonnegative summands.

Give each positive arrow the highest applicable score in the table, and every other arrow score zero.
\[
\begin{array}{c|l}
\text{score}&\text{condition}\\ \hline
5 & \ell\ge1\\
4 & u\ge2\\
3 & u\ge1,\ p\ge2\\
2 & u\ge1\\
1 & p>0
\end{array}
\]
Select a positive output of highest score when available, breaking ties by least color. We prove the increase required in Section 15.1. Suppose all inputs have score at least \(k\) and all outputs score at most \(k\). In particular the sum of output flows is at least \(n\).

- For \(k=1\), each output satisfies \(p\le F_0^+\). Indeed if \(p>0\) we have \(u\le0\). This bounds the sum by one, a contradiction.
- For \(k\ge2\), each input has \(u\ge1\), including score five since then both \(p\) and \(M^+ + \ell\) are positive. Hence \(\sum_{\rm out}(1-\ell)\le2\). If the radius is at most two, \(M^+=0\) everywhere. Each input would then have \(L^+\ge1\), which is impossible for \(n\ge2\).

For the remaining cases take \(n\ge3\). Any positive output of score below five has \(\ell\le0\).

- For \(k=2\), each positive output has \(p\le1\), since \(p\ge2\) would imply \(u\ge p-1\ge1\) and score at least three. Thus every output satisfies \(p\le1-\ell\), even at nonpositive flow. Their sum is at most two.
- For \(k=3\), every input has \(p+L^+\ge2\). This follows from \(p\ge2\) at scores three and four, and from \(L^+\ge1\) at score five. The input flow therefore totals at least \(2n-1\). A positive output has \(u\le1\), hence \(p\le2\). Summing \(p\le2(1-\ell)\) over all outputs gives at most four, less than \(2n-1\).
- For \(k=4\), every input has \(u+L^+\ge2\), so the inputs supply at least \(2n-1\) units of \(u\). This gives \(\sum_{\rm out}(1-\ell)\le3-n\le0\). Some output must be positive and would contribute at least one.
- For \(k=5\), every input would have \(L^+\ge1\), again impossible.

The score argument of Section 15.1 now excludes radius three when \(n\ge3\), and gives a second exclusion of radius two for all \(n\ge2\).

By the first inequality of Section 4.3 the same radius bounds hold for \(\mathcal T_n\). By Section 13 they already hold on the corresponding exceptional sets there. In particular the equivariant Borel family of disjoint rays asked for in that section cannot exist. This completes the proof of Theorem C. \(\square\)

### 15.5. What happens at two incoming edges?

The argument at score two in Section 15.4 needs \(n\ge3\) when the sum of the output flows is bounded by two. Figure 7 shows how the score can stop increasing with only two inputs.

For the rest of this argument use the exchanged paths of Section 15.3. Put all waiting rounds at the beginning. Thus \(L,M,F_0\) count forward traversals with zero, one and two further steps, respectively. On a positive arrow all traversals are forward, so \(p=L+M+F_0\). Call an arrival with no steps left a **last** arrival and one with just one step left a **middle** arrival. A middle arrival can take its last step to a neighbor whose own path starts back across the same edge. We call this an **excursion**.

![At z one path stops. A second ends at u. The path starting at u returns through z to v, while a fourth starts at z toward w.](figures/meeting.png)
*Figure 7. The numbers identify four paths. Path 1 ends at \(z\). Path 2 ends at \(u\), where path 3 starts back through \(z\). These traversals of the arrow \(z\to u\) cancel. Paths 3 and 4 leave toward \(v,w\) on a middle step and a first step, respectively. Only steps incident to \(z\) are shown.*

**Mark** a vertex if both inputs are positive, one carries a last arrival and a middle arrival on the other takes an excursion. We allow additional traversals. The mark only requires this meeting. The reversal test of Section 14 realizes the specified paths at every lift of the marked type. At depth \(r\) below \(y\) we count the \(2^r\) vertices whose directed path of length \(r\) ends at \(y\) in the actual tree. Their rooted types need not in general be distinct.

**Proposition 6 (two fifths at every depth).** Suppose \(X_2\) admits a Borel compression of radius at most three. Fix a Borel choice of words of length at most three and perform the exchanges of Section 15.3. There is a single tree \(T\) such that for every integer \(r\ge0\) some vertex \(y_r\) of \(T\) has at least
\[
                       \left\lceil\frac{2\cdot 2^r}{5}\right\rceil
\]
distinct marked rooted types at depth exactly \(r\) below it. The center may depend on \(r\).

**Proof.** We first bound what can happen at one vertex. We then average over the levels of a large finite tree and extract a smaller tree of the requested depth.

**Which output to follow.** Give each positive edge the highest applicable score in the table.
\[
\begin{array}{c|l}
\text{score} & \text{condition}\\ \hline
4 & L\ge1\\
3 & M\ge2\\
2 & M\ge1\\
1 & p>0
\end{array}
\]
Use the selector of Section 14.1, giving priority among positive outputs to the highest score and breaking ties by least color. This is Borel since the traversals are Borel counts over bounded paths. In Figure 7 the inputs have scores \(4,2\), while the outputs with positive flow have scores \(2,1\). The selected score is still two.

Suppose both inputs are positive. By the divergence equation there is a positive output. If any positive output carries a last step, we select one of score four. Otherwise each middle arrival must end across an opposed output. Indeed a positive input cannot be traversed backwards by Section 15.3. The last step therefore uses an output, which would be positive if unopposed.

Each excursion uses a different output, since only one path can end at its far endpoint. By Section 15.3 this output has flow zero. The returning path starts at that endpoint and has length three. Its next step is a middle step on a positive output, since a middle step cannot be opposed. An input traversal with two steps remaining also supplies a middle step on a positive output. At most one arriving path can end at the center. Thus at least one middle step is supplied whenever both inputs are positive and there is no positive last output. In particular the selected output always scores at least two.

**Counting the marks.** When the two input scores \(a,b\) are at least two, give scores the weights
\[
                    w(2)=0,\qquad w(3)=2,\qquad w(4)=6.
\]
Write \(s\) for the selected output score. Put \(m=1\) when one input carries a last arrival, the other carries a middle arrival and no positive output carries a last step. Put \(m=0\) otherwise. Each vertex counted this way is marked by the excursion argument above. We claim
\[
            w(s)+5m\ \ge\ 2+\frac{w(a)+w(b)}{2}.                 \tag{10}
\]
Two last arrivals are impossible. Thus at most one input scores four, and the right side is at most \(2+(6+2)/2=6\). This proves (10) for \(s=4\).

Suppose \(s<4\). There are at most two excursions, since at least one of the three outputs must be positive. If there are two, both returning paths put a middle step on the only remaining output, giving score three.

- If \(s=2\), there is at most one middle arrival. There must be one, since at least one input has no last arrival and both scores are at least two. The other input must carry a last arrival. Thus the scores are \(2,4\) and \(m=1\). Both sides of (10) equal five.
- If \(s=3\) and \(m=1\), the left side is seven. When \(s=3\) and \(m=0\), neither input can carry a last arrival, since the other input would supply an excursion. Each input therefore supplies at least one excursion. There are only two in all, so the scores are \(2,2\). Both sides equal two.

At an unmarked vertex with positive inputs the selected score strictly exceeds the smaller input score, including when that score is one. Thus four successive generations with positive bottom outputs must contain a mark, since four increases would require a score of at least five.

To count many marks we need the mean of the two input weights. With \(m=0\), passing from \(2,2\) to \(3\) and from \(3,4\) to \(4\) raises the mean weight by two. At the meeting \(2,4\) to \(2\) the weight falls by three. Adding five when \(m=1\) gives the same increase in all three cases.

**One tree for every height.** Apply Lemma 5 with this selector. For each fixed height \(h\), the probability that any of the \(2^h\) bottom outputs in the selected predecessor tree ending at level \(k+h\) fails positivity is at most
\[
                       2^h\Pr[p(e_k)\le0].
\]
Indeed the bottom arrows are read from translates of the label by the finite group \(H_{w_{k+h}}\) of Section 14.4. Invariance gives each the law of \(e_k\), so the union bound applies without independence. The bound tends to zero. The event that every \(k\) fails is contained in the failure event for each individual \(k\), so it has probability zero. Intersect the resulting probability-one events over all heights. For a fixed realization the tops lie on the same path, so all these finite trees lie in a single completed tree \(T\).

**Averaging by depth.** Fix \(r\ge0\) and take an integer \(N>6\cdot2^r\). In \(T\) take a selected predecessor tree of height \(r+N+1\) with positive bottom outputs. Number depths from zero at its top. One level above the bottom all selected outputs have score at least two, and this continues up to the top.

Let \(W_j\) be the mean output weight at depth \(j\le r+N\) and \(m_j\) the fraction of vertices there with \(m=1\). Each vertex at depth \(j+1\) supplies exactly one of the two inputs at depth \(j\). Thus averaging (10) at depth \(j\) gives \(W_j+5m_j\ge 2+W_{j+1}\). Suppose every selected predecessor tree of height \(r\) in \(T\) with positive bottom outputs has fewer than \(2\cdot2^r/5\) bottom vertices counted by \(m\). For \(r\le j<r+N\), group the vertices at depth \(j\) by the endpoint of their \(r\) steps toward the top. Each group has \(2^r\) members with positive outputs. If \(b\) of them are counted, integrality gives \(5b\le2\cdot2^r-1\). Averaging over the groups gives
\[
        5m_j\le2-2^{-r},\qquad
        W_{j+1}\le W_j-2^{-r}.
\]
Summing from \(j=r\) through \(r+N-1\) gives \(0\le W_{r+N}\le W_r-N2^{-r}\le6-N2^{-r}<0\), a contradiction.

Thus some selected tree of height \(r\) in \(T\) has at least \(2\cdot2^r/5\) marked vertices at the bottom.

Take its top for \(y_r\). If two bottom vertices had the same rooted type, the selector would give them the same sequence of \(r\) colors. Reversing that sequence at \(y_r\) recovers a unique start. Thus the marked members give distinct rooted types. Only the finite tree and the center were chosen after \(r\). This proves the assertion. \(\square\)

For instance, some center has at least four distinct marked types among its eight predecessors three steps away. The estimate is a necessary condition. It leaves the existence of a radius-three compression on \(X_2\) undecided.

### 15.6. The remaining question

For every \(n\ge2\), can one choose a bounded-step Borel partition into rays on \(X_n\)? Section 4 makes this family of questions equivalent to removing the amplification in the finite compression clause of [FKSV26, Problem 4.36]. A negative answer needs only one value of \(n\), but must exclude every finite radius for that value. A positive answer may use a different radius at each \(n\). The finite lists of Theorem B supply the uniform step bound for each action. What is missing is control of the positions and successors in Section 10.

## References

**[AE14]** Pere Ara and Ruy Exel, [*Dynamical systems associated to separated graphs, graph algebras, and paradoxical decompositions*](https://doi.org/10.1016/j.aim.2013.11.009), Advances in Mathematics **252** (2014), 748-804. Cited by the numbering of arXiv:1210.6931v2.

**[BBW26]** Anton Bernshteyn, Matt Bowen and Felix Weilacher, [*Measurable matchings in unbalanced graphs*](https://arxiv.org/abs/2606.11558), arXiv:2606.11558v2 (2026).

**[BP26]** Paolo Boldrini and Akshara Prasad, [*Topologically free minimal actions without dynamical comparison*](https://arxiv.org/abs/2607.01896), arXiv:2607.01896v2 (2026).

**[CJMST20]** Clinton T. Conley, Steve Jackson, Andrew S. Marks, Brandon Seward and Robin D. Tucker-Drob, [*Hyperfiniteness and Borel combinatorics*](https://doi.org/10.4171/JEMS/935), Journal of the European Mathematical Society **22** (2020), no. 3, 877–892. We use the numbering of [arXiv:1611.02204](https://arxiv.org/abs/1611.02204).

**[FKSV26]** Joshua Frisch, Alexander S. Kechris, Forte Shinko and Zoltán Vidnyánszky, [*Realizations of countable Borel equivalence relations*](https://doi.org/10.1090/memo/1632), Memoirs of the American Mathematical Society **320** (2026), no. 1632. The formulation discussed in Section 1.1 is cited from [arXiv:2109.12486v10](https://arxiv.org/abs/2109.12486v10), dated 6 August 2025, Section 4.4.

**[GL26]** Eli Glasner and Chunlin Liu, [*Comparison and almost finiteness for actions of amenable groups*](https://arxiv.org/abs/2609.23702), arXiv:2609.23702 (2026).

**[KST99]** A. S. Kechris, S. Solecki and S. Todorcevic, [*Borel chromatic numbers*](https://doi.org/10.1006/aima.1998.1771), Advances in Mathematics **141** (1999), no. 1, 1-44.

**[Li26]** Wentao Li, [*Borel equidecomposition and the absorption of null sets*](https://hexagonmath.org/pdf/2612.09233), Hexagon preprint 2612.09233v1, 27 December 2026.

**[LMW26]** Chunlin Liu, Xin Ma and Jianchao Wu, [*Groupoid strict comparison for ample groupoids: fiberwise supramenability and topological amenability*](https://arxiv.org/abs/2610.08511), arXiv:2610.08511 (2026).

**[Lup26]** Martino Lupini, [*Invariant traces and proper infiniteness in crossed products*](https://doi.org/10.5281/zenodo.24226211), Zenodo preprint, 14 November 2026.

**[Mar16]** Andrew S. Marks, [*A determinacy approach to Borel combinatorics*](https://doi.org/10.1090/jams/836), Journal of the American Mathematical Society **29** (2016), no. 2, 579-600.

**[Mar17]** Andrew S. Marks, [*Uniformity, universality, and computability theory*](https://arxiv.org/abs/1606.01976v2), 23 March 2017, arXiv:1606.01976v2.

**[Mar75]** Donald A. Martin, [*Borel determinacy*](https://doi.org/10.2307/1971035), Annals of Mathematics **102** (1975), no. 2, 363–371.

**[MU16]** Andrew Marks and Spencer Unger, [*Baire measurable paradoxical decompositions via matchings*](https://doi.org/10.1016/j.aim.2015.11.034), Advances in Mathematics **289** (2016), 397-410.

**[Slu26]** Konstantin Slutsky, [*The Borel Ruziewicz problem*](https://arxiv.org/abs/2611.24066), arXiv:2611.24066v1 (2026).

**[Weh05]** Friedrich Wehrung, [*Embedding simple commutative monoids into simple refinement monoids*](https://arxiv.org/abs/math/0503155), arXiv:math/0503155v1 (2005).

**[Zuc19]** Andy Zucker, [*A note on minimal models for pmp actions*](https://arxiv.org/abs/1903.02251v3), arXiv:1903.02251v3 (2019).
