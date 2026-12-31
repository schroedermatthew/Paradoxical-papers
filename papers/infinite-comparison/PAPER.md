The goal is truth, not credit.

# Dynamical Comparison in Infinite Dimensions

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

Can finitely many open sets cover a compact space if their translates must fit disjointly inside an arbitrarily small open set? We prove this for minimal topologically amenable actions without invariant probabilities under several hypotheses on a subgroup or a quotient. The results include restricted wreath products in which the lamp group is arbitrary and the group shifting the lamps admits paradoxical towers, and extensions of groups with towers by hypercentral groups or solvable groups of finite Prüfer rank. We also give conditions under which comparison passes up from a factor. For a nonamenable quotient, a uniform bound on repetitions of quotient labels in return covers of arbitrarily small diameter implies that all repetitions can be removed. Two actions on the same infinite-dimensional space separate this property from comparison.

## 1. How to move an open cover

Suppose a group acts on a compact space \(K\) and every orbit is dense. Pick a nonempty open target \(V\). For each \(x\) some \(g\) sends \(x\) into \(V\). The same \(g\) works on a neighborhood, so finitely many neighborhoods suffice. What if their **images must be pairwise disjoint**?

This last requirement changes the problem. If \(\mu\) is an invariant probability and the neighborhoods are \(U_i\), then
\[
  1\le \sum_i\mu(U_i)=\sum_i\mu(g_iU_i)
    =\mu\Big(\bigcup_i g_iU_i\Big)\le\mu(V).
\]
On an infinite minimal space we can choose two disjoint targets. Both cannot have mass one. We ask when the absence of an invariant probability suffices.

### 1.1. The question and the hypotheses

All groups are countable and discrete. They act on the left by homeomorphisms. Spaces on which we study comparison are nonempty, compact and metrizable. An action is *minimal* if every orbit is dense. It is *topologically free* if the fixed set of each nonidentity element has empty interior.

For compact \(C\subseteq K\) write \(C\prec V\) if finitely many open sets \(U_i\) in \(K\) cover \(C\) and there are \(g_i\in\Gamma\) with the \(g_iU_i\) pairwise disjoint subsets of \(V\). The \(U_i\) may overlap. For a minimal action without invariant Borel probabilities, *dynamical comparison* means
\[
             K\prec V \qquad\text{for every nonempty open }V\subseteq K.
\]
The usual definition compares compact subsets of open sources with open targets subject to strict inequalities for every invariant probability. Here the measure condition is vacuous and one can take the whole space as source.

The action is *topologically amenable* if for every finite \(L\subseteq\Gamma\) and \(\delta>0\) there is a continuous map \(x\mapsto\mu_x\) into the probabilities on \(\Gamma\), with the \(\ell^1\) norm, such that
\[
        \|\mu_{gx}-g\mu_x\|_1<\delta
             \qquad(g\in L,\ x\in K).                              \tag{1}
\]
Here \(g\mu_x(D)=\mu_x(g^{-1}D)\). Pushing the probabilities along a quotient \(\pi:\Gamma\to Q\) gives the same estimate with \(\pi(g)\) in place of \(g\). Evaluation on any subset is continuous. Restriction to a subgroup \(H\) also preserves amenability. Choose representatives \(r\) for the right cosets \(Hr\) and push along \(hr\mapsto h\), an \(H\)-equivariant map.

Boldrini and Prasad [BP26, Question A] ask whether every topologically free minimal topologically amenable action has dynamical comparison. Their counterexamples to comparison without the amenability assumption explain its role. We consider the case without invariant probabilities. We impose no freeness hypothesis.

Gardella, Geffen, Kranz and Naryshkin conjectured earlier that every minimal topologically amenable action of a countable nonamenable group on a compact metrizable space has dynamical comparison [GGKN23, Conjecture D]. The two questions agree for topologically free actions without invariant probabilities. For a topologically amenable action the group is nonamenable exactly when no Borel probability is invariant. Here is a proof with the left Følner criterion of Section 9.1.

If there is no invariant probability, the separation argument of Section 8.6 gives continuous real functions \(v_i\) and elements \(g_i\), in finite number, with
\[
 w(x)=\sum_i\big(v_i(x)-v_i(g_i^{-1}x)\big)>1/2
 \quad(x\in K).
\]
Put \(T=\{1\}\cup\{g_i^{-1}:i\}\) and \(M=2\sum_i\|v_i\|_\infty\). For a nonempty finite set \(E\) both \(E\) and \(g_i^{-1}E\) lie in \(TE\). Subtracting their sums from the sum over \(TE\) gives
\[
 |E|/2<\sum_{s\in E}w(sx)\le (|TE|-|E|)M .
\]
This contradicts the Følner test with error \(1/(2(M+1))\).

Conversely suppose the group is nonamenable. Section 9.1 gives a finite \(A\) with \(|AE|\ge2|E|\) for every finite \(E\). Give both copies of each \(s\in\Gamma\) the choices \(As\). Any finite set of requests projects to a set \(E\) of at least half its size, so Hall's theorem gives distinct choices for all requests. Grouping by copy and multiplier gives sets \(B_i\) covering the group twice with the \(g_i B_i\) pairwise disjoint. For \(m\) such sets use (1) with \(\delta=1/(m+1)\) and the \(g_i\). Then
\[
 \sum_i\mu_{g_i x}(g_iB_i)\ge 2-m\delta>1,\qquad
 \sum_i\mu_x(g_iB_i)\le 1.
\]
An invariant probability would give these sums the same integral.

An infinite group \(Q\) admits *paradoxical towers* [GGKN23, Definition 3.1] if there is a fixed integer \(p\ge1\) such that for each finite \(E\subset Q\) there are \(B_i\subseteq Q,\ q_i\in Q\), \(1\le i\le p\), with
\[
 \begin{aligned}
   &(eB_i)_{e,i}\quad\text{pairwise disjoint},\\
   &Q=\bigcup_{i=1}^p q_iB_i .
 \end{aligned}                                                     \tag{2}
\]
We call \(p\) a tower bound. The pairs \((e,i)\) range over \(E\times\{1,\ldots,p\}\). One tower is impossible since its base would be all of \(Q\).

For the free group on \(a,b\) two towers suffice [GGKN23, Proposition 3.2]. Let \(C_i\) consist of reduced words beginning with \(i\), for \(i=a,b\). The translates \(i^{-1}C_i\) cover since a word cannot start with both inverse letters. Choose \(n\) greater than all lengths in \(E\) and positive. Put \(t=a^nb^{2n}\), \(B_i=tC_i\) and \(q_i=i^{-1}t^{-1}\). In the reduced word for \(etx\), \(x\in C_i\), the prefix \(ea^n\) ends in \(a\) and has length less than \(2n\). It is followed without cancellation by \(2n\) copies of \(b\), then by \(x\). In two readings of the same word the last \(a\) of the prefixes must be in the same position, since the later one would otherwise lie in the earlier block of \(b\)'s. Thus the prefixes agree, giving the same \(e\), and \(x\) determines \(i\).

### 1.2. Three results

**Theorem A (group hypotheses).** Let \(\Gamma\) act minimally and topologically amenably on \(K\), with no invariant Borel probability. Then \(K\prec V\) for every nonempty open \(V\) under any of the following hypotheses. In the quotient cases write \(\pi:\Gamma\to Q\) for a surjection and \(N=\ker\pi\).

**(a)** \(Q\) admits paradoxical towers. For each \(r\) there is a finite \(b(r)\) such that every subgroup of \(N\) generated by at most \(r\) elements has polynomial growth of degree at most \(b(r)\).

**(b)** For each nonempty finite \(S\subseteq\Gamma\) there is a subgroup \(H\le\Gamma\) admitting paradoxical towers such that
\[
                         \bigcap_{s\in S}s^{-1}Hs
                    \quad\text{is infinite}.                       \tag{3}
\]

**(c)** \(\Gamma=G^{(I)}\rtimes Q\), where \(Q\) admits paradoxical towers and permutes a countable set \(I\) with every orbit infinite. The lamp group \(G\) is arbitrary. The kernel consists of finitely supported functions on \(I\) with pointwise multiplication. The shift is \((qf)(i)=f(q^{-1}i)\).

**(d)** \(Q\) admits paradoxical towers and \(N\) is hypercentral or solvable of finite Prüfer rank.

**(e)** \(Q\) satisfies (b) in place of \(\Gamma\). The kernel has an increasing series of subgroups normal in \(\Gamma\), from \(1\) to \(N\), indexed by a countable ordinal and taking unions at limits. Every successive factor is abelian of finite torsion-free rank. Each of its torsion elements has finite orbit under conjugation by every finitely generated subgroup of \(\Gamma\).

It suffices that a finite-index subgroup of \(\Gamma\) satisfy any one of these conditions.

Here a growth bound means that the size of the word ball of radius \(n\ge1\) is at most \(C n^{b(r)}\). The constant \(C\) may depend on the generating list. The torsion-free rank of \(A\) is \(\dim_{\mathbb Q}(A\otimes_{\mathbb Z}\mathbb Q)\). Finite Prüfer rank means that a single bound suffices for the number of generators of every finitely generated subgroup. A group is hypercentral if its upper central series reaches the group, adjoining the center of the remaining quotient at each step and taking unions at limits.

Gardella, Geffen, Kranz and Naryshkin [GGKN23, Theorem 3.6] prove comparison for a direct product of a group admitting paradoxical towers with an arbitrary countable group. In (b) any infinite normal subgroup with towers suffices, in particular the first direct factor. The quotient cases face a different difficulty. A quotient can distinguish the moves \(g,h\) only when \(g^{-1}h\notin N\). Section 10 gives examples where (c) or (d) applies and neither (a) nor (b) applies.

**Theorem B (lifting from a factor).** Let \(\Gamma\) act minimally on \(K\) and let \(\rho:K\to Y\) be a continuous equivariant surjection onto an infinite space with \(Y\prec W\) for every nonempty open \(W\). Fix \(y\in Y\), write \(P=\rho^{-1}(y)\) and \(H=\operatorname{Stab}_\Gamma(y)\). Then \(K\prec V\) for every nonempty open \(V\) if any one of the following holds.

1. Some constant \(J\) works for every finite \(S\subset H\) in the following sense. There is a nonempty finite \(B\subset H\) with \(|B^{-1}SB|\le J|B|\).
2. The fiber \(P\) is a countable union of compact sets of finite covering dimension and the action of \(H\) on \(P\) is topologically amenable.
3. For each finite \(D\subseteq\Gamma\) there are \(t_i\in\Gamma\), \(i\ge1\), with the sets \(Dt_i y\) pairwise disjoint and the maps \(t_i:P\to K\) equicontinuous.

In particular the first alternative works for a locally finite stabilizer. The second applies to a single finite-dimensional fiber of a topologically amenable action on a space of arbitrary dimension.

**Theorem C (repeated quotient labels).** Let the action on \(K\) be minimal and let \(\pi:\Gamma\to Q\) be onto a nonamenable group. For nonempty open \(O\) put
\[
 m_\pi(O)=\min_F\ \max_{q\in Q}|F\cap\pi^{-1}(q)|,
 \qquad K=\bigcup_{f\in F} f^{-1}O,\quad F\subset\Gamma\text{ finite}.
\]
Either \(m_\pi(O)=1\) for every \(O\), or \(m_\pi(O)\) tends uniformly to infinity as \(\operatorname{diam}(O)\to0\). In the first case, if \(Q\) has towers and the action is topologically amenable on an infinite \(K\), it has comparison.

The minimum exists by minimality and compactness.

For a first example, think of a configuration of circles indexed by a free group. Shifts choose the circle being tested. Lamps rotate it. If the target asks the circle at the identity to lie in an open arc of length \(1/3\), three rotations of any one circle leave a value uncovered. Different shifts test independent circles, so using more shifts cannot fix this. Four rotations of a single circle work. Section 10.1 gives the action and the exact formula for every arc length.

The dichotomy is independent of the compatible metric. Sections 9–11 prove it and show that the second case is compatible with comparison. In the final example even the space and the quotient stay the same as we enlarge the acting group and pass from the second case to the first.

**Related results.** For many groups the absence of an invariant probability already has a consequence for the reduced crossed product. Lupini [Lup26, Theorem 5.1] shows that the unit of \(C(K)\rtimes_r\Gamma\) is then properly infinite if \(\Gamma\) acts on some Hausdorff space with two independent north–south elements, for instance if it is a nonabelian free group or a nonelementary hyperbolic group. A homomorphism with Zariski-dense image in some \(PSL_d(\mathbb R)\), \(d\ge2\), also suffices, and so does a coamenable subgroup with one of these properties [Lup26, Corollary 5.2]. The action on \(K\) need not be minimal, topologically free or topologically amenable. Under all three assumptions this was known for groups that contain a nonabelian free group [GGKN23, Theorem 3.9].

Comparison gives more. Suppose \(K\prec V\) with open sets \(U_i\) and moves \(g_i\). Take a partition of unity \(f_i\) subordinate to this cover. Write \(a_i=\sqrt{f_i}\) and let \(u_g\) be the unitary of \(g\). By covariance,
\[
 s=\sum_i u_{g_i}a_i=\sum_i (a_i\circ g_i^{-1})u_{g_i}.
\]
The coefficients on the left of the unitaries in the last sum vanish off the disjoint sets \(g_i U_i\subset V\). Thus the mixed terms of \(s^*s\) vanish. The diagonal terms sum to \(\sum_i a_i^2=1\). If \(K\) has at least two points and compares into every nonempty open set, take two disjoint nonempty open targets. The resulting isometries \(s,t\) satisfy \(s^*t=0\) by the same calculation. Hence the unit is properly infinite. The converse fails without topological amenability. The free group \(F_\infty\) has topologically free minimal Cantor actions with neither an invariant probability nor comparison [BP26, Theorem C], and Lupini's theorem applies to them.

The first version of a preprint by Naryshkin and Petrakos states comparison for topologically amenable actions of groups that contain a nonabelian free group and have *good subgroups* [NP24, Theorem 5.3]. These are subgroups \(\Lambda_1\le\Lambda_2\) with \(f\Lambda_1f^{-1}\subseteq\Lambda_2\) for all \(f\) in a given finite set and with further properties of their actions. Condition (b) of Theorem A also controls finitely many conjugates of a subgroup, under other hypotheses. Later versions of the preprint treat amenable groups only, and we do not use the theorem.

### 1.3. How the proofs fit together

Section 2 gives a greedy construction. At a point we count the moves still available and the earlier choices which could interfere. Section 3 shows how to use towers in a quotient. An interval measured at the destination determines which copy of the target to use. Sections 4–7 supply the group estimates for Theorem A. The two main difficulties are to choose the constants before the tower moves are known and to allow stabilizers. Section 8 proves Theorem B independently of those estimates. For Theorem C one can go directly to Section 9 and then read Section 3 for the implication to comparison.

**Formal verification.** Lean proofs accompany the numbered results and the examples. They use the arguments given here. Lean checks the formal statements and proofs. It does not read the manuscript.

## 2. Counting the choices lost at one step

A label means a separate copy of a target. Images in different copies may have the same coordinates. Consider moves \(b\) from a source \(j\) and \(d\) from a source \(i\). They can compete for the same place only when their labels agree. In that case a move \(d\) can block \(bx\) only by using the point \(d^{-1}bx\). This observation gives a test in which differences of moves are counted only once.

The next lemma is a version of [Nar22, Lemma 3.1] with labels on the targets. Compare also [GGKN23, Lemma 3.4].

**Lemma 1 (a greedy construction with labels).** Let \(A_j\subseteq U_j\) be compact sets inside open sets, for finitely many source indices \(j\). For each \(j\) there is a finite list of moves \(d\in D_j\subseteq\Gamma\), each with a target label \(\ell_j(d)\). For a fixed source the moves are distinct. Let \(C\subseteq O\) be compact inside an open target. Put
\[
    L_{ij}=\{d^{-1}b:d\in D_i,\ b\in D_j,\ \ell_i(d)=\ell_j(b)\}.
\]
If for each \(j\) and \(x\in A_j\)
\[
      \sum_i |\{g\in L_{ij}:gx\in U_i\}|
             < |\{b\in D_j: bx\in C\}|,                              \tag{4}
\]
there are finite open covers of the \(A_j\) inside \(U_j\) using the given moves into \(O\), with all images of the same target label pairwise disjoint.

There is also a version counting points. For every \(x\in A_j\) one may instead require
\[
     \sum_i |L_{ij}x\cap U_i|
     < \big|\{(\ell_j(b),bx): b\in D_j,\ bx\in C\}\big|.
\]
This counts a source point once for each source index and a destination once for each label. When some elements have fixed points the two tests can give very different bounds.

**Proof.** We count both ways at once. For a test point \(x\) take a \(\Gamma\)-set \(Y\), an equivariant map \(f:Y\to K\) and \(t\in Y\) with \(f(t)=x\). For (4) use \(Y=\Gamma\), \(t=1\), \(f(g)=gx\). For the point count use \(Y=K\), \(t=x\) and \(f\) the identity.

Process the pairs \((i,d)\) in a fixed order. Keep a closed remainder \(R_i\) inside an open \(P_i\) in each source, initially \(A_i\subseteq U_i\). In each label keep a compact \(C_\ell\) inside an open \(O_\ell\), initially \(C\subseteq O\). For \(x\in R_j\) count the distinct entries
\[
\begin{aligned}
 &(i,gt), &&g\in L_{ij},\quad f(gt)\in P_i,\\
 &(\ell_j(b),bt), &&b\in D_j,\quad f(bt)\in C_{\ell_j(b)}.
\end{aligned}
\]
The second count must exceed the first. Also every move contributing to the second count must still be unprocessed. Both conditions hold initially.

At \((i,d)\) put \(\ell=\ell_i(d)\). Choose an open piece \(W\) containing \(R_i\cap d^{-1}C_\ell\) with closure inside \(P_i\cap d^{-1}O_\ell\). Replace \(R_i\) by \(R_i\setminus W\) and \(O_\ell\) by \(O_\ell\setminus d\overline W\). At the same time set
\[
 P_i'=P_i\setminus d^{-1}C_\ell,\qquad
 C_\ell'=C_\ell\setminus dP_i,
\]
using the old \(P_i\). Then \(P_i'\) contains the new remainder and \(C_\ell'\) lies inside the new available target. The processed move can no longer contribute on the remainder.

For a remaining test point, a lost destination \((\ell,y)\) has \(y=bt\) and \(f(y)\in C_\ell\cap dP_i\). It removes the source entry \((i,d^{-1}y)\), since \(d^{-1}b\in L_{ij}\) and \(f(d^{-1}y)\in P_i\setminus P_i'\). The label is fixed, so this assignment is injective. Neither count increases and the strict inequality persists.

At the end there is no unprocessed move. A remaining point would have a positive second count, a contradiction. Removing the closed images at each step keeps images of the same label disjoint. \(\square\)

We use the finite shrinking lemma for normal spaces. Applied on a compact source to the traces of a finite open cover, it gives a closed refinement with the same indices, hence a compact shrinking.

Conversely, finitely many compact pieces whose images are disjoint inside an open set can be enlarged to open pieces. Choose disjoint open neighborhoods of their images inside the target and pull them back.

## 3. A quotient separates the labels

Assume that the action is minimal and topologically amenable, \(K\) is infinite, and \(\pi:\Gamma\to Q\) is onto with kernel \(N\). Suppose \(Q\) has tower bound \(p\). Every nonempty open set is infinite, since finitely many translates cover \(K\).

Fix a nonempty open \(V\). Choose a nonempty open \(O\) with \(p\) translates pairwise disjoint inside \(V\). Indeed zero translates impose no restriction. For the induction step take two disjoint nonempty open subsets of \(V\). Put the previously required translates of some open \(W\) in the first. Move a point of \(W\) into the second by minimality and intersect \(W\) with the inverse image of the second under this last move. This gives one more translate.

Choose a compact \(C\subset O\) with nonempty interior and use minimality to take a finite \(F\subset\Gamma\) with
\[
                   K=\bigcup_{f\in F} f^{-1}\operatorname{int} C.   \tag{5}
\]
In what follows a cover with labels in \(E\subseteq Q\) means a finite open cover of the indicated set with moves \(d\) into \(O\), such that \(\pi(d)\in E\) and the images for each fixed \(\pi(d)\) are pairwise disjoint.

**Proposition 2 (choice of lifts).** For the target \(O\) chosen above, either of the following suffices for \(K\prec V\).

1. There is a finite compact cover \(P_1,\ldots,P_J\) of \(K\) and a finite \(E\subset Q\) such that every \(aP_j\), \(a\in\Gamma\), admits a cover with labels in \(E\).
2. There is one compact neighborhood \(P\) of a point and a finite \(E\subset Q\) with the following property. Given \(h_1,\ldots,h_p\in\Gamma\), we can choose a common \(r\in Q\) and \(u_i\in\Gamma\) with \(\pi(u_i)=\pi(h_i)r\) so that each \(u_iP\) admits a cover with labels in \(E\).

In both alternatives \(E\) is chosen **before** the lifts. The open pieces and their moves may depend on the lifts. The second alternative lets us move several finite supports out of the way at once.

**Proof.** In the second alternative choose finitely many \(g_j\) for which \(P_j=g_jP\) cover \(K\). In the first use the given \(P_j\).

*Producing the source cover.* We need \(J\) families of towers simultaneously. Pick \(t_j\in Q\) with the \(Et_j\) pairwise disjoint. At each step only the finite sets \(E^{-1}Et_k\) for earlier \(k\) need be avoided. Apply (2) to \(\bigcup_j Et_j\) and set \(B_{ji}=t_jB_i\) and \(q_{ji}=q_it_j^{-1}\). Then
\[
    Q=\bigcup_{i=1}^p q_{ji}B_{ji}\quad\text{for each }j,\qquad
    eB_{ji}\quad(e\in E,\ j,i)\quad\text{are pairwise disjoint}.     \tag{6}
\]

In the first alternative choose \(a_{ji}\) lifting \(q_{ji}^{-1}\). In the second, for each fixed \(j\) lift \(q_{ji}^{-1}\) to \(h_i\) and use the hypothesis to get \(r_j,u_{ji}\). Set \(a_{ji}=u_{ji}g_j^{-1}\). Then
\[
           a_{ji}P_j=u_{ji}P,\qquad
           \pi(a_{ji})^{-1}=\pi(g_j)r_j^{-1}q_{ji}.
\]
Thus in either case the sets \(\pi(a_{ji})^{-1}B_{ji}\) cover \(Q\) for each \(j\). In the second case we have translated the entire cover on the left by one element. Take the postulated covers of the \(a_{ji}P_j\).

For each open piece \(U\) of the cover of \(a_{ji}P_j\) with move \(d\), take \(a_{ji}^{-1}U\) with move \(g=d a_{ji}\) and record the triple \((j,i,\pi(d))\). All these moves land in \(O\). Use (1) on this finite list of **composite** moves with
\[
 \delta=1/p-1/(p+1).
\]
Write \(\nu_x(H)=\mu_x(\pi^{-1}H)\). For a given \(x\) choose \(j\) with \(x\in P_j\), then \(i\) with \(\nu_x(\pi(a_{ji})^{-1}B_{ji})\ge1/p\) by the covering property. Choose a piece \(U\) containing \(a_{ji}x\). Since \(\pi(g)\) takes the tested set onto \(\pi(d)B_{ji}\), at \(y=gx\) we have
\[
 \nu_y\big(\pi(d)B_{ji}\big)>
 \nu_x\big(\pi(a_{ji})^{-1}B_{ji}\big)-\delta\ge 1/(p+1).           \tag{7}
\]

*Removing the labels.* Order the finitely many triples \(\lambda=(j,i,e)\), \(e\in E\), and set \(H_\lambda=eB_{ji}\). At \(y\) let
\[
            I_\lambda(y)=
            \left(\sum_{\rho<\lambda}\nu_y(H_\rho),
                  \sum_{\rho\le\lambda}\nu_y(H_\rho)\right).
\]
These intervals have continuous endpoints and are disjoint inside \([0,1]\) by (6). For the piece just found at each point, (7) implies that its interval contains at least one of the \(p\) numbers \(s/(p+1)\), \(1\le s\le p\). Indeed consecutive grid points are only \(1/(p+1)\) apart, strictly less than its length. For each such \(s\) restrict the piece by this strict condition at its destination and give it tag \(s\). These open restrictions still cover. If two images meet with the same tag, the intervals at the common point force the same triple. The chosen cover of \(a_{ji}P_j\) already separates images with that value of \(e\). Hence each tag gives disjoint images. Postcompose tag \(s\) with the corresponding move of \(O\) into \(V\). This proves \(K\prec V\) in both alternatives. \(\square\)

![Three disjoint open intervals of lengths 0.31, 0.40 and 0.29 contain the three successive quarter marks.](figures/intervals.png)
*Figure 1. At one destination with three available copies, each marked point belongs to just one interval. The strict length bound matters. An interval from one grid point to the next would contain no mark.*

For each triple \(\lambda\) the available tags depend only on the destination. Choosing the first available tag could destroy openness. Taking all strict restrictions avoids a discontinuous choice. When there is a cover of \(K\) by \(f^{-1}O\) with distinct quotient labels, the first alternative applies with \(P_1=K\). This will be used in Section 9.

## 4. A subgroup or a kernel of polynomial growth

We now assume the dynamical hypotheses of Theorem A and fix a nonempty open \(V\). The space must be infinite, since the uniform probability on a finite space is invariant.

### 4.1. Intersections of conjugate subgroups

**Proof of Theorem A(b).** Choose a compact \(C\subset V\) with nonempty interior and a finite \(F\subseteq\Gamma\) satisfying (5). Put \(S=F^{-1}F\). Choose \(H\) by (3) and let \(p\) be its tower bound.

Choose a finite subset \(T\) of the intersection in (3) with \(|T|=p|S|+1\) and the \(Ft\), \(t\in T\), pairwise disjoint. This is possible because each earlier \(t\) excludes only the finite set \(F^{-1}Ft\). Set \(D=FT\), \(L=D^{-1}D\). Each \(x\) has at least \(|T|\) moves in \(D\) into \(C\). Also \(L\subseteq HS\), since \(1\in S\) and \(t^{-1}st'=t^{-1}(st's^{-1})s\). Fix a representation \(l=h_l s_l\) of each \(l\in L\).

Use (2) on \(H\) for the finite set of \(h_l^{-1}\). Let \(R\) be a transversal with \(\Gamma=\bigsqcup_{r\in R}Hr\) and put \(A_i=B_i R\). Then \(\Gamma=\bigcup_i q_i A_i\). For fixed \(s\in S\), the sets
\[
                     l^{-1}A_i=s^{-1}h_l^{-1}B_iR
                     \qquad (s_l=s,\ 1\le i\le p)
\]
are pairwise disjoint. Indeed the \(h_l\) in this class are distinct, and extending the sets from \(H\) across distinct right cosets preserves disjointness.

Use (1) on \(L\) and the \(q_i^{-1}\), with \(\delta=(1/p-1/(p+1))/3\). Put
\[
 U_i=\{y:\mu_y(A_i)>1/(p+1)+\delta\}.
\]
The \(q_i U_i\) cover. Indeed at any \(x\) some \(\mu_x(q_i A_i)\ge1/p\), so \(\mu_{q_i^{-1}x}(A_i)>1/p-\delta>1/(p+1)+\delta\).

If \(lx\in U_i\), then \(\mu_x(l^{-1}A_i)>1/(p+1)\). For each \(s_l=s\) at most \(p\) pairs \((l,i)\) satisfy this condition. Therefore
\[
      \sum_i |\{l\in L:lx\in U_i\}|
           \le p|S|<|T|\le |\{d\in D:dx\in C\}|.
\]
Take compact \(P_i\subseteq q_i U_i\) covering \(K\). Apply Lemma 1 with (4) to \(q_i^{-1}P_i\subseteq U_i\) with the same list \(D\) and a single target label for every source, using \(V\) as the open target. Pull the covers back by the moves \(q_i^{-1}\) and compose the moves. This proves \(K\prec V\). \(\square\)

The proof uses no measure hypothesis beyond (1). It allows \(H\) and \(p\) to depend on \(S\). In particular a directed union of groups admitting towers satisfies (b). Choose a member containing all of \(S\), so every conjugate in (3) is that same member.

### 4.2. The growth estimate

**Proof of Theorem A(a).** Return to \(p,O,C,F\) as in Section 3. The purpose of the growth estimate is to verify the first alternative of Proposition 2. Formula (5) supplies at least one move per point. We first multiply the number of choices and then bound the number of differences with the same label.

*Locally finite kernel.* Put \(f=|F|\). First suppose \(N\) is locally finite. Take \(f+1\) elements \(t\) with distinct images in \(Q\), forming a set \(T\). Put \(A=FT\) and let \(M\) be the subgroup generated by \(A^{-1}A\cap N\). It is finite. Set \(D=AM\). Any equal-label difference in \(D^{-1}D\) lies in \(M\), since removing the two outside factors from \(M\) leaves an element of \(A^{-1}A\cap N\).

For fixed \(x\), choose \(s\in F\) with \(stmx\in C\) for each \((t,m)\in T\times M\). Recording the pair \((s,stm)\) recovers \(t\) by cancellation and projection, then recovers \(m\). Hence the number of successful moves times \(f\) is at least \((f+1)|M|\). This gives the strict inequality for \(P=U=K\). Taking \(E=\pi(D)\) gives the same cover for every translate of \(K\).

*Polynomial bounds depending on the number of generators.*

For each finite \(S\subseteq N\), consider all the orbits of \(\langle S\rangle\) on \(K\).

*Case 1. Each fixed list has a uniform bound on orbit sizes.*

Suppose that for every \(S\) there is \(B=B(S)\) with \(|\langle S\rangle x|\le B\) for every \(x\). The image of \(\langle S\rangle\) in the permutations of \(K\) is finite. To see this, number each orbit injectively in \(\{0,\ldots,B\}\). Record, for each point \(x\), its number and the tables by which the generators and their inverses move the numbers of that orbit. Fill unused entries arbitrarily. There are only finitely many such records.

Points with the same record give the same final number under any word, by induction on its letters. The permutation associated to a word is therefore determined by its final numbers at one representative of each record. Indeed, two words agreeing on those numbers send every \(x\) to the same number in its own orbit, and the numbering on that orbit is injective.

Pass to the image of \(\Gamma\) under \(g\mapsto(\pi(g),x\mapsto gx)\). The projection of this image onto \(Q\) has locally finite kernel. Any finite list in that kernel lifts to a finite \(S\subseteq N\), and we just proved that the permutations it generates form a finite group. Minimality is unchanged. The locally finite argument gives a labeled cover of \(K\) into \(O\). Lifting each move to \(\Gamma\) preserves both its label and its action. The first alternative of Proposition 2 applies to the original action.

*Case 2. One fixed list has arbitrarily large orbits.*

Here the crucial order of choices is to **fix \(S\) before choosing \(L\)**. Set
\[
 r=f^2+|S|,\qquad M_0=4^{b(r)+1},\qquad L=M_0 f+1 .
\]
Choose \(x_0\) and words \(w_1,\ldots,w_L\in\langle S\rangle\) with all \(w_i x_0\) distinct. The orbits need only have unbounded sizes. No single infinite orbit is required.

By continuity and the Hausdorff property there is an open neighborhood \(W\) of \(x_0\) with the \(w_iW\) pairwise disjoint. Translates of \(W\) cover \(K\) by minimality. Shrinking neighborhoods and using compactness gives a finite compact cover \(P_j\subseteq U_j\) with \(U_j\) open and \(U_j\subseteq a_jW\) for suitable \(a_j\in\Gamma\).

Fix \(j\) and an arbitrary translate \(aP_j\). Write \(c=aa_j\), \(v_i=cw_ic^{-1}\). The sets
\[
             v_i(aU_j)\subseteq c w_i W
                  \quad(1\le i\le L)                              \tag{8}
\]
are pairwise disjoint. Put
\[
 R=(F^{-1}F\cap N)\ \cup\ cSc^{-1}.
\]
This subset of \(N\) has at most \(r\) elements, and each \(v_i\) is a word in \(R\) and its inverses. Let \(B(n)\) be the word ball for \(R\). Choose \(l\ge1\) larger than every one of the \(L\) word lengths such that
\[
 |B(4l)|\le M_0 |B(l)|.
\]
Indeed, if this failed for every \(l\ge l_0\), iteration would give \(|B(4^k l_0)|>4^{k(b(r)+1)}|B(l_0)|\) for \(k\ge1\), contradicting the polynomial upper bound. The coefficient of that upper bound and the chosen radius may depend on \(j\) and \(a\).

Take \(D=FB(l)\). All labels lie in the fixed set \(E=\pi(F)\). For every \(x\) each \(m\in B(l)\) supplies some \(s\in F\) with \(smx\in C\). A fixed successful move occurs for at most \(f\) choices of \(m\), so the right side of (4) is at least \(|B(l)|/f\).

An equal-label difference \(g\) lies in \(B(2l+1)\). If \(gx\in aU_j\), the \(L\) products \(v_i g\) lie in \(B(4l)\), and all products obtained this way are distinct over the pairs \((i,g)\). Equality would place the common image of \(x\) in two of the disjoint translates in (8). Thus the indices agree and cancellation gives equal differences.

Consequently the left side of (4) is at most
\[
 \frac{|B(4l)|}{L}\ \le\ \frac{M_0|B(l)|}{L}
 \ <\ \frac{|B(l)|}{f}.
\]
Lemma 1 applies to \(aP_j\subseteq aU_j\). The compact cover and the labels were chosen before \(a\), as required. This proves Theorem A(a). \(\square\)

*Nilpotent kernels.* Here is a uniform bound by collecting letters. Compare [Zir14, Theorem 5.3]. Write \(Z_d\) for the \(d\)-th term of the upper central series. We show that the number of products of \(n\ge1\) letters of an alphabet in \(Z_d\) is at most \((n+1)^b\), with \(b\) depending only on \(d\) and the alphabet size. Level zero is immediate.

For a letter \(a\) and a finite \(Y\subseteq Z_d\), all \(a^jya^{-j}\), \(y\in Y\), \(j\ge0\), are words of length at most \((j+1)^d\) in a single alphabet in \(Z_d\) of size at most \(1+d|Y|\) containing \(1\). Indeed for \(d=0\) use \(\{1\}\). Otherwise put \(z_y=y^{-1}aya^{-1}\in Z_{d-1}\). Adjoin \(Y\) to the alphabet given by induction for the \(z_y\). In passing from \(j\) to \(j+1\) we append \(a^jz_ya^{-j}\), of length at most \((j+1)^{d-1}\). This gives the asserted bound.

For the step from \(d\) to \(d+1\), allow \(k+1\) letters in \(Z_{d+1}\) and \(r\) further letters in \(Z_d\). Induct on the number of higher letters, allowing arbitrary \(r\). The case of no higher letters is the bound for \(Z_d\). Move one higher letter \(a\) to the right wherever it occurs. Each remaining letter \(y\) becomes \(a^jya^{-j}\) for some \(0\le j\le n\). For these at most \(k+r\) letters, apply the preceding construction to their \(z_y\) in \(Z_d\). Thus at most \(1+d(k+r)\) new lower letters suffice, and each conjugate has length at most \((n+1)^{d+1}\) in the remaining letters and the new ones. Pad with identities to length \((n+1)^{d+2}\) for the whole prefix. There are at most \(n+1\) choices of the final power of \(a\). If the smaller alphabet of higher letters gives exponent \(b\) with the enlarged lower alphabet, the total is at most
\[
 ((n+1)^{d+2}+1)^b(n+1)\le(n+1)^{(d+3)b+1}.
\]
This proves the induction. For a nilpotent kernel use its class as the level, adjoin inverses and \(1\) to the given generators, and use \(n+1\le2n\).

For a finitely generated kernel of polynomial growth, each finite list of generators has bounded length in a fixed generating set of the kernel, so the exponent of the kernel works. For a locally finite kernel the exponent is zero.

### 4.3. Finite index

**Towers.** For an infinite group \(Q\) and a subgroup \(Q_0\) of finite index \(m\), the existence of paradoxical towers is equivalent in the two groups. Write \(Q=\bigsqcup_{r=1}^m c_r Q_0\).

Given finite \(E\subseteq Q_0\), apply (2) in \(Q\) to \(\bigcup_r E c_r^{-1}\). Choose \(r(i)\) with \(q_i^{-1}\in c_{r(i)}Q_0\). The bases \(c_{r(i)}^{-1}B_i\cap Q_0\) and moves \(q_i c_{r(i)}\) work in \(Q_0\). Indeed, a representation \(x=q_i b\) with \(x\in Q_0\) puts \(b\) in \(c_{r(i)}Q_0\), and disjointness follows from the enlarged test.

Conversely, given finite \(E\subseteq Q\), write \(e=c_{r(e)}h_e\) and put \(D=\{h_e:e\in E\}\). Choose \(t_1,\ldots,t_m\in Q_0\) with the \(Dt_s\) pairwise disjoint by avoiding finitely many choices at each step. Take towers in \(Q_0\) for their union. Use the bases \(t_sB_i\) and moves \(c_s q_i t_s^{-1}\) in \(Q\). The moved bases cover each coset. Intersections of test translates force the same \(r(e)\), then the same \(h_e t_s\) and \(i\), hence the same \(s\) and \(e\). This direction multiplies the tower bound by at most \(m\).

**Passing comparison up from finite index.** Suppose the conclusion of Theorem A holds for all actions satisfying its dynamical hypotheses for a finite-index subgroup \(\Gamma_0\le\Gamma\). It then holds for \(\Gamma\).

Put \(m=[\Gamma:\Gamma_0]\) and take a minimal closed nonempty \(\Gamma_0\)-invariant set \(P\subseteq K\). Such a set exists since every decreasing chain of nonempty closed invariant sets has nonempty intersection by compactness. The finitely many translates \(c_iP\) by left coset representatives cover \(K\), since their union is closed, nonempty and invariant. By Baire one translate has interior, so \(P\) has interior. Each point of \(P\) can be moved into that interior by \(\Gamma_0\). Hence \(P\) is clopen.

The restricted action on \(P\) is topologically amenable by pushing (1) to \(\Gamma_0\) using the coset map of Section 1. An invariant probability for this restriction would give one on \(K\) by averaging its translates over representatives of the left cosets.

Choose \(g\) with \(P\cap g^{-1}V\) nonempty. The space \(P\) is infinite, since it has no invariant probability. As in Section 3 take one nonempty open \(O\subseteq P\) with \(m\) disjoint \(\Gamma_0\)-translates \(v_iO\) inside \(P\cap g^{-1}V\). Compare \(P\) into \(O\) once by the subgroup hypothesis. For each piece \(U\) with move \(d\) use \(c_iU\) with move \(g v_i d c_i^{-1}\) on \(c_iP\). The source charts are open and may overlap. The destinations are disjoint. \(\square\)

For a subgroup of arbitrary index it suffices that its restricted action already satisfy a comparison theorem. Its moves are moves of the larger group. We will use this observation in Section 11.

## 5. Moving finite subsets of a kernel

Retain the dynamical hypotheses of Theorem A and the fixed nonempty open target \(V\). Throughout this section and Section 6 the quotient \(Q\) has tower bound \(p\). We keep \(O,C,F\) from Section 3 and put
\[
                     S=F^{-1}F\cap N,\qquad f_0=|F|.
\]
A difference of two moves in \(F\) lies in \(S\) precisely when their labels agree.

*Finite orbits.* For any normal subgroup of \(\Gamma\), the set of points whose orbit under that subgroup has at most \(b\) elements is closed and invariant. Indeed finitely many distinct images stay distinct on a neighborhood. By minimality either every orbit of the subgroup is infinite or all have the same finite size.

If the \(N\)-orbits have finite size \(b\), take \(P=U=K\) and choose \(b+1\) elements \(t\) of \(\Gamma\) with the sets \(\pi(Ft)\) pairwise disjoint. Use all moves \(ft\) with quotient labels. At each \(x\) every \(t\) supplies a destination in \(C\), with distinct labels for different \(t\). Differences for equal labels belong to \(N\), so there are at most \(b\) source points. The point version of Lemma 1 gives the first alternative of Proposition 2 for every lift since \(uK=K\). This proves \(K\prec V\) in this case.

### 5.1. A conjugation condition

For a subgroup \(A\leq N\) normal in \(\Gamma\) consider the following condition. For each pair of finite sets \(S\subseteq N,\ T\subseteq A\), there is a finite set \(Z\subseteq A\) such that, for any finite list \(h_i\in\Gamma\), one can choose a common \(r\in Q\) and \(u_i\in\Gamma\) with \(\pi(u_i)=\pi(h_i)r\) and
\[
         (u_i^{-1}s u_i)t(u_i^{-1}s u_i)^{-1}\in Z
         \qquad(s\in S,\ t\in T).
\]
The same \(Z\) must work before the list is known. For instance this holds if every \(t\in A\) has finite conjugacy class under \(N\).

**Lemma 3 (finite sets).** If \(A\) satisfies this condition and all \(A\)-orbits on \(K\) are infinite, then \(K\prec V\).

**Proof.** Choose \(x_0\) outside the boundaries of the fixed sets of all group elements, possible by Baire's theorem. Each group element fixing \(x_0\) therefore fixes some neighborhood pointwise. In particular a coincidence of two specified orbit points persists on a neighborhood of \(x_0\). Choose finite \(T\subset A\) with \(|T|=f_0^3+1\) and the \(t x_0\) distinct. Obtain \(Z\) for this \(T\) and the set \(S\) above. Write \(B=T^{-1}Z\).

Choose an open neighborhood \(U\) of \(x_0\) so that the \(tU\) are disjoint and, for each \(b,b'\in B\), either \(b^{-1}U\) and \(b'^{-1}U\) are disjoint or \(b'b^{-1}\) fixes \(U\) pointwise. Indeed when \(b^{-1}x_0=b'^{-1}x_0\) use the fixed-set condition, and otherwise separate their images of a small neighborhood. All tests are finite. Take a compact neighborhood \(P\subset U\) of \(x_0\).

Given \(h_1,\ldots,h_p\) as in Proposition 2, take \(r,u_i\) from the condition above. For a fixed \(u=u_i\), use \(D=FuTu^{-1}\), with labels \(\pi(d)\in E=\pi(F)\). Use \(uU\) as the open neighborhood of \(uP\). At \(x=uy\in uP\) each \(t\in T\) supplies a move \(fu t u^{-1}\) into \(C\). Record \(f\) along with the destination pair \((\pi(f),futy)\). This determines \(t\), since applying \(u^{-1}f^{-1}\) to the destination gives \(ty\in tU\) and those sets are disjoint. Thus at least \(|T|/f_0\) distinct pairs occur on the right.

For equal labels, the possible source points in \(uU\) have the form
\[
      u t^{-1}(u^{-1} s u)t' y
            =u b (u^{-1}s u)y,\qquad b\in B,\ s\in S .
\]
Indeed \(b=t^{-1}[(u^{-1}su)t'(u^{-1}su)^{-1}]\) lies in \(T^{-1}Z\). For a fixed \(s\) there is at most one such point in \(uU\). Indeed if \(b z,b' z\in U\) for \(z=(u^{-1}s u)y\), the neighborhoods \(b^{-1}U,b'^{-1}U\) meet and \(b'b^{-1}\) fixes \(b z\). Hence \(b z=b' z\). The left side counts at most \(|S|\le f_0^2\) points, strictly fewer than the right. The point version of Lemma 1 and Proposition 2 now give \(K\prec V\). \(\square\)

### 5.2. Restricted wreath products

**Proof of Theorem A(c).** Take \(A=N=G^{(I)}\), the group of finitely supported functions from \(I\) to \(G\), with \(Q\) permuting the coordinates. By the finite-orbit argument above we may suppose all \(N\)-orbits on \(K\) are infinite.

Let \(J_S,J_T\) be the finite unions of the supports of \(S,T\). Choose \(r\in Q\) with
\[
             rJ_T\ \cap\ \bigcup_i\pi(h_i)^{-1}J_S
                    =\varnothing .
\]
For completeness, a group acting on a set with all orbits infinite can move a prescribed finite set off any other finite set.

The closed convex hull of the translates of the first indicator in \(\ell^2(I)\) has a unique vector of least norm. Existence follows by taking a sequence with norms decreasing to the infimum. The parallelogram identity and the lower bound on the norm of each midpoint make this sequence Cauchy, and the same identity gives uniqueness. The minimizer is invariant and therefore zero, since every orbit is infinite. If every translate met the second set, inner product with the second indicator would be at least one throughout that hull.

Choose \(u_i\) with trivial lamp part and quotient \(\pi(h_i)r\). Then \(u_i T u_i^{-1}\) has support disjoint from \(S\), so its elements commute with \(S\), even for nonabelian lamp groups. Thus \(Z=T\) works in Lemma 3. This proves (c), including the ordinary restricted wreath product with \(I=Q\). \(\square\)

We can choose the common multiplier \(r\) after seeing every lift and still keep the covering property of the towers. We never ask for a bound on growth in a lamp group.

*Arbitrary coordinate orbits.* In fact the conclusion of (c) holds for every permutation action on \(I\). We may allow a larger \(Z\) in Lemma 3. For a pure shift \(u(q)=(1,q)\) put \(a_q=u(q)^{-1}su(q)\). For fixed \(s\in S,\ t\in T\) we have
\[
 (a_q t a_q^{-1})(j)=s(qj)t(j)s(qj)^{-1}.
\]
This equals the identity off the finite support of \(t\). On that support the list of values \(s(qj)\) has only finitely many possibilities, since \(s\) itself has finite range. Thus the set \(Z\) of these conjugates over all \(s,t,q\) is finite. For any list of lifts take \(r=1\) and \(u_i=u(\pi(h_i))\). The finite-orbit argument for \(N\) on \(K\) and Lemma 3 again give comparison. Section 4.3 gives the finite-index extension. For abelian lamps the conjugates equal \(t\) itself.

## 6. Conjugation on an abelian layer

The two estimates in this section differ in the choice of directions. In the first we must allow an arbitrarily long progression in a single direction chosen after the constant is fixed. In the second we must allow an arbitrary finite set of shifts. We shall use the same covering of a box in both arguments. For one direction the coordinates describe operators. For many directions they describe elements of the group modulo torsion.

### 6.1. One direction at a time

Let \(A\le N\) be abelian and normal in \(\Gamma\). Write \(A\) additively and put
\[
        A_{\mathbb Q}=\mathbb Q\otimes_{\mathbb Z} A,\qquad
        \eta(a)=1\otimes a.
\]
For \(h\in\Gamma\) let \(\alpha_h\) denote conjugation on \(A\) and \(L_h\) the induced operator on \(A_{\mathbb Q}\). Assume the following for each finitely generated subgroup \(H\le N\).

1. Each torsion element of \(A\) has finite orbit under conjugation by \(H\).
2. The space \(W=\operatorname{span}_{\mathbb Q}\{L_h:h\in H\}\) is finite-dimensional.

Both conditions hold if \(A\) has finite torsion-free rank and \(A[m]=\{a:ma=0\}\) is finite for each \(m\ge1\). Indeed each \(A[m]\) is invariant and the endomorphism space of \(A_{\mathbb Q}\) is then finite-dimensional. They also hold in arbitrary rank if \(N\) centralizes \(A\).

**Lemma 4 (one direction).** If \(A\) satisfies these two conditions and all \(A\)-orbits on \(K\) are infinite, then \(K\prec V\).

*Covering a projected box.* We first give the common estimate. For the moment let \(\alpha_s\), \(s\in S\), be any finite family of automorphisms of an abelian group \(A\), with induced rational operators \(L_s\). Assume each torsion element has finite orbit under the group they generate. Recall that \(\ker\eta\) is the torsion subgroup, since localization at the nonzero integers kills precisely the elements annihilated by some nonzero integer.

Fix rational linear maps \(U_s\) on \(\mathbb Q^r\). There is an integer \(J\ge1\) with the following property. Let \(e:\mathbb Q^r\to A_{\mathbb Q}\) be linear and \(Z\subseteq A\) finite, with
\[
         L_s e=eU_s\quad(s\in S),\qquad \eta(Z)\subseteq e(\mathbb Q^r).
\]
Then some nonempty finite symmetric \(B\subseteq A\) satisfies
\[
                     |Z-B+\alpha_s(B)|\le J|B|\qquad(s\in S).
\]
The constant is independent of \(e\) and \(Z\). The map \(e\) may have a kernel.

Write \(I_R=\{x\in\mathbb Z^r:|x_i|\le R\text{ for all }i\}\). Choose a positive integer \(d\) making all \(dU_s\) integral. Let \(M\) be the sum of the absolute values of all entries of these matrices and put \(a=M+2\). For \(x,y,w\in I_R\) and \(R\ge1\) integral,
\[
                   d(x-y+U_sw)\in I_{adR},
\]
since each coordinate has absolute value at most \(2dR+MR\).

Partition the vectors \(v\) with \(dv\in I_{adR}\) by recording, in each coordinate, the pair
\[
             \left(n_i\bmod d,\ \left\lfloor n_i/(dR)\right\rfloor\right),
             \qquad n_i=dv_i.
\]
Use nonnegative remainders. The first entry has \(d\) possibilities and the second lies between \(-a\) and \(a\). In one cell any two numerators in the same coordinate differ by a multiple of \(d\) of absolute value at most \(dR\). Hence differences of vectors in the same cell belong to \(I_R\). Take \(J=(d(2a+1))^r+1\).

Now choose \(e,Z\). For each \(z\in Z\) take \(x_z\) with \(e(x_z)=\eta(z)\). Clear the denominators of all \(x_z\) by a positive integer \(\lambda\) and take \(R\ge1\) integral with \(\lambda x_z\in I_R\). This second choice of denominator does not affect \(J\). Put \(q=\lambda\eta\) and choose a lift under \(q\) of every point of
\[
                         e(I_R)\cap q(A).
\]
Adjoin the negatives of these lifts to obtain \(D\). Its image is still the displayed set, which contains zero.

For each \(s\) and each \(t\in P_s=Z-D+\alpha_s(D)\), choose a representation \(t=z-b+\alpha_s(b')\) and choose \(y,w\in I_R\) with \(q(b)=e(y)\), \(q(b')=e(w)\). Then
\[
       q(t)=e(v_t),\qquad v_t=\lambda x_z-y+U_sw,\qquad dv_t\in I_{adR}.
\]
Choose one \(t_0\) from each occupied cell of the chosen \(v_t\), giving a set \(F_s\) of size at most \(J\). For \(t\) in that cell, \(q(t-t_0)\in e(I_R)\cap q(A)\). Thus \(t-t_0-b_0\) is torsion for some \(b_0\in D\), since \(\ker q=\ker\eta\). This is why it suffices to choose just one preimage \(v_t\) for each \(t\).

Take all torsion elements of \(\bigcup_s(P_s-F_s-D)\). Their orbits together generate a finite invariant subgroup \(T\), since a finite set of commuting torsion elements generates a finite group. Set \(B=D+T\). It is nonempty, finite and symmetric, and
\[
               Z-B+\alpha_s(B)\subseteq P_s+T
                         \subseteq F_s+D+T=F_s+B.
\]
This proves the estimate. In dimension zero the box has just one point and the same proof applies.

*Application to a progression.* Return to conjugation and fix a finite \(S\subseteq N\) with \(H=\langle S\rangle\). Choose coordinates on \(W\) from condition 2, identifying it with \(\mathbb Q^r\). Left composition by \(L_s\) preserves \(W\) since \(L_sL_h=L_{sh}\). Its matrices \(U_s\) determine \(J\) before we choose \(c\in A\) or the length \(l\). For \(e(w)=w\eta(c)\) we have \(L_se=eU_s\). Since the identity operator lies in \(W\), evaluation sends \(j\,\mathrm{id}\) to \(\eta(jc)\). The estimate therefore applies to \(Z=\{jc:0\le j<l\}\). In multiplicative notation it gives
\[
                     |Z B^{-1}sB|\le J|B|\qquad(s\in S),
\]
as right multiplication by \(s^{-1}\) turns the product into the sumset above.

*Conjugation modulo multiples.* Each \(H\)-orbit in \(A/mA\) is finite for \(m\ge1\). Fix \(c\in A\) and consider the additive subgroup
\[
                       M=\{w\in W:w\eta(c)\in\eta(A)\}.
\]
The quotient \(M/mM\) is finite. Indeed, \(m^r+1\) representatives of distinct classes would generate a finitely generated torsion-free group \(U\) of rank at most \(r\), since a rational dependence clears to an integral one. They would remain distinct modulo \(mU\), whereas \(U\) is free abelian and \(|U/mU|\le m^r\).

For \(h\in H\) we have \(L_h\eta(c)=\eta(\alpha_h c)\), so \(L_h\in M\). In every class occupied by these operators choose one \(L_g\), and collect the corresponding \(\alpha_g c\) together with \(c\) in a finite set \(D\). If \(L_h-L_g=mw\) with \(w\in M\), take \(a\in A\) with \(\eta(a)=w\eta(c)\). Then \(\alpha_h c-\alpha_g c-ma\) is torsion.

Every \(f\in D\) belongs to the orbit, so for each \(s\in S\cup S^{-1}\) choose a relation
\[
              \alpha_s f=f'+t_{s,f}+ma_{s,f},\qquad f'\in D,
\]
with \(t_{s,f}\) torsion. The orbits of just these finitely many errors generate a finite invariant subgroup \(T\). Each generator and inverse now carries \(D+T+mA\) into itself. Induction on word length puts the entire orbit of \(c\) in this set, giving the assertion.

### 6.2. When a long progression acts freely at a point

**Proof of Lemma 4.** We give the proof also for a layer above finite orbits, as needed in Section 7. Suppose \(M\trianglelefteq\Gamma\) lies in \(N\) and every \(M\)-orbit has size \(b<\infty\). Write
\[
       \rho:\Gamma\longrightarrow R=\Gamma/M,\qquad
       \pi=\psi\rho,\qquad \psi:R\longrightarrow Q.
\]
Assume that \(A\trianglelefteq R\) lies in \(\ker\psi\), is abelian and satisfies the two conditions of Section 6.1 relative to \(R,\ker\psi\). Assume every orbit of \(L=\rho^{-1}(A)\) on \(K\) is infinite. Taking \(M=1\) gives the lemma.

*Counting pairs.* For a homomorphism \(\rho\) and a finite set \(D\subseteq\Gamma\) put
\[
      R_x(D,U)=\{(\rho(g),gx):g\in D,\ gx\in U\}.
\]
We may count these pairs in Lemma 1. Act on \(R\times K\) by \(g(r,y)=(\rho(g)r,gy)\), starting at \((1,x)\). Membership in the open and compact sets is tested on the second coordinate. At the step with move \(d\), each lost destination pair for its label gives a lost source pair by applying \(d^{-1}\) to the pair. This is injective, just as in Section 2. On the right we may drop the target label from the count to get a lower bound. The open pieces are all in \(K\).

Each value of \(\rho(g)\) contributes at most \(b\) pairs, since all corresponding destinations belong to a single \(M\)-orbit. Conversely, one lift per element of a finite \(B\subseteq R\) gives a set \(T\) with \(|R_x(T,K)|=|B|\), even if some destinations agree. For the return set \(F\) of Section 5,
\[
               |R_x(T,K)|\le |F|\,|R_x(FT,C)|.
\]
Indeed each pair on the left can be sent into \(C\) by some \(f\in F\). Keeping \(f\) together with the resulting pair recovers the original one.

*The separated list.* Use \(S=F^{-1}F\cap N\) and take \(J\) from Section 6.1 for \(\rho(S)\). Put
\[
                    l=|F|\,|S|Jb+1,\qquad m=l!.
\]
First suppose some \(h\in L\) and \(x_0\in K\) satisfy \(h^m x_0\ne x_0\). Then \(w_j=h^j\), \(0\le j<l\), give distinct \(w_jx_0\), since any positive period less than \(l\) divides \(m\). Take an open neighborhood \(U\) of \(x_0\) with the \(w_jU\) pairwise disjoint and a compact neighborhood \(P\subset U\).

For any \(u\in\Gamma\) put \(c_j=uw_ju^{-1}\) and \(Z=\{c_j:0\le j<l\}\). Since \(A\) is normal in \(R\), the image \(\rho(Z)\) is a progression in \(A\) along \(\rho(uhu^{-1})\). Choose \(B\subseteq A\) nonempty and finite with
\[
               |\rho(Z)B^{-1}\rho(s)B|\le J|B|\qquad(s\in S)
\]
and lift it to \(T\subseteq L\) as above. Use \(D=FT\) on \(uP\subseteq uU\) with labels \(\pi(d)\in E=\pi(F)\).

Differences of moves with equal labels belong to \(\bigcup_{s\in S}T^{-1}sT\). For fixed \(s\), applying each \(c_j\) to the pairs from \(T^{-1}sT\) in \(uU\) gives \(l\) disjoint copies, since \(c_j uU=uw_jU\). Within each copy we can cancel \(c_j\). Thus
\[
       l\,|R_x(T^{-1}sT,uU)|
          \le |R_x(ZT^{-1}sT,K)|\le bJ|B|.
\]
Summing over \(s\), the source count is at most \(|S|bJ|B|/l<|B|/|F|\), whereas the destination count is at least \(|B|/|F|\). Lemma 1 gives the required cover into \(O\). Both \(P\) and \(E\) were fixed before \(u\), so Proposition 2(2) applies with \(r=1\) and \(u_i=h_i\).

### 6.3. When the action has bounded exponent on the layer

Otherwise every \(h^m\), \(h\in L\), fixes every point. Replace the first coordinate in our count by the composite
\[
         \rho'=\sigma\rho,\qquad \sigma:R\longrightarrow R/mA.
\]
The subgroup \(mA\) is normal and contained in \(\ker\psi\). The kernel of \(\rho'\) has exactly the old \(M\)-orbits. Indeed if \(\rho(g)=a^m\) with \(a\in A\), lift \(a\) to \(h\in L\). Then \(g(h^m)^{-1}\in M\) has the same action on \(K\) as \(g\). The reverse inclusion follows from \(M\le\ker\rho'\).

The abelian group \(A'=\sigma(A)\) has exponent dividing \(m\). By Section 6.1 each orbit in \(A'\) under conjugation by \(\langle\rho'(S)\rangle\) is finite, since words lift to \(\langle\rho(S)\rangle\). Now take \(l'=|F|\,|S|b+1\) elements \(w_j\in L\) with distinct images of one point. For any \(u\), form \(Z\) from this list as before. The orbits of \(\rho'(Z)\) generate a finite invariant subgroup \(B\le A'\). Hence
\[
                 \rho'(Z)B^{-1}\rho'(s)B\subseteq B\rho'(s)
                          \qquad(s\in S).
\]
Every lift of \(B\) lies in \(L\), as \(\ker\sigma\le A\). The preceding count with \(\rho',l'\) and multiplier \(1\) gives the strict inequality again. This proves Lemma 4. \(\square\)

### 6.4. Many directions at the same time

When the towers lie in a subgroup of \(Q\), we shall need one set \(B\) for a finite collection of shifts chosen after all the tower moves have been lifted.

**Lemma 5 (arbitrary finite sets).** Let \(A\) be an abelian group of finite torsion-free rank and let \(\alpha_s\), \(s\in S\), be a nonempty finite family of automorphisms of \(A\). Suppose that every torsion element has finite orbit under the group they generate. There is a constant \(J\) such that for every finite \(Z\subseteq A\) there is a nonempty finite symmetric \(B\subseteq A\) satisfying
\[
                     |Z-B+\alpha_s(B)|\le J|B|
                     \qquad(s\in S).
\]

**Proof.** Choose coordinates on \(A_{\mathbb Q}\) itself, writing \(f:A\to\mathbb Q^r\) for \(\eta\) in these coordinates. The induced matrices \(U_s\) satisfy \(f\alpha_s=U_sf\). In the box argument of Section 6.1 the projection is now the identity. Scale the vectors \(f(z)\) into \(I_R\), lift \(I_R\cap\lambda f(A)\), and take the same cell representatives and invariant torsion subgroup. Every finite \(Z\) is allowed, and the matrices determine \(J\) before \(Z\) is given. \(\square\)

## 7. Passing through a normal series

When all orbits of one term have the same finite size \(b\), each move modulo that term can give at most \(b\) destinations at a point. We use this bound to pass to the next term while keeping the action on \(K\). With towers in a subgroup of \(Q\) we must control all differences of return moves, including those whose labels differ. This accounts for the stronger conjugation hypothesis in Theorem A(e).

### 7.1. A subgroup in the quotient

Suppose \(\Gamma\) acts as in Theorem A, \(\pi:\Gamma\to Q\) is onto and \(N=\ker\pi\). Fix \(V\) as before. The subgroup of \(Q\) used in the next proposition need not satisfy (3).

**Proposition 6 (towers in one subgroup).** Suppose \(Q\) contains a subgroup \(H\) with tower bound \(p\). Let \(A\le N\) be abelian, normal in \(\Gamma\), of finite torsion-free rank, with every torsion element having finite conjugacy orbit under each finitely generated subgroup of \(\Gamma\). If all \(A\)-orbits on \(K\) are infinite, then \(K\prec V\).

**Proof.** As in Section 6.2 let \(M\trianglelefteq\Gamma\) lie in \(N\) with orbits of size \(b<\infty\), and write \(\pi=\psi\rho\) with \(\rho:\Gamma\to R=\Gamma/M\). We prove the result for \(A\trianglelefteq R\) contained in \(\ker\psi\), with the stated algebraic hypotheses in \(R\) and with \(L=\rho^{-1}(A)\) having infinite orbits on \(K\). Again take \(M=1\) for the statement above.

Choose a compact \(C\subset V\) with nonempty interior and a finite \(F\) as in (5). Use \(S=F^{-1}F\). Apply Lemma 5 to conjugation by \(\rho(S)\) on \(A\) to fix \(J\), and put
\[
                        l=|F|\,|S|pJb+1 .
\]
Choose \(w_1,\ldots,w_l\in L\) taking a point \(x_0\) to distinct points. Find an open neighborhood \(U\) of \(x_0\) with the \(w_kU\) pairwise disjoint. By minimality each point has a compact neighborhood inside some translate of \(U\). Choose finitely many of these neighborhoods covering \(K\), and denote the corresponding open translates by \(U_j=a_jU\).

*Choosing all the shifts.* Choose distinct \(t_j\in H\) and apply (2) in \(H\) to \(\{t_j\}\), obtaining \(B_i,q_i\) for \(1\le i\le p\). Write \(Q=\bigsqcup_{r\in\mathcal R}Hr\) and set
\[
            D_{ji}=t_jB_i\mathcal R,\qquad q_{ji}=q_it_j^{-1}.
\]
The sets \(D_{ji}\) are pairwise disjoint by (2) on each right coset. For each \(j\) the sets \(q_{ji}D_{ji}\) cover \(Q\). Lift \(q_{ji}^{-1}\) to \(u_{ji}\in\Gamma\). Form the finite set \(Z\subseteq L\) of all
\[
               c_{jik}=(u_{ji}a_j)w_k(u_{ji}a_j)^{-1}.
\]
Normality gives the inclusion in \(L\). For fixed \(j,i\) these elements send \(u_{ji}U_j\) into the disjoint sets \(u_{ji}a_jw_kU\).

*The two bounds.* Apply Lemma 5 to \(\rho(Z)\), now that the lifts are known. It gives a finite nonempty \(B\subseteq A\) with
\[
                  |\rho(Z)B^{-1}\rho(s)B|\le J|B|\qquad(s\in S).
\]
Take one lift in \(L\) of each member of \(B\) to obtain \(T\subseteq L\). We record the bounds in a form that will also apply in Section 7.3. For every \(x\) and \(s\in S\) we have
\[
          |R_x(T,K)|\ge u,\qquad
          |R_x(ZT^{-1}sT,K)|\le v,\qquad
          |F|\,|S|pv<lu.
\]
Indeed Section 6.2 gives \(u=|B|\) and \(v=bJ|B|\), and the strict inequality follows from the choice of \(l\).

*Counting the sources.* Set \(D=FT\), \(\Delta=D^{-1}D\) and
\[
               \delta=\tfrac13\big(1/p-1/(p+1)\big).
\]
Use (1) on \(\Delta\) and all \(u_{ji}\), writing \(\nu_x(E)=\mu_x(\pi^{-1}E)\) for \(E\subseteq Q\). Take as open sources
\[
             W_{ji}=u_{ji}U_j\cap
                    \{y:\nu_y(D_{ji})>1/(p+1)+\delta\}.
\]
The \(u_{ji}^{-1}W_{ji}\) cover \(K\). Indeed, given \(x\in U_j\), some \(q_{ji}D_{ji}\) has \(\nu_x\)-mass at least \(1/p\). By (1) the mass of \(D_{ji}\) at \(u_{ji}x\) exceeds \(1/p-\delta>1/(p+1)+\delta\).

Fix \(x\) and \(s\in S\). If \(g\in T^{-1}sT\) and \(gx\in W_{ji}\), then \(\pi(g)=\pi(s)\) and
\[
                       \nu_x(\pi(s)^{-1}D_{ji})>1/(p+1).
\]
The sets in this inequality are pairwise disjoint for fixed \(s\), so at most \(p\) pairs \((j,i)\) occur. For each of them the \(c_{jik}\) give \(l\) disjoint copies of the pairs counted in \(W_{ji}\), just as in Section 6.2. Thus
\[
        l\,|R_x(T^{-1}sT,W_{ji})|
                    \le |R_x(ZT^{-1}sT,K)|\le v.
\]
Summing first over the indices that occur for each \(s\), and using \(\Delta=\bigcup_{s\in S}T^{-1}sT\), gives
\[
          \sum_{j,i}|R_x(\Delta,W_{ji})|
               \le |S|pv/l < u/|F|\le |R_x(D,C)|.
\]
The last inequality is the return estimate of Section 6.2. The number of open translates \(U_j\) has dropped out of the bound.

Shrink the cover by \(u_{ji}^{-1}W_{ji}\) to a compact cover \(P_{ji}\). Apply Lemma 1 to \(u_{ji}P_{ji}\subseteq W_{ji}\) with common moves \(D\), a single target label and \(C\subset V\). Pull the pieces back by the \(u_{ji}\) and compose the moves with them. This proves \(K\prec V\). \(\square\)

### 7.2. Finite orbits and their quotient

We need two further counts on \(K\). The first treats the successor in Theorem 7 governed by the condition of Section 5.1. The second finishes the argument when the entire kernel has finite orbits.

*Lemma 3 above finite orbits.* Suppose \(Q\) itself has towers. Keep \(\rho,\psi,M,b\) as in Section 6.2, but now let \(A\le\ker\psi\) be normal in \(R\) and satisfy Section 5.1 there. Suppose \(L=\rho^{-1}(A)\) has infinite orbits. Take \(O,C,F,S\) as in Section 5, so \(S=F^{-1}F\cap N\). At the point \(x_0\) chosen by Baire's theorem in Lemma 3, take \(T\subset L\) with the \(tx_0\) distinct and \(|T|>b|F|^3\).

Apply the conjugation condition in \(R\) to \(\rho(S),\rho(T)\) and lift the resulting finite set to \(Z\subseteq L\). Shrink \(U\) about \(x_0\) as in Lemma 3, using \(T^{-1}Z\). Thus the \(tU\) are disjoint and for each \(z\in K\) at most one point of \((T^{-1}Z)z\) belongs to \(U\). Take a compact neighborhood \(P\subset U\).

Given a list \(h_i\) from Proposition 2(2), apply the conjugation condition to \(\rho(h_i)\) and lift the resulting elements to \(u_i\in\Gamma\). They have the required common right shift in \(Q\). Fix \(u=u_i\) and use the moves \(FuTu^{-1}\) with labels in \(\pi(F)\). At \(uy\in uP\) the proof of Lemma 3 gives at least \(|T|/|F|\) distinct labeled destinations in \(C\).

For an equal-label difference \(g\) there are \(s\in S,\ t,t'\in T\) with \(gu=ut^{-1}at'\), where \(a=u^{-1}su\). Choose \(z\in Z\) with \(\rho(z)=\rho(at'a^{-1})\). Then
\[
                  gu=ut^{-1}za k,\qquad k=(za)^{-1}at'\in M.
\]
The choice of \(s\) and \(ky\in My\) determines \(a(ky)\). At most one of its translates by \(T^{-1}Z\) lies in \(U\), so at most one point \(g(uy)\) lies in \(uU\). Thus the source count is at most \(b|S|\le b|F|^2<|T|/|F|\). The point version of Lemma 1 and Proposition 2(2) give comparison.

*When \(N\) has finite orbits.* Suppose \(Q\) satisfies Theorem A(b), as it does in particular when \(Q\) itself has towers. Let the common \(N\)-orbit size be \(b\). Choose \(C\subset V\) and \(F\) as in (5). Set \(E=\pi(F)\), \(S=E^{-1}E\). Choose \(H\le Q\) by (3) for \(S\), with tower bound \(p\). Take
\[
                        n=bp|S|+1
\]
elements \(t_j\) of the infinite intersection in (3) with the \(Et_j\) disjoint, avoiding the finitely many forbidden elements at each choice. Lift them to \(v_j\in\Gamma\) and set \(D=\bigcup_j Fv_j\), \(\Delta=D^{-1}D\). Use \(\pi\) for the first coordinate in \(R_x\). For each \(x\), each \(j\) gives a return \(fv_jx\in C\), with different first coordinates for different \(j\). Hence \(|R_x(D,C)|\ge n\).

We have \(\pi(\Delta)\subseteq HS\), since \(1\in S\) and \(t_j^{-1}st_k=t_j^{-1}(st_ks^{-1})s\). Choose one expression \(z=h_zs_z\) for each \(z\in\pi(\Delta)\). As in Section 4.1, use (2) in \(H\) for the \(h_z^{-1}\) and extend along right cosets. We get \(A_i\subseteq Q,\ q_i\in H\) with \(Q=\bigcup_i q_iA_i\) and the sets \(z^{-1}A_i\) pairwise disjoint over the pairs \((z,i)\) for fixed \(s_z\).

Lift \(q_i^{-1}\) to \(u_i\) and use (1) on these lifts and \(\Delta\), with \(\delta,\nu_x\) as in Section 7.1. Put \(W_i=\{y:\nu_y(A_i)>1/(p+1)+\delta\}\). Again the \(u_i^{-1}W_i\) cover \(K\). If \(g\in\Delta\) and \(gx\in W_i\), then \(\nu_x(\pi(g)^{-1}A_i)>1/(p+1)\). Thus at most \(p|S|\) pairs \((\pi(g),i)\) occur for fixed \(x\). Each contributes at most \(b\) destinations. It follows that
\[
                  \sum_i |R_x(\Delta,W_i)|\le bp|S|<|R_x(D,C)|.
\]
Shrink the cover and apply Lemma 1 with one target label as in Section 7.1. This gives \(K\prec V\).

*The orbit space.* Suppose \(M\trianglelefteq\Gamma\) has constant finite orbit size \(b\). The action on \(Y=K/M\) inherits the dynamical hypotheses of Theorem A, and comparison on \(Y\) implies comparison on \(K\), even for \(M\) infinite. The series argument uses the preceding counts directly.

The projection \(\tau:K\to Y\) is open, since the saturation of an open set is a union of translates. Normality makes \(\rho(g)\tau(x)=\tau(gx)\) well defined for \(\rho:\Gamma\to R=\Gamma/M\). The action is continuous by the quotient topology and minimal by density of the original orbits.

Choose pairwise disjoint open neighborhoods of the \(b\) points over \(y\). Over the intersection of their images each fiber meets each neighborhood exactly once, since it has size \(b\). Openness makes the inverse branches continuous, giving a finite covering. To separate \(y\) from another point, include a lift of the latter when choosing the disjoint neighborhoods. The image of the extra neighborhood misses the common intersection, since every point above that intersection lies in one of the first \(b\) neighborhoods. Thus \(Y\) is Hausdorff. It is compact by continuity and second countable by openness of \(\tau\), hence metrizable.

For finite tests in \(R\), take one lift per test, use (1) and push the probabilities to \(R\) by summing on cosets. This contracts the norm and intertwines translations. Average the resulting probabilities over each fiber of \(\tau\). The local branches give continuity, and translation bijects fibers, so each error is bounded by the average of \(b\) errors smaller than the prescribed tolerance. This proves topological amenability on \(Y\).

To see that \(Y\) has no invariant probability, use the separation argument of Section 8.6. It gives a finite sum of continuous real coboundaries \(f(x)-f(g^{-1}x)\) strictly above \(1/2\) on \(K\). Summing over each fiber sends a coboundary to a coboundary on \(Y\), by continuity of the branches and equivariance. An invariant probability on \(Y\) would therefore integrate a strictly positive function to zero.

Without the assumption excluding invariant probabilities, any invariant probability \(\mu\) on such a quotient lifts to one on \(K\). The positive functional
\[
       f\longmapsto\int_Y b^{-1}\sum_{\tau(x)=y} f(x)\,d\mu(y)
\]
takes \(1\) to \(1\), so the Riesz representation theorem gives a probability. Testing functions pulled back from \(Y\) gives pushforward \(\mu\), and translation of the fibers gives invariance.

Under the hypotheses of Theorem A, \(Y\) is infinite since otherwise its uniform probability would be invariant. If \(Y\) has comparison, lift each comparison move to \(\Gamma\). For \(y\in Y\) and any finite \(D\subseteq\Gamma\), choose \(t_i y\) successively in the infinite orbit, avoiding the finitely many earlier \(D^{-1}Dt_jy\). The \(Dt_i y\) are pairwise disjoint. All maps from the finite discrete fiber into \(K\) form an equicontinuous family. Theorem B(3), proved independently in Section 8, now gives comparison on \(K\).

### 7.3. The first infinite orbit may occur at a limit

Suppose \(H\le Q\) has tower bound \(p\). Choose \(C\subset V\), \(F\) as in (5) and put \(S=F^{-1}F\). We claim that a single normal subgroup \(M\le N\) of \(\Gamma\) with constant finite orbit size
\[
                            b>|F|\,|S|p
\]
suffices for \(K\prec V\).

Take \(l=b\) and choose \(b\) elements of \(M\) taking one point to distinct points. Form the open cover, towers, lifts and \(Z\subseteq M\) as in Section 7.1. Use the trivial homomorphism for the first coordinate of \(R_x\), so that only points are counted. There is a single finite \(T\subseteq M\) with \(Tx=Mx\) for all \(x\). Indeed at each point choose \(b\) elements giving distinct images. They still give distinct images on a neighborhood and so exhaust every orbit there. Take the union of the lists from a finite subcover.

Now \(|R_x(T,K)|=b\). Also \(ZT^{-1}sT\subseteq Ms\) by normality, so \(|R_x(ZT^{-1}sT,K)|\le b\). These are the two bounds of Section 7.1 with \(u=v=b\), and \(|F|\,|S|pb<b^2\). The same construction of the probabilities and the count of the sources prove the claim.

Here is how the claim handles a union of a chain. For a normal subgroup \(L\le N\) of \(\Gamma\), consider the assertion
\[
       K\prec V\quad\text{or all }L\text{-orbits have one finite size}.
\]
Suppose it holds for every member of a nonempty chain with union \(L\). By Section 5 we need only treat the case of infinite \(L\)-orbits. Choose \(|F|\,|S|p+1\) elements giving distinct images of a point. One member of the chain contains the entire list, by taking the larger of two members successively. Its assertion either gives comparison already or supplies a common finite orbit size \(b>|F|\,|S|p\). The claim gives comparison in the latter case too.

### 7.4. The series argument

**Theorem 7 (two forms of the series argument).** Suppose that the dynamical hypotheses of Theorem A hold. Let \(\pi:\Gamma\to Q\) be onto and \(N=\ker\pi\). Let \((N_\alpha)_{\alpha\le\lambda}\) be an increasing series from \(1\) to \(N\), indexed by a countable ordinal, with all terms normal in \(\Gamma\) and unions at limits. Either of the following sets of conditions suffices for comparison.

1. \(Q\) admits towers. At every successor step, in the groups
\[
 \Gamma'=\Gamma/N_\alpha,\quad N'=N/N_\alpha,\quad A=N_{\alpha+1}/N_\alpha,
\]
the subgroup \(A\) satisfies the condition in Section 5.1 or the two conditions in Section 6.1, relative to \(\Gamma',N'\).
2. \(Q\) satisfies Theorem A(b), and the factors satisfy the assumptions of Theorem A(e).

**Proof.** In both cases \(Q\) satisfies (3), taking the whole of \(Q\) in the first case. In particular we can choose one subgroup of \(Q\) with towers by testing (3) on \(\{1\}\).

Prove the assertion of Section 7.3 for each \(N_\alpha\) by transfinite induction. It starts with orbit size one, and the chain argument gives the limit step. At a successor suppose the preceding term \(M=N_\alpha\) has orbits of size \(b<\infty\), since otherwise we already have comparison. If the next term has finite orbits, they all have the same size by Section 5. Otherwise its orbits are all infinite. It is precisely the preimage of \(A\) under \(\Gamma\to\Gamma'\).

In case 1 use Lemma 3 above finite orbits from Section 7.2 or the form of Lemma 4 proved in Sections 6.2–6.3. In case 2 any finite list of generators in \(\Gamma'\) lifts to a list in \(\Gamma\). The subgroup generated by these lifts maps onto the given subgroup, so the torsion orbits in \(A\) are finite under the latter. Apply Proposition 6 above \(M\). Each case gives \(K\prec V\).

At the final term the only remaining possibility is that \(N\) has finite orbits. The second count of Section 7.2 gives \(K\prec V\) in this case as well. \(\square\)

**Proof of Theorem A(d) and (e).** The second case gives (e). For the solvable alternative in (d) the same argument works whenever \(Q\) satisfies (3). Reverse the derived series of \(N\). Its terms are characteristic in \(N\) and thus normal in \(\Gamma\), and each successive factor is abelian since the lower term is the commutator subgroup of the upper one.

A Prüfer bound \(r\) passes to subgroups and to images. For an image, lift a finite generating list and project at most \(r\) generators of the subgroup generated by the lifts. On each abelian factor \(A\), any finite independent family in \(A_{\mathbb Q}\) lies in the rational span of the images of a finite subset of \(A\). Replacing this subset by at most \(r\) generators of its subgroup shows that the dimension is at most \(r\). Also \(|A[m]|\le m^r\) for \(m\ge1\). Indeed any finite subset generates a group on at most \(r\) generators killed by \(m\), so reducing the coefficients modulo \(m\) gives at most \(m^r\) elements. Conjugation preserves \(A[m]\), giving the required finite torsion orbits.

For the hypercentral alternative, \(Q\) itself has towers. Every nontrivial quotient of \(N\) has nontrivial center. Indeed if \(N/M\) had trivial center, the upper central series would stay in \(M\) by transfinite induction. At a successor the elements added commute with \(N\) modulo \(M\), and at a limit we take a union. This contradicts hypercentrality for \(M<N\). Conversely, on normal subgroups the operation of taking the preimage of the center of the quotient is monotone, by its commutator description. Its transfinite iteration from \(1\) reaches its least fixed point, since each strict step adds a new element of \(N\) and every fixed point contains all the iterates. The quotient criterion forces this fixed point to be \(N\). For a countable group the first terminal ordinal is countable, by choosing one new element at each earlier step.

Consider all subgroups \(M\le N\) normal in \(\Gamma\) for which the assertion of Section 7.3 holds. They include \(1\) and are closed under unions of nonempty chains. By Zorn's lemma choose a maximal one. If \(M<N\), the preimage in \(N\) of the center of \(N/M\) is a strictly larger subgroup normal in \(\Gamma\). Its factor over \(M\) satisfies Section 5.1 with \(Z=T\), since the factor centralizes \(N/M\). The successor argument in case 1 gives the assertion for this larger subgroup, a contradiction. Thus we reach \(N\), and the final step of Theorem 7 gives comparison. The finite-index conclusions follow from Section 4.3. \(\square\)

*Hypercentrality without a common growth degree.* Let \(F_2\) be free on two generators. Write \(\gamma_0(G)=G\), \(\gamma_{k+1}(G)=[G,\gamma_k(G)]\). Take the direct sum of the groups \(G_c=F_2/\gamma_c(F_2)\), \(c=0,1,\ldots\), the zeroth term being trivial. It is countable by finite support. Each \(G_c\) has class at most \(c\), since lower central series pass to quotients. Commutators are computed coordinatewise, so an element supported in indices at most \(n\) belongs to the \(n\)-th upper central subgroup of the sum. Thus the sum is hypercentral.

For \(c>0\) consider \(\mathbb Z^c\rtimes_J\mathbb Z\), where the integer generator acts by \(J=I+D\), with \(De_i=e_{i+1}\) for \(0\le i<c-1\) and \(De_{c-1}=0\). We can recover \(x\) from \(Jx\) one coordinate at a time, starting at \(x_0\). Both the integer component and the first translation coordinate are homomorphisms to \(\mathbb Z\). Thus commutators are translations with first coordinate zero. If the first \(k\) coordinates of a translation \(v\) vanish, its commutator with an element of integer component \(a\), taken with that element first, is \(J^av-v\). Its first \(k+1\) coordinates vanish for \(k<c\), since both \(J\) and \(J^{-1}\) preserve those coordinates of such a vector. Induction gives \(\gamma_c=1\) in this group.

Consequently sending the free generators to the integer generator and the translation \(e_0\) defines a homomorphism from \(G_c\). In \(G_c\) put \(v_0\) equal to the second generator and \(v_{i+1}=[t,v_i]\), with \(t\) the first. Their images for \(0\le i<c\) are the basis translations \(e_i\), proving surjectivity and also that \(v_{c-1}\in\gamma_{c-1}(G_c)\) is nontrivial. The class is exactly \(c\).

Choose \(L\ge1\) bounding the lengths of these \(c\) words. Products \(v_0^{a_0}\cdots v_{c-1}^{a_{c-1}}\), \(0\le a_i<n\), have distinct images. Hence the ball of radius \(cnL\) in the two generators contains at least \(n^c\) elements. Given any proposed integer degree \(d\ge0\), take \(c=d+1\). For any constant \(C\), choosing \(n>C(cL)^d\) gives \(n^c>C(cnL)^d\). No common degree for two generators is possible.

## 8. Lifting comparison from one fiber

What if the target in \(K\) contains no whole fiber of \(\rho\)? Comparison in the factor still lets us move \(K\) into any neighborhood of one prescribed fiber. The problem is to fit that fiber into the target.

### 8.1. Reduction to the fiber

Assume the hypotheses of Theorem B and fix a nonempty open \(V\subseteq K\). Suppose \(P\prec V\) by open sets \(U_j\) in \(K\) with moves \(b_j\). Put
\[
  U=\bigcup_j U_j,\qquad W=Y\setminus\rho(K\setminus U).
\]
By compactness \(W\) is open. It contains \(y\) and \(\rho^{-1}W\subseteq U\). Compare \(Y\) into \(W\) by sets \(E_i\) with moves \(a_i\). The open sets
\[
  \rho^{-1}E_i\cap a_i^{-1}U_j,\qquad
  \text{with move } b_ja_i,
\]
cover \(K\) and move into \(V\). Distinct \(j\)'s give disjoint images. For fixed \(j\), distinct \(i\)'s give disjoint projections after the first move, and the last move \(b_j\) is injective. Thus \(P\prec V\) suffices.

For any finite \(D\subseteq\Gamma\) we can choose \(t_i\in\Gamma\) with the sets \(Dt_i y\) pairwise disjoint. Indeed the orbit of \(y\) meets every nonempty open set in \(Y\), by applying minimality to a lift of \(y\) and the inverse image of the open set. Since \(Y\) is infinite we can choose each new orbit point outside the finite union of the earlier \(D^{-1}Dt_i y\).

**Case 3 of Theorem B.** Take finite \(D\) with \(K=\bigcup_{a\in D}a^{-1}V\) by minimality and compactness. Use the separated sequence given by case 3. Choose a Lebesgue number \(\eta>0\) so that every ball of radius \(\eta\) lies in some \(a^{-1}V\). At each \(x\in P\), equicontinuity gives a relative neighborhood mapped by every \(t_i\) into the ball about \(t_i x\) of radius \(\eta\).

Take a finite subcover and assign distinct indices \(i\) to its members. For each chosen center \(x_i\), choose \(a_i\in D\) sending the ball about \(t_i x_i\) into \(V\). The points \(a_it_i y\) are distinct, so take pairwise disjoint open neighborhoods \(W_i\) of them in \(Y\). The ambient open sets
\[
                 (a_it_i)^{-1}(V\cap\rho^{-1}W_i)
\]
contain the assigned neighborhoods in \(P\) and have disjoint images under \(a_it_i\). This proves \(P\prec V\).

### 8.2. A condition on the stabilizer

**Case 1 of Theorem B.** Choose a nonempty open \(O\) with closure \(C\subseteq V\). By minimality and compactness take finite \(D\) with \(K=\bigcup_{a\in D}a^{-1}O\). Round \(J\) up to an integer and use \(n=|D|J+1\) separated translates from Section 8.1. Set
\[
      A=\bigcup_{i=1}^n Dt_i,\qquad S=A^{-1}A\cap H.
\]
Choose \(B\) for this \(S\) as in Theorem B and put \(R=AB\). We apply Lemma 1 to the single source \(P\), with moves \(R\), one target label and neighborhood
\[
          U=K\setminus\bigcup_{g\in R^{-1}R\setminus H}\rho^{-1}\{gy\}.
\]
This is open and contains \(P\). For \(x\in P\), a difference \(g\in R^{-1}R\) with \(gx\in U\) must fix \(y\). Writing \(g=b^{-1}a^{-1}a'b'\) with \(a,a'\in A\) and \(b,b'\in B\), we get \(a^{-1}a'\in H\). Thus \(g\in B^{-1}SB\), giving at most \(J|B|\) such differences.

At each \(x\in P\), every pair \((i,b)\in\{1,\ldots,n\}\times B\) supplies a \(d\in D\) with \(r=dt_i b\) sending \(x\) into \(C\). The record \((d,r)\) determines \(i\) since \(ry\in Dt_i y\), then \(b\) by cancellation. Hence
\[
  |D|\,|\{r\in R:rx\in C\}|\ \ge\ n|B|\ >\ |D|J|B|.
\]
Since \(D\ne\varnothing\), Lemma 1 gives \(P\prec V\).

If \(H\) is locally finite, take \(B=\langle S\rangle\) and \(J=1\). If all finitely generated subgroups of \(H\) have polynomial growth of degree at most a common integer \(b\), use the symmetric word balls \(B(l)\) for \(S\). Some \(l\ge1\) satisfies \(|B(4l)|\le4^{b+1}|B(l)|\), by the iteration in Section 4.2. Then
\[
         B(l)^{-1}SB(l)\subseteq B(2l+1)\subseteq B(4l).
\]
This gives \(J=4^{b+1}\). In both applications \(J\) is fixed before \(n\).

### 8.3. Models of dimension zero

In case 2 we will partition a space lying over \(P\) into clopen sets. If one such set contains the whole fiber over a point, the same holds throughout a neighborhood of that point. A singleton fiber guarantees that some cell of every partition has this property.

**Lemma 8 (several models).** Let a countable group \(H\) act on a compact metrizable space \(P\). If \(C_0\subseteq P\) is compact of covering dimension at most \(d\), there are compact metrizable zero-dimensional \(H\)-spaces \(Z_j\) and continuous equivariant surjections \(\tau_j:Z_j\to P\), \(0\le j\le d\), such that each \(x\in C_0\) has a singleton fiber in at least one model.

**Proof.** We will record signs of real functions along orbits. Either sign will be allowed at a zero. We need \(q=d+1\) rows of functions so that every \(x\in C_0\) has some row without a zero anywhere on its orbit.

**Avoiding zero.** Given continuous \(F:P\to\mathbb R^q\) and \(\epsilon>0\), we first find continuous \(u:P\to\mathbb R^q\) with
\[
        \|u\|_\infty<\epsilon,\qquad F(x)+u(x)\ne0\quad(x\in C_0).
\]
Use the maximum norm and put \(r=\epsilon/2\). Cover \(C_0\) by the inverse images of balls of radius \(r\) about values of \(F\). Take a finite subcover. By covering dimension, its traces on \(C_0\) have a finite relative open refinement of multiplicity at most \(q\). Lift each refined set to an open set in \(P\) and intersect it with the original cover member it refines. The traces are unchanged. We obtain open sets \(W_i\) covering \(C_0\), of multiplicity at most \(q\) there, with vectors \(v_i\) satisfying \(\|v_i-F(x)\|<r\) on \(W_i\).

Choose nonnegative continuous functions \(\lambda_i\) supported in \(W_i\), with sum one on \(C_0\) and at most one everywhere, by a partition of unity subordinate to these sets and \(P\setminus C_0\). Each affine span of one to \(q\) of the \(v_i\) has dimension at most \(q-1\). These finitely many closed sets have empty interior in \(\mathbb R^q\). Choose \(a\) outside their union with \(\|a\|<r\). Put
\[
        u(x)=\sum_i\lambda_i(x)(v_i-F(x))-a.
\]
The sum has norm at most \(r\). On \(C_0\), vanishing of \(F+u\) would express \(a\) as a convex combination of at most \(q\) active vectors.

**Choosing the rows.** Work in the countable product of copies of \(E=C(P,\mathbb R)\) indexed by \((j,n)\), \(0\le j\le d\), \(n\in\mathbb N\). This is a Baire space since \(E\) is complete in the uniform norm. Require each row \((f_{j,n})_n\) to be dense in \(E\). Since \(P\) is compact metrizable, \(E\) has a countable base. Hitting each nonempty basic open set in a given row is an open dense condition, since any basic product neighborhood leaves a whole column unrestricted.

For each choice of \((h_j,n_j)\in H\times\mathbb N\) in each row, also require
\[
           F(x)=\big(f_{j,n_j}(h_jx)\big)_{j=0}^d\ne0
                  \qquad (x\in C_0).
\]
This is open by compactness of \(C_0\). For density, take the small correction just constructed and add \(u_j(h_j^{-1}z)\) to every \(f_{j,n}(z)\) in row \(j\). This changes the tested vector to \(F+u\) and preserves any prescribed neighborhood of the array for small enough \(\epsilon\).

There are countably many conditions since \(H\) is countable. Choose an array satisfying them by Baire's theorem. Each row separates distinct \(x,x'\) by opposite strict signs. Indeed it approximates \(z\mapsto\operatorname{dist}(z,x)-\operatorname{dist}(z,x')\). For every \(x\in C_0\) some row has no zero on its orbit, since choosing one zero per row would violate a test.

**Recording the signs.** Let \(Z_j\) consist of pairs
\[
    (x,b)\in P\times\{0,1\}^{H\times\mathbb N}
\]
where \(b(h,n)\) is zero for \(f_{j,n}(hx)<0\), one for \(f_{j,n}(hx)>0\), and arbitrary at equality. These are closed conditions since each excludes two open sign violations. The countable product is compact metrizable. The action
\[
       k(x,b)=(kx,b'),\qquad b'(h,n)=b(hk,n)
\]
preserves them and acts by homeomorphisms. Projection to \(P\) is equivariant and onto. Projection to the bits is injective by strict separation already at \(h=1\). Thus every connected subset is a singleton or empty, so the compact metrizable model has a clopen base. A row without zeros on the orbit of \(x\) forces all bits over \(x\), as required. \(\square\)

### 8.4. The comparison input and descent

We make no minimality assumption on the models of Lemma 8. We give the precise comparison rule needed on such a model and a direct proof. Compare [LMW26, Theorem B] of Liu, Ma and Wu.

Let \(H\) act topologically amenably on a compact zero-dimensional metrizable space \(Z\). For a finite list \(B=(B_\ell)\) of subsets of \(Z\), write \(n[Z]\le m[B]\) if \(n\) copies of \(Z\) can be partitioned into finitely many clopen pieces and moved into \(m\) copies of the list. Each piece has an \(H\)-move and a label \((\ell,c)\), \(1\le c\le m\). Its image lies in \(B_\ell\), and images with the same label are disjoint. Equivalently the moves and labels are locally constant and the resulting map into the labeled targets is injective. Compactness makes the ranges of these data finite.

**Clopen comparison.** For clopen \(B_\ell\) we have
\[
    3n[Z]\le 2m[B]\quad\Longrightarrow\quad n[Z]\le m[B].
\]
Iterating gives \(3^k[Z]\le 2^k[B]\Rightarrow [Z]\le[B]\). This last implication also holds for open targets. First replace each \(B_\ell\) by the clopen union of all images sent to it across its copies, apply the implication and then enlarge the targets back.

**Proof.** Group the \(3n\) copies into triples. Let \(I\) index the \(n\) triples. Each vertex \(v=(a,x)\in I\times Z\) now has three choices. Each choice \(i\) carries a move \(\sigma(v,i)\), a retained label \((\ell,c)\) and one extra bit distinguishing the two copies of that label. Call two choices rivals if they have the same retained label and destination point but opposite bits. Each choice has at most one rival by injectivity. The two choices can occur at the same vertex. We must select one choice per vertex locally constantly without selecting both ends of a rival pair.

The existence of a rival satisfying any clopen test is itself a clopen test. Indeed a rival \(j\) at \(w=(a',y)\) has
\[
         y=gx,\qquad g=\sigma(w,j)^{-1}\sigma(v,i).
\]
The set \(F\) of all possible differences of moves is finite. For each \(g\in F\), \(a'\in I\) and \(j\), try choice \(j\) at \(w=(a',gx)\), checking the group equality, the labels, the bits and the test. This avoids testing equality of two varying points.

**Improving a partial selection.** In a locally constant selection of at most one choice per vertex with no rival pair selected, call an unassigned vertex idle. A choice is vacant if neither it nor a rival is selected. Let \(R_0\) be the idle vertices. Let \(R_{j+1}\) consist of the idle vertices and those whose selection has a rival at a vertex of \(R_j\). These sets increase by induction. For an assigned vertex in \(R_{j+1}\), the unique rival of its selection lies at a vertex in \(R_j\).

For any \(N\) we can change the selection so that no vertex in any \(R_j\), \(j<N\), has a vacant choice. No assigned vertex will become idle. We proceed by induction. Suppose vacancies have been excluded from \(R_j\) for \(j<d\). Fix a bit \(b\). A choice starts a route of length zero if it is vacant and has bit \(b\). It starts a route of length \(k+1\) if its rival is selected at a vertex with a route of length \(k\). Offer a choice at \(v\) if it starts a route of some length \(k\le d\) with \(v\in R_{d-k}\). All these bounded searches are clopen. At each vertex with offers select one by a fixed rule, simultaneously keeping the old selections elsewhere.

An offer differs from the old selection since it is either vacant or opposed to a selected rival. For \(k>0\) its rival was selected at a vertex in \(R_{d-k+1}\) with a route of length \(k-1\), so that vertex also changes. Thus a positive-length offer cannot cause a conflict. Length-zero offers all have bit \(b\). Conversely, when a vertex drops its selection, the rival of that selection receives an offer. Indeed the changing vertex lies in \(R_{d-k}\) for its offered length \(k\), with \(d-k\ge1\) since it was assigned. The vertex at the other end therefore lies in \(R_{d-k-1}\) with a route of length \(k+1\).

For \(j\le d\), every vertex in the new \(R'_j\) belonged to \(R_j\) and had no offer. This holds for idle vertices. For the induction step it remains to treat assigned vertices. Let the selection at \(v\in R'_{j+1}\) have a rival at \(w\in R'_j\). By induction \(w\in R_j\) had no offer. A new positive-length selection at \(v\) would have given \(w\) an offer. A new length-zero selection would mean its rival at \(w\) was also vacant by uniqueness, impossible since \(j<d\). So \(v\) kept its selection and had no offer.

Any vacancy in these new sets was already vacant, since a dropped selection there or at a rival would have produced an offer. Thus earlier exclusions persist and bit \(b\) is excluded from vacancies in \(R'_d\) by the length-zero test. Starting with \(d=0\), run this step for bit zero and then bit one at each depth through \(N-1\).

**Choosing where to start.** Use (1) on \(F\) with error \(1/8\). Take finite \(S\subset H\) with \(\mu_x(S)>7/8\) throughout \(Z\). Such inequalities for individual finite sets give an open cover, so unite the sets from a finite subcover. Put
\[
                 T=S\cup FS,\qquad W=I\times T,\qquad N=|W|+1.
\]
For each \(z\in Z\) make a finite table. The entry \((a,s)\) represents \(v=(a,sz)\). Join choices \(i,j\) at entries \((a,s),(a',t)\) representing \(v,w\) when the retained labels agree, the bits differ and
\[
                    \sigma(w,j)^{-1}\sigma(v,i)=ts^{-1}.
\]
Each edge represents a rival pair. The table is locally constant in \(z\), even if distinct entries represent the same vertex.

On each connected component of the entries, try to assign one choice per entry so that each edge has at least one assigned end. Use such an assignment if it exists, and a default choice otherwise. Fix these assignments \(p_z(a,s)\) once for each table. These assignments may use both ends of an edge.

For any selection improved to depth \(N\), every table edge incident to an entry representing an idle vertex has an assigned end. Indeed let \(U_j\subseteq W\) be the entries representing \(R_j\). Some \(d<N\) has \(U_d=U_{d+1}\) by cardinality. Consider an edge from an entry in \(U_d\). Its choice there cannot be vacant. If it is selected, the vertex it represents also lies in \(R_{d+1}\), so its rival lies over \(R_d\). Otherwise the rival is selected, so its entry lies in \(U_{d+1}=U_d\). Thus \(U_d\) consists of whole components. The selection itself, filled arbitrarily at idle entries, meets every edge in these components. Our fixed assignment therefore succeeds on them, in particular on those meeting \(U_0\).

For \(v=(a,x)\) give choice \(i\) weight
\[
      w_i(v)=\mu_x(A_i(v)),\qquad
      A_i(v)=\{s\in T:p_{s^{-1}x}(a,s)=i\}.
\]
The three sets partition \(T\) and vary locally constantly. The weights are continuous with sum at most one. Some weight is less than \(3/8\), so choose such an \(i\) locally constantly. Here and below an open cover of a compact zero-dimensional space admits a finite clopen partition refining it, by taking a finite cover by smaller clopen sets and subtracting earlier members.

Whenever two tentative choices are rivals, keep only the choice with bit one. Keep every uncontested choice. Improve this locally constant partial selection to depth \(N\). If \(v=(a,x)\) is still idle, its original choice \(i\) had a rival among the original choices, say \(j\) at \(w=(a',gx)\) for the difference \(g\in F\) above. For each \(s\in S\), the entries \((a,s),(a',gs)\) are joined at these choices in the table at
\[
                         s^{-1}x=(gs)^{-1}gx.
\]
An end is assigned. Hence \(S\subseteq A_i(v)\cup g^{-1}A_j(w)\), and (1) gives
\[
       w_i(v)+w_j(w)\ \ge\ \mu_x(S)-\|\mu_{gx}-g\mu_x\|_1
                             \ >\ 7/8-1/8=3/4 .
\]
Both original weights were below \(3/8\), a contradiction. Thus every vertex is assigned. Forgetting the bit preserves injectivity since destinations with equal bits were already separated by the original injection and opposite bits would give a rival pair. Each move still lands in its prescribed target. \(\square\)

*Clopen source lists.* The same proof gives \(3[A]\le 2[B]\Rightarrow [A]\le [B]\) for any finite lists of clopen sets \(A=(A_i)_{i\in I}\) and \(B=(B_\ell)\). Here \([A]\) uses one copy of each \(A_i\) as a source. The three choices at \((i,x)\) are given when \(x\in A_i\). Complete the choices on \(I\times Z\) by giving each choice \(t\) off \(A_i\) the identity move, a fresh label \((i,t)\) and bit zero. Distinct added choices have distinct labeled destinations and none can meet an original choice. The choices are still locally constant since the sources are clopen. The selection just proved retains an original choice at every point of \(A_i\). Restrict to these points and forget the bit. This is the desired comparison. Grouping the \(3^k\) and \(2^k\) copies into triples and pairs successively gives \(3^k[A]\le 2^k[B]\Rightarrow [A]\le[B]\), including the identity step for \(k=0\).

**Descent.** For an equivariant continuous surjection \(\tau:Z\to P\) and open \(L\subseteq Z\) put
\[
   L^\downarrow=P\setminus\tau(Z\setminus L)
                =\{x:\tau^{-1}\{x\}\subseteq L\}.
\]
This set is open by compactness. Descending a cover of \(Z\) covers every singleton-fiber point. Equivariance in both directions gives \(h\tau^{-1}\{x\}=\tau^{-1}\{hx\}\). Thus a common point of \(h_i L_i^\downarrow\) and \(h_j L_j^\downarrow\) would have its whole nonempty fiber in both \(h_i L_i\) and \(h_j L_j\). Disjointness is preserved within each label.

### 8.5. A countable union of compact sets in the fiber

**Completion of Theorem B.** In case 2 take finite \(D\) with \(K=\bigcup_{a\in D}a^{-1}V\) and separated \(Dt_i y\) as in Section 8.1. Apply Lemma 8 to each compact member of the countable cover of \(P\). The members need not be invariant. We now have countably many models over all of \(P\), with a singleton fiber in some model at every point. Each \(H\)-action upstairs is topologically amenable by composing the probabilities on \(P\) with the projection.

Put \(k=|D|\), so that \(2^k\ge |D|\). Give each model a separate block of \(3^k\) indices \(i\). Fix one model \(\tau:Z\to P\) and its block. For each distinct \(z=at_i y\), \(a\in D\), choose one such product \(r_z=at_i\). For every presentation of \(z\) put
\[
          h_{ai}=r_z^{-1}at_i\in H,\qquad
          B_z=\{u\in Z:r_z\tau(u)\in V\}.
\]
For fixed \(i\), the open sets \(h_{ai}^{-1}B_{at_i y}\), \(a\in D\), cover \(Z\) since \(r_z\tau(h_{ai}u)=at_i\tau(u)\). Refine to a clopen partition in copy \(i\) and send each cell by its assigned \(h_{ai}\) to \(B_z\). Keep \(a\) as an extra label, embedding \(D\) in the \(2^k\) copy indices.

The label \(z\) determines \(i\) by separation. Thus cells sent to the same \((z,a)\) came from one partition and used one homeomorphism. This gives
\[
              3^k[Z]\le 2^k[B],\qquad B=(B_z)_z.
\]
By Section 8.4 we get \([Z]\le[B]\). For a cell \(L\) in this new partition with move \(h\) and label \(z\), use \(L^\downarrow\) on \(P\) with move \(r_zh\). Its image lies in \(V\) by the definition of \(B_z\) and projects to \(z\). Within a label disjointness follows by descent and injectivity of \(r_z\). Different labels give distinct projections, also across blocks.

The relative open sets thus obtained cover \(P\). Take a finite subcover and shrink to compact pieces still covering \(P\). Separate their disjoint compact images by open neighborhoods inside \(V\) in \(K\) and pull back by the moves, as in Section 2. This gives \(P\prec V\), completing the proof by Section 8.1. \(\square\)

In particular, if the action on \(K\) is topologically amenable, restrict first to \(H\) as in Section 1.1 and then to \(P\). A single finite-dimensional fiber suffices in case 2.

### 8.6. Small compact subsets of a large space

**Corollary 9.** Under the dynamical assumptions of Theorem A alone, any compact \(C\subseteq K\) that is a countable union of compact sets of finite covering dimension satisfies \(C\prec V\) for every nonempty open \(V\).

**Proof.** Here we take models over \(K\) itself. We will restrict each to a minimal subsystem. We first prove the comparison statement we need on such systems. See also [LMW26, Theorem B].

**Minimal comparison.** Let \(H\) act minimally and topologically amenably on a compact zero-dimensional metrizable space \(Z\) with no invariant Borel probability. We show \(Z\prec U\) for every nonempty open \(U\). The key is to arrange more outgoing than incoming moves at each point. Together with the unused incoming positions, the outgoing moves will accommodate an extra copy of \(Z\).

Write \(T_g f(x)=f(g^{-1}x)\). The real span \(D_0\) of the differences \(f-T_g f\) in \(C(Z,\mathbb R)\) contains a function \(w>1/2\) everywhere. Otherwise the convex cone
\[
       A=\{u:u\le w\text{ pointwise for some }w\in D_0\}
\]
misses the open neighborhood of \(\mathbf1\) consisting of functions strictly above \(1/2\). By Hahn–Banach separation there are a continuous real linear functional \(L\) and a number \(r\) with \(L(u)<r<L(\mathbf1)\) for \(u\in\overline A\). We have \(r>0\) since \(0\in A\). Scaling gives \(L\le0\) on \(A\). Since \(A\) contains all nonpositive functions and both signs of every element of \(D_0\), the functional is positive and vanishes on \(D_0\). The Riesz–Markov–Kakutani theorem represents \(L/L(\mathbf1)\) by a probability. Each pushforward by \(g\) has the same integrals of continuous functions, by vanishing on \(f-T_{g^{-1}}f\). Uniqueness gives invariance, a contradiction.

Absorb coefficients to write \(w=\sum_{i=1}^n(f_i-T_{g_i}f_i)\). Put \(F_i=(4n+2)f_i\) and take a lower bound \(c_i\) for \(F_i\). Choose locally constant \(h_i:Z\to\mathbb N\) with \(|h_i-(F_i-c_i)|<1\). Indeed the open sets defined by this inequality for fixed nonnegative integers cover by rounding down, so use a clopen partition. The constants cancel, giving
\[
        \sum_i\big(h_i(x)-h_i(g_i^{-1}x)\big)
                       \ge (4n+2)w(x)-2n>0 .
\]

Each \(h_i\) has finite range by compactness. Use the finite set \(W\) of positions \(v=(i,j)\) with \(0\le j<m_i\), where \(m_i\) bounds \(h_i\) from above. Position \(v\) is active at \(x\) when \(j<h_i(x)\) and then sends \(x\) to \(g_vx\), where \(g_v=g_i\). Let \(O_x\) be the active positions at \(x\) and \(I_x=\{v:v\in O_{g_v^{-1}x}\}\). The last inequality counts these positions, giving \(|O_x|>|I_x|\). Choose injections
\[
         W\sqcup\{*\}\ \longrightarrow\ O_x\sqcup(W\setminus I_x)
\]
locally constantly in \(x\). Indeed the right side has at least \(|W|+1\) elements and the validity of each proposed injection is clopen.

An output \(v\) in the first summand gives destination \((v,g_vx)\). In the second summand it gives \((v,x)\). At a destination \((v,y)\), the test \(v\in I_y\) recovers the summand. This determines \(x\) and then the original label by injectivity. Thus \(|W|+1\) copies fit into \(|W|\) copies. Any finite number now fits. Start with zero copies, add one with label \(*\) and apply this injection again. Composition preserves clopen partitions by intersecting with inverse images of the next cells.

By minimality and compactness take finite \(D\subset H\) with \(Z=\bigcup_{a\in D}a^{-1}U\). Choose \(a(x)\in D\) locally constantly with \(a(x)x\in U\). Send \((v,x)\) to \(a(x)x\) with label \((v,a(x))\), which determines the last move. Put \(k=|W||D|\) and embed these labels in \(2^k\) copies. Starting with \(3^k\) copies and first fitting them into \(|W|\) gives \(3^k[Z]\le2^k[U]\). Section 8.4 gives \([Z]\le[U]\) and hence \(Z\prec U\).

**Returning to \(C\).** Apply Lemma 8 with \(H=\Gamma,\ P=K\) to each compact member, obtaining countably many models. Assign each model a different nonempty open subset \(V_i\) of \(V\), pairwise disjoint. Indeed \(K\) is infinite since otherwise the uniform probability would be invariant. Every nonempty open set is infinite since finitely many translates cover \(K\). Separate two of its points by disjoint open sets inside it, reserve one and continue inside the other.

In each model take a minimal nonempty closed invariant subset by Zorn's lemma. A decreasing chain has nonempty intersection by compactness. Every orbit there is dense, since the points whose orbits miss a given nonempty relative open set form a proper closed invariant subset. The restricted projection is onto by minimality of \(K\), since its image is compact, invariant and nonempty. Singleton fibers remain singletons. The restricted model is still zero-dimensional and topologically amenable by restriction of the clopen base and composition of the probabilities with the projection. An invariant probability would project to one on \(K\).

Compare each restricted model into the inverse image of its assigned \(V_i\) by minimal comparison. Descend the open pieces as in Section 8.4. They cover all singleton-fiber points of the model and move disjointly into \(V_i\). The \(V_i\) separate images across models. Restrict the resulting cover to \(C\), take a finite subcover and shrink and thicken as in Section 8.5. This gives \(C\prec V\). \(\square\)

**Why localize?** For finite-dimensional \(K\), compare the thin boundary theorem of Geffen, Hua and Kranz [GHK26, Theorem 2.4] and zero-dimensional comparison [LMW26]. Corollary 9 allows an infinite-dimensional ambient space. If \(K\) itself were a countable union of compact sets of finite dimension, Baire's theorem would give one member \(C_0\) of dimension at most \(d\) with nonempty interior. Fix finite \(D\) with \(K=\bigcup_{a\in D}a^{-1}\operatorname{int}C_0\).

Given a finite open cover \((U_i)_{i\in I}\) of \(K\), form the common cover
\[
                  A_b=\bigcap_{a\in D}aU_{b(a)},\qquad b:D\to I.
\]
Indeed, for each \(z\) choose \(b(a)\) with \(a^{-1}z\in U_{b(a)}\). As in Section 8.3 choose finitely many ambient open \(W_j\subseteq A_{b_j}\) covering \(C_0\) with multiplicity at most \(d+1\) there. The sets
\[
               a^{-1}(\operatorname{int} C_0\cap W_j)
                       \subseteq U_{b_j(a)}
\]
cover \(K\). Each point belongs to at most \(d+1\) of them for each fixed \(a\), so \(\dim K\le |D|(d+1)-1\).

## 9. Removing repetitions of quotient labels

In Section 3 we reserved \(p\) translates of \(O\) inside \(V\) before finding any return cover. It is tempting to allow \(r\) repetitions per quotient label and reserve \(pr\) translates. But making \(O\) smaller may increase the required \(r\). Theorem C resolves this issue when the bound holds along even one sequence of targets shrinking in diameter. The centers need not converge.

### 9.1. Expansion in the quotient

We use the left Følner criterion as our definition of amenability. It requires that for every finite set \(T\) containing the identity and every \(\epsilon>0\) some finite nonempty \(E\) has \(|TE|<(1+\epsilon)|E|\). Thus in a nonamenable group there are \(T,\epsilon\) with the opposite weak inequality for every such \(E\). Iterating with \(E,TE,\ldots\) shows that for every integer \(M\ge1\) there is a finite \(A\subset Q\) satisfying
\[
                           |AE|\ge M|E|                              \tag{9}
\]
for every finite \(E\subset Q\).

For groups with towers we can see (9) directly. Use (2) with \(|T|=M\) as the test set and take \(A=\bigcup_i Tq_i^{-1}\). For each \(e\in E\) choose \(i(e)\) with \(e\in q_{i(e)}B_{i(e)}\). The elements \(tq_{i(e)}^{-1}e\) with \((t,e)\in T\times E\) are distinct. Equality first forces equal \(t\) and equal indices by disjointness of the levels. Cancellation then gives equal \(e\).

### 9.2. Assigning the new labels

**Proof of Theorem C.** Suppose there is an integer \(r\ge1\) such that for every \(\eta>0\) some nonempty open \(O\) has \(\operatorname{diam}(O)<\eta\) and \(m_\pi(O)\le r\). Fix the desired open \(V\) and a finite \(D\subset\Gamma\) with \(K=\bigcup_{d\in D}d^{-1}V\). Apply (9) with \(M=r|D|\). Lift each \(a\in A\) to \(\widetilde a\in\Gamma\).

For each function \(d:A\to D\) form the open set
\[
 W_d=\bigcap_{a\in A}(d(a)\widetilde a)^{-1}V.
\]
These sets cover \(K\), since at a point one can choose a correction for each \(a\). Take a Lebesgue number \(\eta>0\) for this cover. Choose \(O\) as above with diameter less than \(\eta\). It lies in a single \(W_d\). Thus the moves \(p_a=d(a)\widetilde a\) all take \(O\) into \(V\).

Take a finite return cover \(F\) for \(O\) with at most \(r\) moves per label. Give \(f\in F\) the choices \(\pi(p_a f)\), \(a\in A\). For \(F'\subseteq F\) let \(E=\pi(F')\) and let \(B\) be the union of its choices. Undoing the correction gives \(AE\subseteq \pi(D)^{-1} B\). Hence
\[
 |D||F'|\le r|D||E|\le|AE|\le |D||B|.
\]
Since \(D\) is nonempty this gives Hall's inequality. The finite marriage theorem gives distinct representatives.

![Four moves with labels q, q, q prime, q prime have overlapping rows of choices. Four checks select different columns.](figures/labels.png)
*Figure 2. Only some available choices are shown. The checks assign distinct labels even though two columns occur in both displayed lists. Hall's inequality must hold for every collection of rows.*

For completeness, the finite marriage theorem here follows by induction. If a proper nonempty subfamily has exactly as many neighbors as members, match it first. Deleting its neighbors leaves the inequalities for the remaining rows by applying the original inequalities to their unions with the matched rows. Otherwise every nonempty proper subfamily has a surplus of at least one. Assign any option to one row and delete its column. The remaining rows still satisfy the inequalities. The empty and single-row cases start the induction.

Write the representative of \(f\) as \(\pi(p_a f)\) and use the move \(p_a f\) on \(f^{-1}O\). The pieces still cover and now all labels differ. Thus \(m_\pi(V)=1\). Thus if some \(V\) fails this test, for every \(r\) the corresponding \(\eta\) forces \(m_\pi(O)>r\) whenever \(\operatorname{diam}O<\eta\). The alternatives exclude one another. For \(r=1\) a ball of radius \(\eta/3\) would have diameter less than \(\eta\) and multiplicity one under the first alternative. This also proves metric independence, since the first alternative mentions no metric.

If \(Q\) admits towers and the action on infinite \(K\) is topologically amenable, choose \(O\) as in Section 3 with just \(p\) disjoint translates in \(V\). Under the first alternative we already know \(m_\pi(O)=1\), so the single-source instance of Proposition 2 applies with \(P_1=K\) and the return labels as \(E\). \(\square\)

## 10. Examples with infinite-dimensional fibers

How many moves must share a quotient label when comparison holds? We first compute this number for a target specified by one circle coordinate. We then ask whether changing the quotient can remove the repetitions.

### 10.1. A sharp obstruction to distinct labels

Let \(G=\mathbb F_2\), \(N=\bigoplus_G\mathbb Z\) and \(\Gamma=N\rtimes G\). Write \(\pi\) for the projection onto \(G\). The quotient admits paradoxical towers [GGKN23, Proposition 3.2] and acts by left shifts, so \((g u)(t)=u(g^{-1}t)\). Let \(\partial G\) be the space of infinite reduced words, with its cylinder topology and the action by concatenation and reduction. Fix an irrational \(\theta\). With \(\mathbb T=\mathbb R/\mathbb Z\), put
\[
 K=\partial G\times\mathbb T^G,\qquad
 (u,g)(\xi,z)=(g\xi,gz+\theta u).
\]
These maps are continuous and compose by the product law \((u,g)(v,h)=(u+gv,gh)\). The compact metrizable space \(K\) contains closed cubes of every finite dimension. Fix a boundary point and vary finitely many circle coordinates independently on a closed half-circle, keeping the rest zero.

*The exact multiplicity.* Give the circle its usual distance. For \(I=B(c,\ell/2)\), \(\ell>0\), put \(O=\{(\xi,z):z(1)\in I\}\). Thus \(I\) is an open arc of length \(\ell\) when \(0<\ell<1\). We claim
\[
                       m_\pi(O)=\lfloor1/\ell\rfloor+1 .
\]
A move with quotient \(g\) tests just \(z(g^{-1})\) against a translate of \(I\). Suppose \(r\ell\le1\). No family of at most \(r\) such translates covers the circle. Otherwise replace each ball by the family of all balls at the same center with smaller positive radii. Their union still covers. Take a finite subcover and let \(R<\ell/2\) be its largest radius. The closed balls of radius \(R\) at the original centers would cover and have total length at most \(2rR<1\). This includes the case \(r\ell=1\).

Different quotient elements test different coordinates. In any proposed finite return cover with at most \(r\) moves per label, choose an avoiding value independently at each tested coordinate. The resulting point is missed.

Conversely put \(k=\lfloor1/\ell\rfloor+1\). For \(0\le i<k\), choose \(n_i\in\mathbb Z\) with
\[
                 d(n_i\theta,i/k)<\ell/2-1/(2k),
\]
using \(1/k<\ell\) and density of the irrational rotation. For each \(x\in\mathbb T\) some \(i/k\) is within \(1/(2k)\) of \(c-x\). Round \(k\) times a real lift of \(c-x\) to the nearest integer and reduce modulo \(k\). Then \(x+n_i\theta\in I\). Use these \(k\) rotations at the identity coordinate, all with quotient identity. This proves the upper bound. We next verify the dynamical hypotheses, including minimality.

*The boundary.* We describe a model that will also give the probabilities in (1). At every vertex \(v\) of the free group tree draw one arrow to a neighbor \(vs\), where \(s\) is one of the four letters. Require each edge to be used by at least one of its endpoints. These are closed conditions on a countable product of finite spaces. Pointing towards the identity, with any choice there, gives an example. Left translation preserves the conditions. Choose a minimal nonempty closed invariant subsystem, using compactness for intersections of chains.

Follow the arrows from the identity. For adjacent starting vertices the walks agree after deleting one initial step from one of them, by the edge condition. Thus walks from any two vertices eventually meet, with a possible shift of indices. No walk in the minimal subsystem can reverse an edge. Indeed by translation suppose some configuration \(x\) has arrows in both directions between \(1\) and \(s\). Let \(P=\{1,s\}\) and let \(V\) be the open set prescribing those two arrows. If \(gx\in V\), then in \(gx\) the walks from \(1\) and \(g\) stay in \(P\) and \(gP\), respectively. They meet, so \(g\in PP^{-1}\). By minimality and compactness finitely many \(d\) suffice to bring every \(hx\) into \(V\). Then \(h\in d^{-1}PP^{-1}\) for one of them, contradicting infinitude of \(G\).

Reading the letters from the identity now gives a continuous map to infinite reduced words, since a finite prefix depends on finitely many arrows. Translation by \(s\) deletes a leading \(s^{-1}\) if present and otherwise prepends \(s\), by the same edge condition. The word determines the configuration since its translate by \(v^{-1}\) gives the arrow at \(v\) in its first letter. The compact image meets every cylinder. To prepend a prescribed reduced word, first insert a separating letter if necessary, avoiding the two possible cancellations, then prepend the word from right to left. This identifies the minimal subsystem homeomorphically and equivariantly with \(\partial G\).

There is no invariant probability. Multiplication by \(s\) sends the complement of \([s^{-1}]\) into \([s]\), where brackets denote cylinders. The two inverse pairs of letters would each carry mass at least one, although the four cylinders partition the boundary.

A nonidentity group element fixes exactly two ends. Conjugate it to a nonempty cyclically reduced word \(w\). Let \(a\) be its first letter and \(b\) the inverse of its last, so \(a\ne b\). Outside \([b]\), multiplication by \(w\) sends words into \([a]\) and increases the length of a common prefix by at least one. The nested compact sets \(w^n[a]\), \(n\ge0\), thus have a single point in common. The intersection maps into itself, so this point is fixed. Any fixed point outside \([b]\) lies in \([a]\) and hence in every \(w^n[a]\). Applying the same argument to \(w^{-1}\) interchanges \(a,b\) and supplies exactly one further fixed point in \([b]\). Conjugate back. If a fixed pair contained a nonempty open set, minimality and compactness would cover the boundary by finitely many translates of the pair. A finite boundary would have an invariant uniform probability. This proves topological freeness on the boundary.

*The circle coordinates.* Any nonempty open target contains a cylinder given by a nonempty open boundary set and conditions \(z(v_j)\in V_j\) at distinct sites \(v_1,\ldots,v_d\), with \(V_j\) nonempty and open. We record a finite choice of rotations for use also in Section 11. For each \(x\in\mathbb T\) there is a vector \(e\in\mathbb Z^d\) with \(x+\theta e_j\in V_j\) for all \(j\). This works throughout a neighborhood of \(x\). By compactness a finite nonempty set \(E\) of vectors suffices. Choose \(p(x)\in E\) with this property for each \(x\).

Move the boundary point into the prescribed open set. For the resulting configuration \(z'\), use the lamp value \(p(z'(v_j))_j\) at \(v_j\) and zero elsewhere. This proves minimality. Invariance of a probability would pass to the boundary by projection. For topological freeness, suppose a move fixes a nonempty open cylinder pointwise. At any site \(v\) vary just \(z(v)\) in that cylinder, which is possible since the circle has no isolated points. Its output at \(v\) must vary too, so the input site \(g^{-1}v\) must be \(v\). Thus the permutation of sites is trivial, forcing \(g=1\). The irrational rotation has infinite order, so every lamp vanishes.

*Topological amenability.* We give the argument in a form that also works for the solvable kernels below. For a finite set of tests \(L\) and \(\epsilon>0\), seek a finite nonempty list \(p_i(x)\) of group elements, locally constant in \(x\), allowing repetitions. Require that for every \(h\in L\) and \(x\) there be a permutation \(\sigma\) of the indices with
\[
               h p_i(x)=p_{\sigma(i)}(hx)
        \quad\text{except on a fraction less than }\epsilon.
\]
The empirical probabilities are continuous and each unmatched entry costs at most twice its weight in norm. Taking \(\epsilon=\delta/2\) gives (1).

On the boundary take the first \(m\) prefixes, starting with the identity. For one letter the two walks agree up to one step, so a cyclic permutation or its inverse leaves at most one unmatched entry. Composing permutations adds the error bounds. For \(g\) the unmatched fraction is at most \(|g|/m\), as small as required on any finite set.

For an abelian group acting on a point, start with the identity and add the tests one at a time. For a new test \(a\), replace each entry \(v_i\) by the list \(v_i a^j\), \(0\le j<m\), with \(1/m<\epsilon\). Rotation of \(j\) works for \(a\) by commutativity. Earlier permutations act on \(i\) and retain their error bounds.

Suppose now \(\pi\) is a group surjection with a set-theoretic section \(s\), and the space maps continuously and equivariantly to a compact quotient action admitting such lists. Pull back a list \(p_i(x)\) for the projected tests with error less than \(\epsilon/2\). Its range is finite by compactness. For \(h\in L\) and \(t\) in that range use the kernel tests
\[
                c(h,t)=s(\pi(h)t)^{-1}h s(t).
\]
If the kernel admits lists on a point, choose one \(v_j\) for these tests with error less than \(\epsilon/2\). Use the list \(s(p_i(x))v_j\) upstairs. Permute \(i\) as in the quotient and \(j\) by the permutation for \(c(h,p_i(x))\). This is a permutation of pairs. Whenever both matches hold, so does the lifted match, since \(h s(t)=s(\pi(h)t)c(h,t)\). The two exceptional fractions add to less than \(\epsilon\).

On a point this proves the assertion for solvable groups by induction on derived length, using the commutator subgroup and abelianization. Here the abelian kernel \(N\) and the boundary projection already give (1). The arbitrary-orbit form of Theorem A(c) in Section 5.2 gives comparison. Indeed in Section 5.1 we can use pure shifts for the lifts and \(Z=T\), since the lamps commute. The growth hypothesis in (a) holds as well by the nilpotent case of Section 4, since \(N\) is abelian. Nevertheless the arc formula rules out the first alternative of Theorem C.

### 10.2. Why changing the quotient need not help

No group with towers has an infinite amenable normal subgroup \(M\). Indeed let \(p\) be the tower bound and take \(E\subset M\) with \(|E|=p+1\) in (2). The sets \(T_i=q_i B_i\cap M\) cover \(M\). For each \(i\) the \(p+1\) translates
\[
                      (q_i e q_i^{-1})T_i,\qquad e\in E,
\]
are disjoint by (2) and lie in \(M\) by normality. Let \(R\subset M\) consist of the identity and all the elements \(q_i e q_i^{-1}\), and put \(\delta=1/p-1/(p+1)\). Since \(M\) is amenable, some finite nonempty \(F\subset M\) has \(|RF|<(1+\delta/2)|F|\). The uniform probability \(\mu\) on \(F\) then satisfies
\[
 \|g\mu-\mu\|_1=\frac{2|gF\setminus F|}{|F|}\le\frac{2(|RF|-|F|)}{|F|}<\delta
 \qquad(g\in R).
\]
Some \(T_i\) has mass at least \(1/p\). Its \(p+1\) disjoint translates each have mass greater than \(1/(p+1)\), an impossibility.

Consequently any surjection \(\rho\) from the group in Section 10.1 onto a group with towers sends \(N\) to a finite subgroup of some size \(b\). Each original coset \(gN\) has at most \(b\) new labels, all in \(\rho(g)\rho(N)\). A return cover with at most \(r\) moves per new label therefore has at most \(rb\) per original label. Taking \(\ell=1/(rb+1)\) in Section 10.1 rules this out.

Also any subgroup \(H\le\Gamma\) with towers has \(H\cap N=\{1\}\), since the intersection is abelian and normal in \(H\), hence finite, and \(N\) is torsion-free. Thus \(\pi\) is injective on \(H\). Fix any nonzero \(u\in N\). If \(h\) and \(uhu^{-1}\) both belong to \(H\), their projections agree, so \(h\) commutes with \(u\). Its shift then preserves the finite nonempty support of \(u\). Some two distinct powers act alike on a point of that support, forcing the shift to be the identity by torsion-freeness of the free group. Hence \(h=1\). The fixed choice \(S=\{1,u\}\) rules out (3) for every such \(H\).

### 10.3. Examples beyond the growth and subgroup criteria

We give examples of parts (c) and (d) of Theorem A to which neither (a) nor (b) applies, even after passage to any finite-index subgroup and with any choice of quotient in (a). Write \(D=\mathbb Z[1/2]\) and take \(Q=\mathbb F_2\), which admits paradoxical towers [GGKN23, Proposition 3.2].

*The first group.* For part (c) take \(G=D\rtimes_2\mathbb Z\), with the generator acting by multiplication by two. Use \(\Gamma=G^{(Q)}\rtimes Q\) with the regular shift on the lamp positions. Here \(N=G^{(Q)}\).

*The second group.* For part (d) take \(N=D^2\rtimes_2\mathbb Z\) and \(\Gamma=N\rtimes Q\). The group \(Q\) fixes the integer coordinate and acts on \(D^2\) by the matrices
\[
        U=\begin{pmatrix}1&2\\0&1\end{pmatrix},
        \qquad W=\begin{pmatrix}1&0\\2&1\end{pmatrix}.
\]
These matrices preserve the determinant of a pair of vectors and both coordinate parities on the integer lattice. Their action extends to the dyadic plane and commutes with doubling and its inverse. The matrix identities extend from the lattice by clearing powers of two.

Here is a ping-pong proof of faithfulness. On lattice points \((x,y)\) with \(x\) odd and \(y\) even, separate the horizontal region \(|x|>|y|\) and the vertical region \(|x|<|y|\). There are no ties. Split each region into a positive part \(xy\ge0\) and a negative part \(xy<0\). All four parts are nonempty, as witnessed by \((1,0),(3,-2),(1,2),(1,-2)\), respectively. Associate them in that order to \(U,U^{-1},W,W^{-1}\).

Each letter sends the complement of the part for its inverse into its own part. Indeed on the vertical region \(x\pm2y\) has the sign of \(\pm y\) and absolute value greater than \(|y|\). On the horizontal region \(U\) preserves its positive part, including the axis, and \(U^{-1}\) preserves its negative part. The vertical shears satisfy the corresponding assertions with the coordinates exchanged, since \(x\) never vanishes. For a nonempty reduced word start in a part different from those for the first letter and the inverse of the last. Applying the letters from right to left lands in the part for the first letter. Thus the word acts nontrivially.

Both kernels are countable, torsion-free and solvable. These properties hold for \(D\rtimes_2\mathbb Z\) and \(D^2\rtimes_2\mathbb Z\) by projection to \(\mathbb Z\) with torsion-free abelian kernel. They pass to the restricted sum in the first example by finite support and the common derived length bound. In particular both kernels are amenable. Indeed the lists of Section 10.1 make their action on a point topologically amenable, and the point carries an invariant probability. Now use Section 1.1.

In the second example \(1\le D^2\le N\) is a series normal in \(\Gamma\) and \(N\) has Prüfer rank at most three. Indeed each finite subset of \(D\) lies in a cyclic group \(2^{-n}\mathbb Z\). Prüfer rank bounds add in extensions. Given a subgroup generated by a finite list, lift a bounded number of generators of its image from within that subgroup. For every original generator \(h\) take a word \(w\) in the lifts with the same image. The finite list of differences \(hw^{-1}\) generates a subgroup of the kernel. Generators of that subgroup together with the lifts suffice. Apply this first to the projection of \(D^2\) onto its second coordinate and then to \(N\to\mathbb Z\). This gives bounds two and three, respectively, as required for part (d).

*Failure of (a).* In both examples \(N\) contains a copy of \(D\rtimes_2\mathbb Z\). Use a single lamp at the identity in the first and the first coordinate axis with the dilation in the second. In this copy write \(a=(0,1)\) and \(v=(1,0)\), so \(av=v^2a\). The elements \(a,va\) generate the copy. They give \(v\), and conjugation by negative powers of \(a\) gives all dyadic denominators.

In general if \(uw=w^d u\), \(d\ge2\), and \(w\) has infinite order, the \(2^j\) positive words of length \(j\) in \(u,wu\) are distinct. They have the form \(w^i u^j\). Prepending the two generators replaces \(i\) by \(di\) or \(1+di\). These choices have disjoint ranges and each is injective. This proves exponential growth for the copy itself and will apply inside any proposed kernel.

Let \(\Delta\le\Gamma\) have finite index, allowing \(\Delta=\Gamma\), and let \(\rho\) map \(\Delta\) onto a group with towers. The solvable normal subgroup \(N\cap\Delta\) has finite image by Section 10.2. Each element of \(N\) has a positive power in \(\Delta\) by finiteness of the coset space, then a further positive power in \(\ker\rho\). In particular \(u=a^n\) and \(w=v^m\) belong to this kernel for some \(n,m>0\). Now \(uw=w^{2^n}u\), and \(w\) has infinite order. The resulting two-generator subgroup violates every polynomial growth bound. Indeed for integers \(C,b\ge0\), take \(k=C+b+1\) and \(j=2^{2k}\). Then \(C+2kb<2k^2+1\le 2^{2k}\), the last inequality following by induction on \(k\), so \(Cj^b\le2^{C+2kb}<2^j\).

*Failure of (b).* Fix \(\Delta\) as above. We specify a finite set \(T\subset N\) such that commuting with some positive power of each member forces an element of \(\Gamma\) to belong to \(N\).

In the first example take \(T=\{v\}\) with \(v\) supported at the identity as above. Any positive power still has support exactly \(\{1\}\). Conjugation shifts the support by the quotient element, since pointwise conjugation preserves nonidentity values. Thus commutation forces the shift to be trivial.

In the second example take the two translations by the basis vectors \(e_1,e_2\) of the integer lattice. An element with integer coordinate \(k\) and quotient matrix \(A\) acts on translations by \(2^k A\). If it commutes with positive powers of the two translations then \(2^k A\) fixes both vectors, by cancellation in \(D^2\). For \(k>0\) the first coordinate of \(2^k A e_1\) is even and cannot be one. For \(k<0\) apply the same argument to the inverse. Hence \(k=0\) and \(A\) fixes the basis, so \(A=1\).

For each \(t\in T\) choose a positive power \(s_t\in\Delta\) and take \(S=\{1\}\cup\{s_t:t\in T\}\). For any subgroup \(H\le\Delta\) with towers, \(H\cap N\) is a solvable normal subgroup of \(H\), hence finite by Section 10.2 and trivial by torsion-freeness. If \(x\in\bigcap_{s\in S}s^{-1}Hs\), then \(x,s_txs_t^{-1}\in H\). Their quotient belongs to \(H\cap N\), so \(x\) commutes with every \(s_t\). Thus \(x\in N\) and \(x=1\). The same set \(S\) works for every \(H\), ruling out even the local hypothesis (3).

### 10.4. Two solenoid actions

We give topologically free actions of these groups in the setting of [BP26, Question A]. Write
\[
 \Sigma=\{z\in\mathbb T^{\mathbb N_0}: 2z_{j+1}=z_j\text{ for all }j\ge0\},
 \qquad c(t)_j=t/2^j\pmod1.
\]
The solenoid \(\Sigma\) is a closed subgroup of a compact metrizable group. Doubling is an automorphism, with inverse given by dropping the first coordinate. Denote its integer powers by \(z\mapsto 2^k z\). The continuous homomorphism \(c:\mathbb R\to\Sigma\) is injective, since \(t/2^j\) can be integral for every \(j\) only if \(t=0\). It intertwines these powers with the corresponding real dilations.

A finite list of open conditions on the coordinates can be imposed at any common depth \(l\) at least as large as the tested indices. Indeed \(z_j=2^{l-j}z_l\) for \(j\le l\), so take the intersection of the corresponding inverse images in the circle. Since \(c(2^lt)_l=t\bmod1\), the image of \(c\) is dense. Thus \(\Sigma\) is connected as the closure of the continuous image of \(\mathbb R\). For \(\theta\ne0\) the map \(J_\theta(r)=c(r\theta)\) is an injective homomorphism on \(D\). For irrational \(\theta\), even the integer translations are dense in \(\Sigma\). At depth \(l\) the values of \(J_\theta(2^l n)\), \(n\in\mathbb Z\), give the dense rotation by \(\theta\).

*The first action.* Take \(K=\partial Q\times\Sigma^Q\). The group \(Q\) acts on its boundary and shifts the coordinates. Each lamp \((r,k)\) acts in its coordinate by \(z\mapsto J_\theta(r)+2^k z\), with \(\theta\) irrational. These continuous maps compose according to the group law since \(J_\theta(2^k r)=2^kJ_\theta(r)\). First move the boundary point into the desired open set. Then the finite choice argument of Section 10.1, with \(\Sigma\) in place of the circle and \(c(\theta)\) in place of the rotation, supplies integer translations at the finitely many tested sites. This proves minimality.

*Simultaneous density.* For the second action choose reals \(\theta_i\), \(i\ge1\), linearly independent together with \(1\) over \(\mathbb Q\). For instance take the successive positive powers of a transcendental real, such as \(\pi\). A rational dependence would give a polynomial relation.

For a finite set \(F\) of indices let \(a=(\theta_i\bmod1)_{i\in F}\in\mathbb T^F\). No nonzero integer frequency \(m\) has \(\chi_m(a)=1\), where \(\chi_m(x)=\exp(2\pi\mathrm i\,m\cdot x)\). Otherwise \(\sum_{i\in F}m_i\theta_i\) would be integral. To prove density of \(\mathbb Z a\), consider its distance function \(f(x)=d(x,\mathbb Z a)\) in a translation-invariant metric. It is continuous and satisfies \(f(a+x)=f(x)\). Translation in the Haar integral gives
\[
             \widehat f(m)=\chi_{-m}(a)\widehat f(m).
\]
All Fourier coefficients off zero vanish. In particular the coefficients are absolutely summable, so Fourier inversion for continuous functions with summable coefficients makes \(f\) constant. Since \(f(0)=0\), the subgroup is dense.

Consequently \(r\mapsto(J_{\theta_i}(r))_{i\ge1}\) has dense image in \(\Sigma^{\mathbb N}\). For finitely many tests use a common depth \(l\) as above. At that depth \(r=2^l n\) gives exactly \(na\) on the tested indices. Use two independent choices of \(r\) to obtain a dense injective homomorphism
\[
      J:D^2\longrightarrow(\Sigma^2)^{\mathbb N},\qquad
      J(r,s)_i=(J_{\theta_i}(r),J_{\theta_i}(s)).
\]
Injectivity already follows from the first pair of coordinates.

*The second action.* Take \(K=\partial Q\times(\Sigma^2)^{\mathbb N}\). For \(v\in D^2,\ k\in\mathbb Z,\ A\in Q\), set
\[
                (v,k,A)(\xi,z)=(A\xi,J(v)+2^k A z),
\]
where \(A\) acts by its integer entries on each pair. The maps are continuous. On the dense subgroup \(J(D^2)\) the fiber formula sends \(J(w)\) to \(J(v+2^k A w)\) by additivity and compatibility with dilation. The affine maps on \(D^2\) compose according to the given semidirect product, so the action law follows on the entire fiber by continuity. After moving the boundary point by \(A\), a translation in \(J(D^2)\) takes the resulting fiber point into any prescribed nonempty open set. Thus this action too is minimal.

*Topological freeness and comparison.* If \(z\mapsto b+2^kz\) on \(\Sigma\) fixes a nonempty open set pointwise, subtract the equation at one point from those at nearby points. The subgroup fixed by \(2^k\) contains a neighborhood of zero. It is open, hence closed since its other cosets are open. Connectedness makes it all of \(\Sigma\). Evaluating at \(c(1)\) gives \(c(2^k)=c(1)\), so \(k=0\) and then \(b=0\).

In either action a move fixing a nonempty open set pointwise has trivial quotient by projection to the boundary and Section 10.1. In the first action project to each solenoid in turn. Each projection is open, so the affine argument and injectivity of \(J_\theta\) make every lamp trivial. In the second action one solenoid coordinate suffices to force \(k=0\). The remaining translation fixes a point, hence \(J(v)=0\) and \(v=0\). Both actions are topologically free and therefore faithful.

Both fibers contain closed cubes of every finite dimension. Vary \(c(t)\), \(0\le t\le1\), independently in finitely many distinct solenoids, fixing all other entries. These continuous injections from compact cubes into Hausdorff spaces are closed embeddings. An invariant probability would project to one on the boundary, and the list construction of Section 10.1 gives topological amenability by the solvable kernels. Thus Theorem A(c) and (d), respectively, give comparison.

## 11. What adding the lattice translations changes

Consider the group and action proposed as a test in [Gem26, Section 2.6]. Use the free matrix group \(F_2=\langle U,W\rangle\) from Section 10 and put
\[
 L=\mathbb Z^{(\mathbb Z^2)},\qquad
 \Gamma_0=(L\rtimes\mathbb Z^2)\rtimes F_2,\qquad
 K=\partial F_2\times\mathbb T^{\mathbb Z^2}.
\]
We may equally group the factors as \(L\rtimes(\mathbb Z^2\rtimes F_2)\). Indeed \((u,A)\) acts on lattice sites by \(v\mapsto u+Av\), and in either grouping the product is
\[
 (f,u,A)(f',u',A')=(f+(u,A)f',u+Au',AA'),
\]
with the induced shift on \(L\). Let \(\pi\) be projection to \(F_2\). For irrational \(\theta\) use the action
\[
 (f,u,A)(\xi,z)=(A\xi,z'),\qquad
 z'(v)=z(A^{-1}(v-u))+\theta f(v)\pmod 1 .
\]
The product law gives the action law, and each output circle coordinate depends continuously on one input coordinate. The space contains closed cubes of every finite dimension as in Section 10.1. Write \(H=L\rtimes F_2\) for the subgroup with \(u=0\). Use the same letter \(\pi\) for its restriction.

**Proposition 10 (two actions on one space).** Both \(H\) and \(\Gamma_0\) act minimally, topologically freely and topologically amenably without invariant probabilities. Both have comparison. For \(H\) the numbers \(m_\pi(O)\) are unbounded. For \(\Gamma_0\) they are all one.

**Proof.** The boundary and lamp argument of Section 10.1 gives minimality under \(H\) and excludes an invariant probability for either action. Varying just \(z(v)\) as there shows that an element fixing a nonempty open set pointwise fixes every lattice site. Evaluating at zero gives \(u=0\), then the two basis vectors give \(A=1\). Irrationality rules out any nonzero lamp. For topological amenability lift the boundary lists of Section 10.1 through the abelian kernel \(L\) for \(H\). For \(\Gamma_0\) lift first through \(\mathbb Z^2\) on the boundary, then through \(L\) on the product.

For \(H\), the fixed lattice site zero causes no difficulty. Take \(L\) as the normal subgroup in Section 5.1. Use pure matrix lifts and the common multiplier \(1\). Conjugating a lamp by a shifted lamp leaves it unchanged, since \(L\) is abelian. Thus \(Z=T\) works. Section 5 handles finite \(L\)-orbits directly and Lemma 3 gives comparison in the infinite-orbit case. Every move of \(H\) is a move of \(\Gamma_0\), so \(\Gamma_0\) has comparison too, by the last remark of Section 4.3. The first alternative of Theorem C will give it again, with distinct labels.

### 11.1. An obstruction on two sites

For \(H\) take an integer \(r\ge0\) and let the target require both \(z(e_1)\) and \(z(e_2)\) to belong to \(B(0,\ell/2)\) with \(\ell=1/(r+1)\), where \(e_1,e_2\) are the standard lattice basis vectors. A move with label \(A\) reads the two columns \(A^{-1}e_1,A^{-1}e_2\). We can assign one of these input sites to each matrix so that distinct matrices get distinct sites.

Choose the column \(x\) with larger absolute first coordinate. There is no tie, since the columns are \(e_1,e_2\) modulo two. Parity also determines the position of \(x\). If \(y,z\) are two possible partner columns, then
\[
       \det(x,y)=\det(x,z)=\eta\in\{1,-1\},\qquad
       \det(y,z)x=\eta(y-z).
\]
The first coordinate gives \(|\det(y,z)|\,|x_1|<2|x_1|\), and \(\det(y,z)\) is even since \(y,z\) agree modulo two. Thus the determinant vanishes and \(y=z\). Both columns, and hence the matrix, are determined by the chosen site.

In any proposed finite return cover with at most \(r\) moves per label, avoid the at most \(r\) translated balls at the site assigned to that label. Section 10.1 allows this, and the assignments use distinct sites. Fill the other coordinates arbitrarily. The resulting point is missed.

### 11.2. One digit for each tested site

We now use \(\Gamma_0\). Inside any nonempty open \(O\) choose a cylinder requiring \(\xi\in V\) and \(z(v_j)\in V_j\) at distinct sites \(v_1,\ldots,v_d\), with \(V,V_j\) nonempty and open. Take a finite return set \(D\subset F_2\) for \(V\), so that for each boundary point some \(a\in D\) sends it into \(V\). For \(d=0\) there is one empty digit vector. Take each label in \(D\) with zero translation and zero lamps. Suppose \(d\ge1\).

We want many different matrices to read from a small common set of sites. The shear \(U\) has infinite order. Choose a positive integer \(k\) larger than every \(l\ge0\) with \(U^{-l}\in D^{-1}D\). Then all \(aU^{-kn}\), \(a\in D,\ n\ge0\), are distinct. An equality with exponents \(n>n'\) would give \(U^{-k(n-n')}\in D^{-1}D\). Equal exponents determine \(a\) by cancellation.

For an integer radix \(M\ge2\) to be chosen, take a vector of integer digits \(t=(t_1,\ldots,t_d)\) and set
\[
       n(t)=\sum_{i=1}^d t_iM^{i-1},\qquad
       0\le t_i<M,\qquad A=aU^{-k n(t)} .
\]
Successive reductions modulo \(M\) and divisions by \(M\) recover all the digits. Each pair \((t,a)\) therefore gives a distinct label. For each \(t\) and boundary point \(\xi\), some \(a\in D\) sends \(U^{-k n(t)}\xi\) into \(V\).

Put \(c_{aj}=a^{-1}v_j\) and \(b_{aj}=(2k(c_{aj})_2,0)\). Then \(A^{-1}v_j=c_{aj}+n(t)b_{aj}\). Choose the lattice translation
\[
                    u_A=A\sum_{i=1}^d t_i M^{i-1} b_{ai}.
\]
Substitution gives
\[
 A^{-1}(v_j-u_A)=c_{aj}+
                 \sum_{i\ne j}t_iM^{i-1}(b_{aj}-b_{ai}).          \tag{10}
\]
The \(j\)-th input site is independent of the \(j\)-th digit. We can therefore specify a site by \(a,j\) and the other \(d-1\) digits. There are \(|D|d M^{d-1}\) such descriptions. Different descriptions may give the same site.

![A three by three array of digit pairs. The first input site is constant down each column and the second along each row.](figures/digits.png)
*Figure 3. Fix \(a\) and take two sites with three possible values of each digit. The nine matrices read at most six sites. The column determines the first site and the row determines the second. Some sites may coincide.*

### 11.3. Choosing the lamps

Use the finite nonempty set \(E\subset\mathbb Z^d\) and choice \(p:\mathbb T\to E\) from Section 10.1, so \(x+\theta p(x)_j\in V_j\) for all \(x,j\). For each digit vector \(t\) we will choose an array \(\lambda_t\) with one entry in \(E\) for each pair \((a,j)\). The lamp for label \(A=aU^{-k n(t)}\) will have
\[
                  f_A(v_j)=\big(\lambda_t(a,j)\big)_j
\]
and zero elsewhere. There are \(b=|E|^{|D|d}\) possible arrays.

A pattern assigns an element of \(E\) to each description in (10). There are \(b^{M^{d-1}}\) patterns. For any one pattern and digit vector \(t\), the pattern prescribes a single array. At \((a,j)\) take its value for the description obtained by dropping digit \(j\) of \(t\). We seek a list \((\lambda_t)_t\) matching each pattern at some \(t\), simultaneously for all \(a,j\) at that \(t\).

Take \(M=b(b-1)+2\). Then \(b(b-1)^M<b^M\). This is immediate for \(b=1\). Otherwise put \(c=b-1\) and use \(bc<M\) and \(Mc^{M-1}\le(c+1)^M\). The latter inequality follows by induction, multiplying the bound for \(M\) by \(c\) and adding \(c^M\le(c+1)^M\). Each pattern is missed by at most \((b-1)^{M^d}\) lists, since one array at every \(t\) must be avoided. The number missing some pattern is at most
\[
            b^{M^{d-1}} (b-1)^{M^d}<b^{M^d},
\]
by raising the strict inequality to the power \(M^{d-1}\). Thus a suitable list exists.

Given \((\xi,z)\), assign \(p(z(v))\) to each description of the site \(v\) in (10). Choose a matching \(t\), then \(a\in D\) bringing \(U^{-k n(t)}\xi\) into \(V\). For that matrix every output at \(v_j\) belongs to \(V_j\) by the choice of \(p\). This proves the return cover property. Its labels are distinct and every return cover is nonempty, so \(m_\pi(O)=1\). The free group has towers and \(K\) is infinite, so Theorem C gives comparison. \(\square\)

The difference between the two actions is visible in (10). With a lattice translation chosen separately for each matrix, one input site can serve many moves. Without the translations we can assign a separate site to each matrix and defeat all moves sharing its label.

## 12. The remaining question

For a minimal topologically amenable action on an infinite-dimensional compact metrizable space with no invariant probability, must \(K\prec V\) hold for every nonempty open \(V\)? We have not proved this in general, even with topological freeness. Theorem C answers the question about bounded repetitions but also identifies a limitation of that approach. In Proposition 10 the smaller group already has comparison and the repetitions are necessarily unbounded.

A more specific question is whether the growth bound in Theorem A(a) can be replaced by polynomial growth of each finitely generated subgroup, with no bound in terms of the number of generators. The estimate in Section 4.2 chooses the number of disjoint translates before choosing a lift. An exponent which depends on that lift does not justify the choice. The series argument handles some kernels with unbounded exponents and leaves this issue for general kernels.

## References

**[BP26]** Paolo Boldrini and Akshara Prasad, [*Topologically free minimal actions without dynamical comparison*](https://arxiv.org/abs/2607.01896v2), arXiv:2607.01896v2 (2026).

**[Gem26]** Gemini, *Research report on the open problems in Section 17 of Clopen Perfect Matchings, revision 28*, Paradoxical project, AI report, December 2026. See the accompanying revision 29 review for corrections.

**[GGKN23]** Eusebio Gardella, Shirly Geffen, Julian Kranz and Petr Naryshkin, [*Classifiability of crossed products by nonamenable groups*](https://doi.org/10.1515/crelle-2023-0012), Journal für die reine und angewandte Mathematik **797** (2023), 285–312. Cited by the numbering of [arXiv:2201.03409v3](https://arxiv.org/abs/2201.03409v3).

**[GHK26]** Shirly Geffen, Shanshan Hua and Julian Kranz, [*Dynamical comparison for local homeomorphisms*](https://arxiv.org/abs/2608.13000v2), arXiv:2608.13000v2 (2026).

**[LMW26]** Chunlin Liu, Xin Ma and Jianchao Wu, [*Groupoid strict comparison for ample groupoids: fiberwise supramenability and topological amenability*](https://arxiv.org/abs/2610.08511v1), arXiv:2610.08511v1 (2026).

**[Lup26]** Martino Lupini, [*Invariant traces and proper infiniteness in crossed products*](https://doi.org/10.5281/zenodo.24226211), Zenodo preprint, 14 November 2026.

**[Nar22]** Petr Naryshkin, [*Polynomial growth, comparison, and the small boundary property*](https://doi.org/10.1016/j.aim.2022.108519), Advances in Mathematics **406** (2022), article 108519. Cited by the numbering of [arXiv:2108.04670v3](https://arxiv.org/abs/2108.04670v3).

**[NP24]** Petr Naryshkin and Spyridon Petrakos, [*\(\mathcal Z\)-stability of crossed products by topological full groups*](https://arxiv.org/abs/2401.06006v1), arXiv:2401.06006v1 (12 January 2024). Later versions and the [published paper](https://doi.org/10.1093/imrn/rnaf016) have the title *Almost finiteness and groups of dynamical origin*.

**[Zir14]** Heinrich-Gregor Zirnstein, [*Growth of nilpotent groups*](https://hgzirnstein.de/downloads/2014-growth-nilpotent.pdf), seminar notes, 9 January 2014.
