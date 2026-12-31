The goal is truth, not credit.

# Periods of Clopen Equidecomposition

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

One Cantor space can be rearranged into four copies of itself, and hence into seven, yet no clopen rearrangement doubles it. Three copies can be doubled. We determine which pairs of copy counts can be joined by a clopen rearrangement. Below a threshold every count stands alone. From the threshold on, equality of counts modulo one integer is necessary and sufficient. The integer is the order of the constant one in the group of coinvariants.

For every countable nonamenable group a single free Borel action admits Cantor topologies giving every positive period and infinite period. Separately, each period occurs for a free minimal Cantor action of the group. For exact groups we can require topological amenability, which removes the threshold obstruction. We compute the integer relations on a space of ends of moving forests. This calculation also works when torsion rules out a normalized charge modulo the period.

## 1. When do three copies double?

Imagine we have cut a space into clopen pieces and moved them to make four copies. Repeating the operation on one copy gives seven. If we start with three copies and perform it once, we get six. Can we double a single copy? Our operation changes the count by three. To prove impossibility we must show that *every* allowed operation respects the same congruence.

### 1.1. The two numbers

Let a countable group \(\Gamma\) act by homeomorphisms on a nonempty compact metrizable zero-dimensional space \(X\), and let \(iX=X\times\{1,\ldots,i\}\) for \(i\geq1\). We write \(iX\approx jX\) if \(iX\) can be cut into finitely many clopen pieces from which one can make \(jX\) by moving each piece with an element of \(\Gamma\) and placing it in one of the \(j\) copies. So there are clopen sets \(P_1,\ldots,P_N\subseteq X\), elements \(g_l\in\Gamma\) and numbers \(a_l\) and \(b_l\) such that
\[
iX=\bigsqcup_{l=1}^NP_l\times\{a_l\},\qquad jX=\bigsqcup_{l=1}^Ng_lP_l\times\{b_l\}.
\]

The sets are clopen, meaning both closed and open. All actions are left actions. Unless otherwise specified, a space carrying an action is nonempty, compact, metrizable and zero-dimensional, and the group acts by homeomorphisms. The source and target labels may differ. In particular we can exchange material between copies when we double a stack.

Let \(C(X,\mathbb Z)\) be the group of all continuous functions \(X\to\mathbb Z\). The **period** of the action is the least integer \(k\geq1\) for which the constant function \(k\) is a finite sum of functions \(f-f\circ g\) with \(f\in C(X,\mathbb Z)\) and \(g\in\Gamma\). If there is no such integer, the period is \(\infty\). We say that \(\infty\) divides \(0\) but no other integer.

Write \(D_X\) for the subgroup of these **sums of differences**. In the quotient \(C(X,\mathbb Z)/D_X\), called the group of coinvariants, the period is the order of the class of \(1\). An equivariant continuous map \(W\to X\) pulls each equation on \(X\) back to \(W\).

An action of \(\Gamma\) by homeomorphisms on a compact metrizable space \(X\), zero-dimensional or not, is **topologically amenable** if for every finite \(F\subseteq\Gamma\) and every \(\varepsilon>0\) there is a map \(x\mapsto a_x\) from \(X\) to the set of all probabilities on \(\Gamma\) that is continuous for the norm of \(\ell^1(\Gamma)\) and satisfies \(\|a_{gx}-ga_x\|_1<\varepsilon\) for all \(g\in F\) and \(x\in X\). Here \((ga)(\gamma)=a(g^{-1}\gamma)\). A countable group is **exact** if it has such an action on some nonempty compact metrizable space. See [BO08, Chapter 5] and [RS12, Lemma 6.5].

**Theorem A (copies of a compact space).** Let \(k\) be the period of the action of \(\Gamma\) on \(X\).

(a) The period is infinite if and only if there is an invariant finitely additive function \(\nu\) on the clopen subsets of \(X\), with real values that may be negative, such that \(\nu(X)=1\).

(b) If \(iX\approx jX\), then \(k\) divides \(j-i\). If \(k\) is finite, then there is a number \(q\geq1\) such that, for \(i\neq j\), we have \(iX\approx jX\) exactly when \(i,j\geq q\) and \(k\) divides \(j-i\).

(c) Suppose that \(X\) contains two disjoint clopen sets that are both equidecomposable with \(X\) with clopen pieces. Then \(iX\approx jX\) for all \(i,j\geq1\) for which \(k\) divides \(j-i\). Moreover, for every \(m\geq2\) the space \(X\) can be cut into finitely many pieces, one of them open and the others closed, from which elements of \(\Gamma\) make \(m\) copies of \(X\).

(d) The hypothesis of (c) is satisfied if the action is topologically amenable and no Borel probability on \(X\) is invariant.

For finite period the *threshold* \(q\) is the first count that can change. If the period is infinite, no two different counts agree. For a topologically amenable action we have
\[
iX\approx jX\quad\Longleftrightarrow\quad k\mid(j-i).
\tag{1}
\]
Necessity follows from (b). If \(k=\infty\), divisibility forces \(i=j\). If \(k\) is finite, the constant \(k\) itself lies in \(D_X\) and is at least one. Starting with this function, the fitting and comparison argument of Section 2.3 gives the hypothesis of (c). For finite \(k\) the least stack that doubles then has size \(k\). In general it has size \(k\lceil q/k\rceil\).

![Counts one and two are isolated. The odd counts starting at three form one class and the even counts starting at four form another.](figures/threshold.png)
*Figure 1. Threshold three and period two. Two copies pass the congruence test for doubling but fall below the threshold. Four copies are the first stack that doubles.*

### 1.2. Fixing the group and the Borel action

Section 3 realizes every finite pair \((q,k)\). Our main concern is what survives when we prescribe the acting group. A Cantor space is a nonempty compact metrizable zero-dimensional space without isolated points. An action is free if only the identity fixes any given point. It is minimal if every orbit is dense. A Borel isomorphism of actions is an equivariant bijection measurable in both directions for the Borel sets.

**Theorem B (periods of free actions).** Let \(\Gamma\) be a countable nonamenable group. There are free actions of \(\Gamma\) by homeomorphisms on Cantor spaces \(Z_k\), \(k\in\{1,2,3,\ldots\}\cup\{\infty\}\), such that the action on \(Z_k\) has the period \(k\) and all these actions are isomorphic as Borel actions. If \(\Gamma\) is exact, they can be chosen topologically amenable.

Thus one can fix even the points, the Borel sets and the permutations of the points. Transport the topologies back along the isomorphisms. The clopen sets change, so the integer functions available for making differences change too.

**Theorem C (the period is not a Borel invariant).** Let \(\Gamma\) be a countable group that contains a nonabelian free subgroup. There are free actions of \(\Gamma\) by homeomorphisms on Cantor spaces \(Z_k\), \(k\in\{1,2,3,\ldots\}\cup\{\infty\}\), with the following properties.

(a) The action on \(Z_k\) has the period \(k\), and \(iZ_k\approx jZ_k\) for all \(i,j\geq1\) for which \(k\) divides \(j-i\).

(b) For every \(m\geq2\) each \(Z_k\) can be cut into \(2m\) nonempty pieces, each of them open or closed, from which elements of \(\Gamma\) make \(m\) copies of \(Z_k\).

(c) For any two of these spaces \(Z_k\) and \(Z_{k'}\) there is a Borel isomorphism \(Z_k\to Z_{k'}\) that commutes with the actions of \(\Gamma\).

If \(\Gamma\) is exact, these actions can be chosen topologically amenable.

The space \(Z_1\) can be cut into finitely many clopen pieces from which \(\Gamma\) makes two copies of it. With \(Z_2\) this is impossible, but the disjoint union of two copies of \(Z_2\) can be doubled with clopen pieces if pieces may also be moved from one copy to the other. For \(Z_\infty\) no number of copies is enough. Still, by (c) these three actions cannot be distinguished by their Borel sets, and by (b) each of the spaces can be doubled with four pieces that are open or closed.

### 1.3. Requiring dense orbits

**Theorem D (individual minimal models).** Let \(\Gamma\) be a countable nonamenable group. For each \(k\in\{1,2,\ldots\}\cup\{\infty\}\) there is a free minimal Cantor action of \(\Gamma\) of period \(k\). If \(\Gamma\) is exact, the action can be taken topologically amenable. For every finite \(k\) there is also a minimal subshift of period \(k\) on a finite alphabet whose product with a suitable free Cantor action still has period \(k\).

The subshift itself need not be free. Its symbols determine an integer flow. When the group contains a free subgroup of rank two, we use two bits per vertex for \(k=1\) and \(k+3\) bits per vertex for \(k\ge2\), one for each positive generator of the subgroup used in the construction. We prove Theorem D separately for each \(k\). Requiring the minimal actions for different \(k\) to be Borel isomorphic is the additional problem treated in the companion work on common minimal models.

For infinite period alone, Elek [Ele21, Theorem 1] gives a free minimal Cantor action with an invariant Borel probability for every countably infinite group. Theorem A(a) gives its period. Every realization of a finite period must dispense with an invariant probability. Even at infinite period the topological amenability clause of Theorem D requires a different example for an exact nonamenable group, as we explain at the end of Section 2.

For an amenable group every action on a nonempty compact Hausdorff space has an invariant Borel probability. First suppose the space has a clopen base. Push an invariant finitely additive probability on all subsets of \(\Gamma\) along an orbit map. If there were no invariant Borel probability, the separation argument of Section 2.3 would give a sum of differences at least one everywhere. Its integral against the finitely additive probability, computed on its finitely many clopen level sets, would be both zero and at least one. This argument uses compactness and a clopen base but does not require metrizability.

For the general case use the compact space of ultrafilters on \(\Gamma\), with the clopen base given by membership of a fixed subset. Left translation acts by homeomorphisms. An orbit map \(g\mapsto gx\) extends continuously by taking ultrafilter limits. The extension is equivariant by density of the principal ultrafilters. Push the invariant Borel probability forward along it.

Thus only infinite period occurs for amenable groups. For an infinite amenable group one can take a minimal closed invariant subsystem of the free action in Lemma 4. The same conclusion applies to the subsystem. An isolated point there would have an open orbit with closed invariant complement, so its orbit would be the entire compact discrete space, contrary to freeness for an infinite group.

### 1.4. What the constructions add

The type semigroup and its group completion give the setting for Theorem A [TW16], [RS12], [Mel25, §2.2]. The eventual repetition in Theorem A(b) is elementary. For part (d) we prove comparison for stacks of whole copies by a clopen matching argument. Liu, Ma and Wu [LMW26, Theorem B] prove a more general comparison theorem. See also [LMW26, Corollary D(1)] for minimal actions. Pure infiniteness gives room for two disjoint copies. Specifying that the copies exhaust the space requires the extra equation in the group of coinvariants.

The order \(r-1\) for the boundary of a free group of rank \(r\) is familiar [EM06, Example 33], [Mat15, §6.7.5]. Suzuki gives free minimal examples of this period [Suz17c, Theorem 4.10, Remark 4.11 and proof of Lemma 5.9] and of infinite order [Suz17b, proof of Theorem 4.1]. The exact-group case of clopen doubling already occurs in [ES16, Theorem 5.1 and Lemma 5.2].

Evington and Sibbel [ES26, Theorem B] construct for each \(k\geq2\) a second countable principal étale groupoid whose unit space is a Cantor space and whose reduced \(C^\ast\)-algebra is the Cuntz algebra \(\mathcal O_k\). The unit of \(\mathcal O_k\) has order \(k-1\) in \(K_0\). The group \(H_0\) of the groupoid takes the place of \(C(X,\mathbb Z)/D_X\) and maps to \(K_0\), with the constant one going to the unit. So the constant one has infinite order in \(H_0\), or an order divisible by \(k-1\). They do not determine it. Their groupoids come from topological graphs. Theorems B, C and D prescribe the acting group and the exact order.

Proposition 2 can be deduced from earlier work of Ara and Exel [AE14, Theorem 7.11]. They embed every finitely generated conical commutative monoid in the clopen type semigroup of an action of a finitely generated free group. Section 3.3 ends with the deduction.

The hard direction in Theorem B and Theorem D is exclusion. Making the constant \(k\) a sum of differences only proves that the period divides \(k\). A normalized invariant charge modulo \(k\) would give the reverse divisibility, but even an involution can rule out such a charge. Sections 4–7 replace it by an integral calculation on forests. Sections 8–9 use that calculation while keeping the Borel action fixed. Section 10 shows how to make an extension free and minimal without losing the period. Sections 11–14 build the minimal bases for this step. Section 15 brings the cases together.

**Formal verification.** The [Lean proofs](lean/README.md) check Theorems A–D and the numbered results by the arguments given here. The guide records the scope of the formalization and differences in bookkeeping. Lean checks the formal statements and proofs. It does not read the prose.

## 2. The threshold and the period

### 2.1. Counting without cancellation

**Classes of clopen sets.** We use the type semigroup of the action. It goes back to Tarski [TW16], and for clopen sets it was introduced in [RS12]. See also [Mel25]. Let \(\widehat\Gamma\) be the group of all maps \((x,l)\mapsto(gx,\pi(l))\) of \(X\times\{1,2,\ldots\}\), where \(g\in\Gamma\) and \(\pi\) is a permutation of \(\{1,2,\ldots\}\) that moves only finitely many numbers.

We consider the compact open subsets \(A\) of \(X\times\{1,2,\ldots\}\). Each of them is contained in some \(nX\). The **class** \([A]\) consists of all compact open sets that are equidecomposable with \(A\) under \(\widehat\Gamma\) with clopen pieces. If \(A\) and \(B\) are disjoint, let \([A]+[B]=[A\cup B]\). In general we first move \(B\) away from \(A\) by a permutation of the copies. In this way the classes form a commutative monoid \(M\) with the neutral element \(0=[\varnothing]\). We write \(a\leq b\) if \(b=a+c\) for some \(c\in M\). This means that a set of class \(a\) is equidecomposable, with clopen pieces, with a clopen subset of a given set of class \(b\).

Let \(u=[X\times\{1\}]\). Then \([iX]=iu\). By cutting the pieces further we can arrange that each of them lies in one copy of \(X\) and is moved into one copy. So \(iX\approx jX\) means that \(iu=ju\), and \(X\) contains two disjoint clopen sets that are both equidecomposable with \(X\) with clopen pieces exactly when \(2u\leq u\). For every \(c\in M\) there is an \(n\geq1\) with \(c\leq nu\).

For a continuous function \(f:X\to\{0,1,2,\ldots\}\) let \([f]\) be the class of the set \(\{(x,l):1\leq l\leq f(x)\}\). Then
\[
[f+f']=[f]+[f'],\qquad[f\circ g]=[f]\quad(g\in\Gamma).
\tag{2}
\]
For the first identity, divide \(X\) into finitely many clopen sets on which \(f\) and \(f'\) are constant. On each of them only copies have to be exchanged. For the second one, note that \((x,l)\mapsto(gx,l)\) maps the set that belongs to \(f\circ g\) onto the set that belongs to \(f\).

**Proof of Theorem A, parts (a) and (b).** Let \(D\) be the subgroup of \(C(X,\mathbb Z)\) that is generated by all functions \(f-f\circ g\). The integers \(c\) for which the constant function \(c\) belongs to \(D\) form a subgroup of \(\mathbb Z\). So the constant function \(c\) belongs to \(D\) exactly when the period \(k\) divides \(c\).

Let \(\nu\) be an invariant finitely additive function on the clopen subsets of \(X\) with values in an abelian group. For \(f\in C(X,\mathbb Z)\) put
\[
\nu(f)=\sum_{n\in\mathbb Z}n\,\nu(\{x\in X:f(x)=n\}).
\tag{3}
\]
This sum is finite, and \(\nu(f+f')=\nu(f)+\nu(f')\), as one sees by dividing \(X\) into clopen sets on which \(f\) and \(f'\) are constant. Since \(\nu\) is invariant, \(\nu(f\circ g)=\nu(f)\). So \(\nu(f)=0\) for all \(f\in D\). For a constant function \(c\) we have \(\nu(c)=c\,\nu(X)\).

(a) If \(\nu\) has real values and \(\nu(X)=1\), then every constant function \(c\in D\) satisfies \(c=\nu(c)=0\). So \(k=\infty\). Conversely, let \(k=\infty\). Then the constant function \(1\) generates an infinite cyclic subgroup of \(C(X,\mathbb Z)/D\). The homomorphism from this subgroup to \(\mathbb Q\) that takes \(1\) to \(1\) extends to all of \(C(X,\mathbb Z)/D\), because \(\mathbb Q\) is a divisible group. The values of the extension at the characteristic functions of the clopen sets give an invariant finitely additive function \(\nu\) with \(\nu(X)=1\). Its values are even rational.

Here is the extension argument in this countable setting. Clopens are finite unions from a countable base, so the quotient is countable. Adjoin its elements one at a time to the subgroup already treated. If no positive multiple of the new element \(x\) belongs to that subgroup, give it value zero. Otherwise let \(n\) be the least such positive multiplier and give \(x\) the value assigned to \(nx\), divided by \(n\). Every relation is respected since every multiplier that brings \(x\) into the subgroup is a multiple of \(n\).

(b) Let \(iX\approx jX\), with \(P_l\) and \(g_l\) as in the definition. If we count the pieces at each point of \(X\), we get \(i=\sum_l1_{P_l}\) and \(j=\sum_l1_{g_lP_l}\). Since \(1_{gP}=1_P\circ g^{-1}\), the constant function
\[
i-j=\sum_l\bigl(1_{P_l}-1_{P_l}\circ g_l^{-1}\bigr)
\]
belongs to \(D\). So \(k\) divides \(j-i\).

Now let \(k\) be finite, and write \(k=\sum_l(f_l-f_l\circ g_l)\) with finitely many \(f_l\in C(X,\mathbb Z)\) and \(g_l\in\Gamma\). We may add a constant to every \(f_l\), so we assume that \(f_l\geq0\). Let \(c=\sum_l[f_l]\). By (2)
\[
c=\Bigl[\sum_lf_l\Bigr]=\Bigl[k+\sum_lf_l\circ g_l\Bigr]=ku+c.
\]
Choose \(n\geq1\) and \(d\in M\) with \(c+d=nu\). Adding \(d\) we get
\[
nu=(n+k)u.
\tag{4}
\]
By (4) we may let \(q\) be the least positive integer with \(qu=(q+r)u\) for some \(r\geq1\). Adding \((i-q)u\) gives \(iu=(i+r)u\) for every \(i\ge q\). Iterating gives \(iu=(i+tr)u\) for every integer \(t\ge0\).

Choose \(t\) with \(q+tr\geq n\). Apply the iteration at \(i=q\) and at \(i=q+k\). Between these two equalities use (4) with \((q+tr-n)u\) added on each side. We obtain
\[
             qu=(q+tr)u=(q+tr+k)u=(q+k)u.
\]
This argument uses only addition in the monoid. Now \(iu=(i+k)u\) for all \(i\geq q\) by adding \((i-q)u\). Repeating this step from the smaller count gives \(iu=ju\) whenever \(i,j\geq q\) and \(k\) divides \(j-i\). Conversely, if \(iu=ju\) with \(i<j\), then \(i\geq q\) by the choice of \(q\), and we have seen that \(k\) divides \(j-i\). \(\square\)

**An invariant algebra.** Parts (a) and (b) hold for any invariant algebra \(\mathcal A\) of subsets of a nonempty set \(E\), using pieces in \(\mathcal A\) and integer functions with finite range and level sets in \(\mathcal A\). To see this, send \(x\in E\) to \(e(x)=(1_A(x))_{A\in\mathcal A}\) and let \(K\) be the closure of \(e(E)\) in \(\{0,1\}^{\mathcal A}\). Permuting coordinates by \((gz)_A=z_{g^{-1}A}\) makes \(e\) equivariant. The space \(K\) is compact and zero-dimensional. The proofs above work without metrizability. For an uncountable quotient in (a), well-order its elements and take unions of the compatible homomorphisms at limit stages.

The map \(U\mapsto e^{-1}(U)\) identifies the clopens of \(K\) with \(\mathcal A\). Indeed it is injective by density, each coordinate gives the corresponding set, and every clopen is a finite union of basic cylinders relative to \(K\) by compactness. Thus invariant finitely additive functions correspond in both directions. The same holds for integer functions, by applying the identification to the sets of a finite partition. Pullback commutes with differences and preserves constants, so the periods agree. Finally the two equations counting pieces at each point transfer in both directions, because an equality of continuous functions on the dense image holds everywhere. To recover the copy labels, order the pieces and give each occurrence at a source point its rank among the pieces containing that point. Do the same independently at the target. These ranks are constant on a finite partition in the algebra, using membership in the source pieces and the inverse images of the target pieces under the motion in question.

### 2.2. Two disjoint copies

**Proof of Theorem A, parts (c) and (d).** (c) Let \(u=2u+d\) with \(d\in M\). Inserting this repeatedly for one of the summands \(u\) we get
\[
u=mu+(m-1)d\qquad(m\geq1).
\tag{5}
\]
If \(k\) is finite, let \(q\) be as in (b). Then (5) with \(m=q\) gives
\[
u=qu+(q-1)d=(q+k)u+(q-1)d=(k+1)u.
\]
So \(iu=(i+k)u\) for all \(i\geq1\), and hence \(iu=ju\) for all \(i,j\geq1\) for which \(k\) divides \(j-i\). If \(k=\infty\), nothing has to be shown.

For the second assertion let \(m\geq2\). By (5) \(mu\leq u\). So there is a homeomorphism \(\psi\) of \(mX\) onto a clopen subset of \(X\) that is given piecewise by elements of \(\Gamma\). That is, \(mX\) is the disjoint union of finitely many sets \(Q_l\times\{j_l\}\) with \(Q_l\) clopen, and \(\psi(x,j_l)=g_lx\) for \(x\in Q_l\). Let \(\psi_1(x)=\psi(x,1)\), let \(L=X\setminus\psi(mX)\), and let
\[
E=\bigcup_{n\geq0}\psi_1^n(L).
\]
The sets \(\psi_1^n(L)\) are clopen, so \(E\) is open. We have \(E=L\cup\psi_1(E)\). Since \(L\) is disjoint from \(\psi(mX)\), and \(\psi\) is injective, it follows that \(\psi^{-1}(E)=E\times\{1\}\). So \(\psi\) maps \(mX\setminus(E\times\{1\})\) onto \(X\setminus E\). Now cut \(X\) into the open set \(E\) and the closed sets \(g_lQ_l\setminus E\). Leave \(E\) where it is and use it for the first copy, and apply \(g_l^{-1}\) to \(g_lQ_l\setminus E\) and use the result for copy \(j_l\). This gives exactly \(mX\). The argument is the usual proof of the Schröder–Bernstein theorem.

### 2.3. How comparison removes the threshold

(d) We first use the absence of an invariant probability to fit arbitrarily many copies into some fixed stack. We then use topological amenability to reduce the size of that stack.

**Fitting one extra copy.** There is a function \(p\in D_X\) with \(p\geq1\). Here is a separation proof of this form of Tarski's alternative [TW16]. Let \(V\) consist of those \(f\in C(X,\mathbb R)\) for which there is a bound \(B\geq0\) such that every real multiple \(tf\) is within \(B\) in the uniform norm of some member of \(D_X\). This is a vector subspace, since we can add bounds and absorb a scalar into \(t\). It contains every real difference \(h-h\circ g\). Indeed, round \(th\) to a continuous integer function with error at most one by taking a finite clopen partition subordinate to the open sets \(\{|th-j|<1\}\), \(j\in\mathbb Z\). The error in the difference is at most two, independently of \(t\).

If \(V\) contains a function \(f<-1\) everywhere, use \(t=-(B+1)\) to obtain the required \(p\). Otherwise the open convex set of such functions is disjoint from \(V\). Hahn–Banach separation gives a continuous linear functional \(\lambda\) with \(\lambda(f)<c\leq\lambda(v)\) for every such \(f\) and every \(v\in V\). Thus \(\lambda\) vanishes on \(V\), since it is bounded below there, and \(c\leq0\). Taking \(f=-2\) gives \(\lambda(1)>0\). For \(h\geq0\), taking \(f=-2-th\) for all \(t>0\) gives \(\lambda(h)\geq0\). By the Riesz representation theorem \(\lambda/\lambda(1)\) gives a Borel probability, invariant since \(\lambda\) vanishes on all real differences. This is a contradiction.

Write \(p=\sum_l(f_l-f_l\circ g_l)\) and add constants to make the \(f_l\) nonnegative. Then \(\sum_l f_l=1+\sum_l f_l\circ g_l+h\) with \(h=p-1\geq0\). By (2), \(c=\sum_l[f_l]\) satisfies \(c=u+c+[h]\). Adding a complement \(d\) with \(c+d=nu\) gives \(nu=(n+1)u+[h]\). Thus \((n+1)u\leq nu\), and adding \(u\) and iterating gives \((n+j)u\leq nu\) for every \(j\geq0\).

**Three choices at each source.** We prove the comparison we need for whole copies. For the general groupoid result see [LMW26, Theorem B]. We claim that
\[
3au\leq2bu\quad\Longrightarrow\quad au\leq bu
\]
for positive integers \(a,b\). The hypothesis gives an injection on clopen pieces from three copies of \(aX\) into two copies of \(bX\). At each source \(v=(x,l)\in aX\) we have three choices, numbered \(1,2,3\). Each has a locally constant label \((h,r,c)\) giving its target \((hx,r)\in bX\) and its color \(c\in\{0,1\}\), the copy of \(bX\) used. Two choices compete if they have the same target and opposite colors. By injectivity each choice has at most one competitor, possibly at the same source. A locally constant selection of one choice at every source with no competing pair proves the claim. Indeed, forgetting the colors gives an injection, since choices of the same color already have distinct targets.

If a competitor has label \((h',r,1-c)\), its source is \((gx,l')\), where \(g=(h')^{-1}h\). All possible \(g\) form a finite set \(F\), using the finitely many motions in the injection. We can test for a competitor by trying these labels and source indices and checking the label at \((gx,l')\). Thus the test is clopen, as is any fixed finite number of successive tests involving locally constant data. In particular we need no test for equality of two varying points of \(X\).

**Improving a partial selection.** Allow sources to be unmatched, keeping the selection locally constant and free of competing pairs. Call a choice free if neither it nor a competitor is selected. The sources reached at depth zero are the unmatched ones. From a reached source we can step to any source whose selected choice competes with one at the first source. A reached source of positive depth has a unique predecessor, determined by its selected choice. Consequently its depth is unique, since tracing predecessors ends at an unmatched source.

For any prescribed \(N\) we can arrange that no source reached at depth less than \(N\) has a free choice, without unmatching any matched source. Suppose this holds for depths less than \(d\). For one color, mark all free choices of this color at depth \(d\). Work back toward depth zero. Whenever \(v\) has a mark and positive depth, mark at its predecessor the unique competitor of the choice selected at \(v\). Fix a rule that selects one choice from each nonempty set of marks. Apply it simultaneously at all marked sources, leaving the other sources unchanged. The tests for depth, freedom and marks use only a bounded number of steps to competitors, so these decisions are clopen. The newly taken free choices have the same color, so none compete with each other. Every other newly taken choice competes only with an old selection that is dropped, since every mark differs from the old selection there. Thus there is still no competing pair.

After the change, every source reached at depth at most \(d\) was reached at that depth before and had no marks. This holds at depth zero, since every source with a mark is now matched. In the induction step the predecessor was unmarked. The step from it cannot lead to a newly selected choice. Such a choice either took a formerly free target, which would have given the predecessor a free choice below depth \(d\), or competed with an old selection at a marked predecessor. So the step was already present and its endpoint retained its selection. Also any free choice now at a reached source of depth at most \(d\) was free before. If its competitor had been dropped, that competitor would have been selected at a marked source with our source as predecessor. Our source would then also have been marked. Hence at depth \(d\) there are no free choices of the treated color. Repeating with the other color proves the induction step. Start at \(d=0\) and stop after \(d=N-1\).

**A finite table.** Choose continuous probabilities \(a_x\) as in topological amenability for \(F\) and error \(1/10\). By compactness some finite \(S\subseteq\Gamma\) has \(a_x(S)>9/10\) for every \(x\). Indeed the open sets given by these inequalities cover \(X\) as \(S\) varies, and we can take a finite union of the indexing sets. Put \(T=S\cup FS\), \(W=\{1,\ldots,a\}\times T\) and \(N=2^{|W|}+1\).

At \(z\in X\), the entry \((l,s)\in W\) represents the source \((sz,l)\). List pairs of choices at entries \((l,s),(l',t)\) with labels \((h,r,c),(h',r,1-c)\) for which \(t=(h')^{-1}hs\). These pairs project to competing pairs. Equality is tested in the group, so the table is locally constant in \(z\), even when stabilizers vary.

Regard the listed pairs as edges on the entries of the table. In each connected component, try to mark at most one choice per entry so that every listed pair has a marked endpoint. Fix such marks wherever possible. On the other components any marking with at most one choice per entry will do. Make the decision once for each table, independently of the point producing it.

Suppose a partial selection has been improved so that no free choice occurs below depth \(N\). Then every component containing an entry over an unmatched source admits such marks. To prove this, let \(U_j\subseteq W\) consist of entries over sources reached at depth at most \(j\). For some \(j<N\) we have \(U_j=U_{j+1}\), since these sets increase and there are only \(2^{|W|}\) subsets. For a listed pair at an entry in \(U_j\), the choice there cannot be free. Thus one of the two projected choices is selected, by uniqueness of the competitor. If the choice there is selected, the other entry projects to the predecessor. Otherwise it projects to a source reached in at most \(j+1\) steps. In either case the other entry belongs to \(U_j\). Thus \(U_j\) consists of whole components and the projected selections provide the required marks there. In particular our fixed marks meet every listed pair in these components.

**Using the probabilities.** Let \(m_z(l,s)\) be the choice marked at \((l,s)\) in the table at \(z\), or zero if none is marked. Give choice \(i\) at \(v=(x,l)\) the weight
\[
w_i(v)=\sum_{s\in T} a_x(s)\,
  1_{\{m_{s^{-1}x}(l,s)=i\}}.
\]
The weights are continuous by local constancy of the tables and continuity of the probabilities. Their sum at a source is at most one since each entry has at most one mark. Select a choice of weight less than \(2/5\) at each source, using a finite clopen partition subordinate to the three open sets. Unmatch every source involved in a competing pair of selections, then improve the resulting partial selection to depth \(N\).

If \(v=(x,l)\) is still unmatched, its original choice \(i\) competed with the original choice \(j\) at some \(v'=(gx,l')\), with \(g=(h')^{-1}h\) as above. For each \(s\in S\) the two entries \((l,s),(l',gs)\) occur in the same table, since \((gs)^{-1}gx=s^{-1}x\). The pair is listed and at least one endpoint is marked. Thus the two weights together include at least the smaller of \(a_x(s)\) and \(a_{gx}(gs)\) for each \(s\in S\). Summing, and using injectivity of \(s\mapsto gs\), gives
\[
w_i(v)+w_j(v')\geq a_x(S)-\sum_{s\in S}|a_{gx}(gs)-a_x(s)|
  >9/10-1/10=4/5.
\]
This contradicts the two original choices of weight less than \(2/5\). Thus the selection is complete, proving comparison.

Finally \(3^n(2u)\leq nu\leq2^n u\) by the first step and \(n\leq2^n\). Applying comparison \(n\) times gives \(2u\leq u\). \(\square\)

If a topologically amenable action has an invariant Borel probability \(\mu\), the group is amenable. Indeed for \(F\) finite and error \(1/(m+1)\), the probabilities in the definition give a finitely additive probability \(P(A)=\int a_x(A)\,d\mu(x)\) on all subsets of \(\Gamma\). The integrand is continuous because evaluation on a set is Lipschitz for the norm of \(\ell^1(\Gamma)\). For \(g\in F\) we have \(|P(gA)-P(A)|\leq1/(m+1)\) by invariance and the norm estimate. Take a common ultrafilter limit as \(F\) increases and \(m\) tends to infinity, using an ultrafilter containing all tails. Every value lies in \([0,1]\), so the limit exists for every \(A\). It preserves finite additivity and normalization and is invariant under every \(g\).

## 3. Reading a period from a word

### 3.1. Signed values on clopen sets

**Charges.** Let \(R\) be a commutative ring with a unit element. We allow the zero ring \(\mathbb Z/1\mathbb Z\), for which the following statements are trivial, and ring homomorphisms take \(1\) to \(1\). An **\(R\)-charge** for the action of \(\Gamma\) on \(X\) is an invariant finitely additive function \(\nu\) on the clopen subsets of \(X\) with values in \(R\) and with \(\nu(X)=1\). By Theorem A(a) the period is infinite exactly when there is an \(\mathbb R\)-charge. If there is a \(\mathbb Z/n\mathbb Z\)-charge and the period is finite, then \(n\) divides the period, because by (3) a constant function \(c\in D\) satisfies \(c\cdot1=0\) in \(\mathbb Z/n\mathbb Z\).

We shall use the following simple facts. A ring homomorphism \(R\to R'\) turns an \(R\)-charge into an \(R'\)-charge. If \(X'\to X\) is a continuous map that commutes with the actions of \(\Gamma\), and \(X'\) has an \(R\)-charge \(\nu'\), then the values of \(\nu'\) at the preimages of clopen sets give an \(R\)-charge on \(X\). If \(\Gamma\) fixes a point \(x_0\in X\), then there is a \(\mathbb Z\)-charge with the value \(1\) at the clopen sets that contain \(x_0\) and the value \(0\) at the others.

Suppose that no Borel probability on \(X\) is invariant. Then every \(\mathbb R\)-charge \(\nu\) is unbounded above even on individual clopen sets. Otherwise put
\[
\nu^+(U)=\sup\{\nu(V): V\subseteq U,\ V\text{ clopen}\}.
\]
This is finite, invariant and nonnegative, with \(\nu^+(X)\geq1\). For disjoint clopens \(U,W\), splitting each \(V\subseteq U\cup W\) at \(U\) and \(W\) gives \(\nu^+(U\cup W)\leq\nu^+(U)+\nu^+(W)\). Conversely, take unions of two clopen subsets approaching the two suprema independently. Thus \(\nu^+/\nu^+(X)\) is a nonnegative charge. By (3) it gives value at least one to the function \(p\geq1\) from Section 2.3 and value zero to it since \(p\in D_X\). This contradiction proves the assertion. Taking \(\nu(U)\) arbitrarily large and greater than one shows that \(|\nu(U)|+|\nu(X\setminus U)|\) is unbounded over partitions into two nonempty clopen sets.

### 3.2. The free boundary

Let \(\overline K\) consist of the reduced finite and infinite words on a finite free basis and its inverses. Pad each finite word, including the empty word, by an infinite string of stop symbols. The conditions of no cancellation and no letter after a stop are closed in the product of finite alphabets. Thus the space is compact, metrizable and zero-dimensional. Finite words are isolated. The infinite words form \(\partial K\). Left multiplication by one letter either removes the initial letter or prefixes a letter, on two clopen domains. It is a homeomorphism with inverse given by the inverse letter.

**Lemma 1 (words in a free group).** Let \(K\) be a free group with the basis \(d_1,\ldots,d_r\), \(r\geq2\), and let \(\overline K\) and \(\partial K\) be as above, with \(K\) acting from the left.

(a) The action on \(\overline K\) has a \(\mathbb Z\)-charge.

(b) The action on \(\partial K\) has a \(\mathbb Z/(r-1)\mathbb Z\)-charge.

**Proof.** (a) For a finite reduced word \(w\neq1\) let \(\lambda(w)=1\) if the last letter of \(w\) is one of \(d_1,\ldots,d_r\), and \(\lambda(w)=0\) if it is one of their inverses. Let \([w]\) be the set of all words in \(\overline K\) that begin with \(w\). Let \(U\subseteq\overline K\) be clopen. If \(N\geq1\) is large enough, then \(U\) is the disjoint union of all sets \(\{w\}\subseteq U\) with \(|w|<N\) and all sets \([w]\subseteq U\) with \(|w|=N\). Let \(\nu(U)\) be the sum that contains the summand \({-(r-1)}\) for each of the former sets and the summand \(\lambda(w)\) for each of the latter sets.

This number does not depend on \(N\). For if we pass from \(N\) to \(N+1\), then every set \([w]\) with \(|w|=N\) is divided into \(\{w\}\) and the sets \([ws]\), where \(s\) runs through all letters except the inverse \(t^{-1}\) of the last letter \(t\) of \(w\). Among all \(2r\) letters, \(r\) have the value \(\lambda=1\), and \(\lambda(t^{-1})=1-\lambda(t)=1-\lambda(w)\). So the sum of the numbers \(\lambda(ws)\) is \(r-1+\lambda(w)\), and together with the summand \({-(r-1)}\) of \(\{w\}\) this gives \(\lambda(w)\). Hence \(\nu\) is well defined and finitely additive. With \(N=1\) we get \(\nu(\overline K)={-(r-1)}+r=1\).

Let \(t\) be a letter. Use the partition of \(U\) at depth \(N\ge2\). Each singleton goes to another singleton of the same value \({-(r-1)}\). For a cylinder \([w]\) with \(|w|=N\), either \(t\) cancels the first letter of \(w\) or it prefixes a new letter. In the first case a nonempty suffix remains. In both cases the reduced word \(tw\) has the same last letter as \(w\), and every reduced continuation of either word is a reduced continuation of the other. Thus \(t[w]=[tw]\) and \(\lambda(tw)=\lambda(w)\).

The image cylinders may have depths \(N-1\) and \(N+1\). By the refinement calculation, each contributes \(\lambda(tw)\) even if we refine them all to depth \(N+1\). Every image singleton has length at most \(N\), so this is a common depth for the entire partition of \(tU\). Hence \(\nu(tU)=\nu(U)\). Invariance under the letters gives invariance under \(K\).

(b) The set \(\partial K\) is closed in \(\overline K\). So every clopen subset \(U\) of \(\partial K\) has the form \(U=U'\cap\partial K\) with a clopen set \(U'\subseteq\overline K\). If \(U''\) is another choice, then the set of all points that belong to exactly one of the sets \(U'\) and \(U''\) is compact and consists of finite words, which are isolated points. So this set is finite. By the proof of (a) each point has the value \({-(r-1)}\). So \(\nu(U')\) and \(\nu(U'')\) differ by a multiple of \(r-1\), and the residue class of \(\nu(U')\) modulo \(r-1\) depends only on \(U\). It is a finitely additive function of \(U\), because for disjoint sets \(U_1\) and \(U_2\) the sets \(U_1'\) and \(U_2'\) can be chosen disjoint. It is invariant, because \(tU'\) is a possible choice for \(tU\), and its value at \(\partial K\) is the class of \(\nu(\overline K)=1\). \(\square\)

**Pieces of the boundary.** In Lemma 1 let \(C_K(t)\) be the set of all words in \(\partial K\) that begin with the letter \(t\). The \(2r\) clopen sets \(C_K(d_j^{\pm1})\) partition \(\partial K\), and cancelling a first letter gives
\[
\partial K=C_K(d_j)\sqcup d_jC_K(d_j^{-1})\qquad(1\leq j\leq r).
\tag{6}
\]
So \(\partial K\) can be cut into \(2r\) clopen pieces that make \(r\) copies of it. Copy \(j\) has the motions \(1\) and \(d_j\).

By Theorem A(b) the period divides \(r-1\), and by Lemma 1(b) it is divisible by \(r-1\). So it is \(r-1\). For \(r=4\) this gives the opening example. The eight cylinders split into four pairs, each making the whole boundary. Repeating the operation on one copy gives seven copies. Starting with three and applying it to one gives six, whereas the charge modulo three prevents doubling one copy.

### 3.3. All thresholds

**Proposition 2 (the number \(q\)).** For all integers \(q\geq1\) and \(k\geq1\) there is a countable group that acts by homeomorphisms on a nonempty compact metrizable zero-dimensional space \(X\) such that, for \(i\neq j\), we have \(iX\approx jX\) exactly when \(i,j\geq q\) and \(k\) divides \(j-i\).

**Proof.** We use the same Cantor space \(X=\{0,1\}^{\mathbb N}\) and the same free group on countably many generators for all \(q,k\). First we assign values to clopen sets to distinguish the required counts. Then we construct the motions that realize the first equality. We triple both parameters so that each motion has a spare clopen on which to work.

For \(m\geq0\) put
\[
ma=\bigl(\min(m,3q),\,m\bmod 3k\bigr).
\]
These pairs form a finite commutative monoid \(D\) generated by \(a\), with addition in the first coordinate stopped at \(3q\) and addition in the second modulo \(3k\). It is a cone, meaning that only two zeros can sum to zero. For \(i\ne j\),
\[
i(3a)=j(3a)\quad\Longleftrightarrow\quad
 i,j\geq q\ \text{ and }\ k\mid(j-i).
\]

**Refining equal sums.** We use the method of [Paper 2, §10.1](../matching-spectra/offlinepaper.html#10-1-a-value-that-detects-small-counts) with \(D\) in place of the truncated box. Here is a direct proof of the special case of Wehrung's embedding theorem [Weh05, Corollary 2.7] that we need. We embed \(D\) in a countable cone \(Q\) in which \(ny=x\) is solvable for every \(x\) and positive \(n\), and two finite lists of equal sum are the row and column sums of a matrix over \(Q\).

To adjoin an \(n\)-th root of a nonzero \(x\) in a cone \(H\), identify pairs \((b,j)\in H\times\{0,1,\ldots\}\) that have the same
\[
\bigl(j\bmod n,\ b+\lceil j/n\rceil x\bigr).
\]
This respects addition, since the increase in the ceiling on adding a fixed nonnegative integer depends only on the residue. Only \((0,0)\) represents zero, since a positive multiple of \(x\) cannot vanish in a cone. Thus the quotient is a cone. The map \(b\mapsto[(b,0)]\) is injective and \([(0,1)]\) is the required root.

For \(b+c=d+e\) adjoin four entries of a two-by-two matrix, imposing the row sums \(b,c\) and column sums \(d,e\). If a row or column sum vanishes, put zeros there and fill the opposite row or column with the two prescribed sums in the other direction. Otherwise each replacement of a row or column by its sum, or the reverse, preserves whether an expression is zero, since all margins are nonzero. Here expressions before imposing the relations consist of an old element and four nonnegative multiplicities, so the quotient is a cone. To check injectivity, start from an old element. At every step the two diagonal sums of the new multiplicities agree, since a row or column adds one to each diagonal. Remove as many complete columns as possible. The remainder consists of copies of a single row, since the difference between upper and lower multiplicities is the same in both columns. Evaluate these columns and rows by their prescribed sums and add the old part. This value is unchanged by every replacement. Indeed adding a column just adds its value, and adding a row either adds one residual row or turns an opposite residual row into two columns, using \(b+c=d+e\). Thus two old elements identified by the relations were equal already.

Iterate these embeddings, enumerating the requests at each stage and treating all the lists in diagonal order. Each stage is countable, since adjoining finitely many generators and taking a quotient preserve countability. The union is countable by indexing elements by a stage and a position in its enumeration. All terms of any finite request belong to one stage, so that request is eventually met. Two-by-two refinement gives finite refinement by first grouping all but the first column, then refining the grouped column repeatedly. This gives two rows and any number of columns. Now group all but the first row and repeat.

**Moving the pieces.** By the clopen partition construction in the same section of Paper 2 we have a finitely additive \(Q\)-valued function \(\mu\) on the clopens of \(X\) with \(\mu(X)=3a\ne0\), nonzero on every nonempty clopen. Every decomposition of \(\mu(U)\) into a finite sum is realized by a clopen partition of \(U\) with those values, allowing empty parts for zero entries. This is the splitting property of [BP26, Definition 2.12]. Two clopens of equal value admit a value-preserving homeomorphism. Indeed one can match successive clopen cuts on alternate sides, prescribing both values at each cut. Enumerating the clopens on both sides makes the nested matched cells determine a unique point on each side, giving the homeomorphism.

Partition \(X\) into three clopens of value \(a\) each. Refine \(3q\,a=3(q+k)\,a\) into a matrix with \(3q\) rows and \(3(q+k)\) columns, every row and column of sum \(a\). Use the rows to partition the three clopens in each of the \(q\) source copies, and the columns to partition them in each of the \(q+k\) target copies.

Each entry pairs clopens \(A,B\) of equal value in \(X\). Since each of \(A,B\) lies in one of the three original clopens, at least one of the three is disjoint from both. It contains a clopen \(C\) of that same value, since the entry is a summand of \(a\). Exchange \(A\) and \(C\) by a value-preserving homeomorphism and its inverse, fixing the complement. Then exchange \(C\) and \(B\) in the same way. The composition takes \(A\) to \(B\), even if \(A,B\) overlap. Empty entries need no motion.

Assign these compositions to the free generators, repeating them as necessary. Every group element preserves \(\mu\). The matched pieces give \(qX\approx(q+k)X\), and adding copies and iterating gives all the required equalities. Conversely, summing the values of the pieces of any equidecomposition gives \(i(3a)=j(3a)\), so the displayed test excludes every other equality. \(\square\)

The period is \(k\). Indeed the first equality forces a finite period dividing \(k\), and by Theorem A(b) adding the period gives an equality for all sufficiently large counts. The test forces \(k\) to divide that period.

Let \(q\geq2\). By Theorem A(c) the space \(X\) does not contain two disjoint clopen sets that are both equidecomposable with \(X\) with clopen pieces. By Theorem A(a) no Borel probability on \(X\) is invariant, because the period is finite. So by Theorem A(d) the action is not topologically amenable.

**A proof from the theorem of Ara and Exel.** For \(q=1\) the boundary of the free group of rank \(k+1\) in Section 3.2 is an example. Let \(q\geq2\), and consider the commutative monoid with one generator \(u\) and the relation \(qu=(q+k)u\). By [AE14, Theorem 7.11 and the proofs of Corollaries 7.6 and 7.12] there are an action of a finitely generated free group \(F\) on a compact metrizable zero-dimensional space \(Z\) and a clopen set \(A\subseteq Z\) whose type represents \(u\). So for \(i\neq j\) we have \(iA\approx jA\) exactly when \(i,j\geq q\) and \(k\) divides \(j-i\). It remains to make \(A\) the whole space.

Let \(H\) be the group of all homeomorphisms of \(A\) that agree with elements of \(F\) on the members of some finite clopen partition of \(A\). It is countable, because \(A\) has only countably many clopen subsets. A rearrangement of copies of \(A\) by \(H\) is one by \(F\) after we subdivide the pieces. For the converse let \(P\subseteq A\) be clopen, and let \(g\in F\) with \(gP\subseteq A\). We show that every \(x\in P\) has a clopen neighborhood on which \(g\) agrees with an element of \(H\). By compactness we can then subdivide each piece of a rearrangement by \(F\) and move the parts by \(H\).

If \(gx\neq x\), choose a clopen neighborhood \(U\subseteq P\) of \(x\) with \(U\cap gU=\varnothing\), exchange \(U\) and \(gU\) by \(g\) and \(g^{-1}\), and fix the rest of \(A\). Let \(gx=x\). The orbit of \(x\) meets \(A\) in an infinite set, because \(qA\approx(q+k)A\) gives a bijection between \(q\) and \(q+k\) copies of this set, which contains \(x\). So we can choose \(h\in F\) with \(y=hx\in A\) and \(y\neq x\). By the first case, applied to small clopen neighborhoods of \(x\) and \(y\), some elements of \(H\) agree with \(h\) near \(x\) and with \(gh^{-1}\) near \(y\), since \(gh^{-1}y=x\neq y\). Their product agrees with \(g\) near \(x\). So \(H\) acts on \(A\) as Proposition 2 requires. \(\square\)

The direct proof above uses one Cantor space and one free group on countably many generators for all \(q\) and \(k\). In [AE14] the free group has rank \(2q+k\), and the space also depends on \(q\) and \(k\).

## 4. Charges and the obstruction from torsion

### 4.1. Products and free actions

**Lemma 3 (products and coinduced actions).** (a) Let \(\Gamma\) act by homeomorphisms on countably many nonempty compact metrizable zero-dimensional spaces \(X_t\), \(t\in T\). If each of these actions has an \(R\)-charge, then so has the action \(g(x_t)=(gx_t)\) on the product \(\prod_tX_t\).

(b) Let \(\Delta\) be a subgroup of \(\Gamma\) that acts by homeomorphisms on a nonempty compact metrizable zero-dimensional space \(X\). Let \(\mathrm{Co}_\Delta^\Gamma X\) be the space of all functions \(f:\Gamma\to X\) with \(f(\gamma\delta)=\delta^{-1}f(\gamma)\) for all \(\gamma\in\Gamma\) and \(\delta\in\Delta\), with the topology of pointwise convergence, and let \(\Gamma\) act on it by \((gf)(\gamma)=f(g^{-1}\gamma)\). This is a nonempty compact metrizable zero-dimensional space, \(\Gamma\) acts by homeomorphisms, and \(f\mapsto f(1)\) is a continuous map onto \(X\) that commutes with the actions of \(\Delta\). If the action of \(\Delta\) on \(X\) has an \(R\)-charge, then so has the action of \(\Gamma\) on \(\mathrm{Co}_\Delta^\Gamma X\).

**Proof.** (a) Let \(\nu_t\) be the charges. A *box* is a product \(\prod_tU_t\) of clopen sets \(U_t\subseteq X_t\) with \(U_t=X_t\) for all but finitely many \(t\). Its value is the product of the numbers \(\nu_t(U_t)\) with \(U_t\neq X_t\). A clopen set \(W\) in the product space is a finite union of boxes, because it is compact and open. So we can choose finitely many indices, and for each of them a finite clopen partition of the factor \(X_t\), such that \(W\) is a disjoint union of boxes that are formed by members of these partitions. For any finite disjoint decomposition of \(W\) into boxes, let \(\nu(W)\) be the sum of their values.

To see why the sum is independent of the decomposition, first divide one box into finitely many disjoint boxes. Its indicator is the sum of their indicators. In one coordinate at a time, sum both sides against the charge of that factor, using a finite clopen partition that refines all the sides in that coordinate. Additivity replaces each side indicator by the value of the side. A missing coordinate contributes \(\nu_t(X_t)=1\). After the finitely many relevant coordinates have been used, the value of the original box is the sum of the values of its parts. Now intersect the boxes of two decompositions of \(W\). Summing over these intersections by rows and by columns gives the same total. Thus \(\nu(W)\) is well defined. Joining decompositions of disjoint clopen sets proves additivity. A homeomorphism of the product that takes every box to a box with the same value preserves \(\nu\). In particular \(\nu\) is invariant under \(\Gamma\).

(b) Choose an element \(s(t)\) in every coset \(t\in\Gamma/\Delta\). The values \(f(s(t))\) of a function \(f\in\mathrm{Co}_\Delta^\Gamma X\) can be prescribed arbitrarily, and they determine \(f\). So the space is homeomorphic to the product of copies of \(X\), one for every coset. Clearly \(f\mapsto f(1)\) is continuous and onto, and \((\delta f)(1)=f(\delta^{-1})=\delta f(1)\) for \(\delta\in\Delta\). For \(g\in\Gamma\) and a coset \(t\) we have \(g^{-1}s(gt)=s(t)\delta\) for some \(\delta\in\Delta\), and so
\[
(gf)(s(gt))=f(s(t)\delta)=\delta^{-1}f(s(t)).
\]
Thus \(g\) permutes the factors of the product and acts on each of them by an element of \(\Delta\). If \(X\) has an \(R\)-charge that is invariant under \(\Delta\), then \(g\) takes every box to a box with the same value. So the function \(\nu\) in the proof of (a) is an \(R\)-charge for the action of \(\Gamma\). \(\square\)

**Lemma 4 (a free action with a charge).** Let \(\Gamma\) be a countable infinite group, and let \(R\) be a commutative ring with a unit element in which the order of every element of finite order of \(\Gamma\) is invertible. Then \(\Gamma\) has a free action by homeomorphisms on a Cantor space with an \(R\)-charge.

**Proof.** For \(g\neq1\) let \(\langle g\rangle\) act on a finite set \(V_g\) as follows. If \(g\) has the finite order \(d\), then \(V_g=\langle g\rangle\) with multiplication from the left, and every point has the value \(1/d\). If \(g\) has infinite order, then \(V_g\) has five points, \(g\) permutes two of them cyclically and also the other three, the first two points have the value \({-1}\) and the other three have the value \(1\). In both cases the sum of the values is \(1\). So they give an \(R\)-charge for the action of \(\langle g\rangle\) on \(V_g\).

The element \(g\) fixes no point of \(V_g\). So it fixes no point of \(\mathrm{Co}_{\langle g\rangle}^\Gamma V_g\), because \(f\mapsto f(1)\) commutes with \(g\). Let \(Y\) be the product of all these spaces, with \(g\) running through the elements \(g\neq1\) of \(\Gamma\). By Lemma 3 the action of \(\Gamma\) on \(Y\) has an \(R\)-charge. It is free, because every \(g\neq1\) moves all points of one of the factors. The space \(Y\) is homeomorphic to a product of infinitely many finite sets with at least two points, so it is a Cantor space. \(\square\)

**Proposition 5 (values of a charge).** Let \(\Gamma\) be a countable infinite group, and let \(R\) be a commutative ring with a unit element. The group \(\Gamma\) has a free action by homeomorphisms on a Cantor space with an \(R\)-charge if and only if the order of every element of finite order is invertible in \(R\).

**Proof.** If the orders are invertible, then Lemma 4 gives an action with an \(R\)-charge. Conversely, let \(\Gamma\) act freely by homeomorphisms on a Cantor space \(Z\) with the \(R\)-charge \(\nu\), and let \(g\in\Gamma\) have the finite order \(d\). Every point of \(Z\) has a clopen neighborhood \(U\) for which the sets \(U,gU,\ldots,g^{d-1}U\) are pairwise disjoint. Let \(Z=U_1\cup\cdots\cup U_n\) with such sets. Put \(T_0=\varnothing\), and let \(T_j\) be the union of \(T_{j-1}\) and of all points of \(U_j\) that do not belong to \(\bigcup_ig^iT_{j-1}\). By induction the sets \(g^iT_j\), \(0\leq i<d\), are pairwise disjoint, and their union contains \(U_1\cup\cdots\cup U_j\). So \(Z\) is the disjoint union of the clopen sets \(g^iT_n\), \(0\leq i<d\). Hence \(1=\nu(Z)=d\,\nu(T_n)\), and \(d\) is invertible.

For example a free involution partitions the space into two translates. A charge with values modulo two would give \(1=2\nu(T)=0\). So an action of period two with a free involution must be certified some other way.

(7) *Let \(\Gamma\) act on \(X\) and \(X'\), and suppose that \(X'\) has a \(\mathbb Z\)-charge \(\nu\). If a constant \(m\) is a sum of differences on \(X\times X'\), then it is one on \(X\).* For \(f\in C(X\times X',\mathbb Z)\) let \((If)(x)\) be the value of \(\nu\) at the function \(x'\mapsto f(x,x')\), as in (3). By compactness there is a finite clopen partition of \(X\) such that this function is the same for all \(x\) in one of its members. So \(If\in C(X,\mathbb Z)\). Since \(\nu\) is invariant, \(I(f\circ g)=(If)\circ g\). Moreover \(I\) is additive, and \(I(m)=m\). So we can apply \(I\) to the equation for \(m\).

For two factors this gives a useful way to compute the charge of Lemma 3(a). If \(X\) has an \(R\)-charge \(\mu\), then \(f\mapsto\mu(If)\) is additive, invariant and takes \(1\) to \(1\). On a rectangle \(U\times V\) it gives \(\nu(V)\mu(U)\). If both charges take values in \(R\), first sum in the second variable as above, then sum the resulting locally constant \(R\)-valued function against \(\mu\), multiplying each value by the charge of its level set. This gives the same rectangle formula. In both cases the formula determines the charge on all clopen sets by finite disjoint decomposition.

### 4.2. An integer charge without an invariant probability

**Proposition 6 (an auxiliary compact space).** Every countable nonamenable group acts on a nonempty compact metrizable zero-dimensional space \(X\) with a \(\mathbb Z\)-charge and no invariant Borel probability. If the group is exact, the action can be chosen topologically amenable.

**Proof.** We use the same way of obtaining an integer charge twice. In this section the coordinates record a bounded flow. In Section 4.3 they record probabilities.

**A charge from closed inequalities.** Let \(\mathcal K\) be a nonempty compact convex subset of a real topological vector space, and let \(h_i\), \(i\in I\), be countably many continuous real affine functions on it. Suppose \(\Gamma\) acts by homeomorphisms on \(\mathcal K\) and permutes the tests, with \(h_{gi}(gy)=h_i(y)\). Put
\[
c(y)_i=1_{\{h_i(y)\geq0\}},\qquad
X=\overline{\{c(y):y\in\mathcal K\}}\subseteq\{0,1\}^{I}.
\]
The shift \((gx)_i=x_{g^{-1}i}\) preserves these patterns and their closure, giving an action by homeomorphisms on a nonempty compact metrizable zero-dimensional space. We assign value one to every nonempty cylinder requiring ones on a finite set of coordinates, and zero to the empty set. The unrestricted cylinder has value one.

Every clopen indicator is an integral linear combination of these cylinder indicators. Indeed compactness reduces the description to finitely many bits, and a zero requirement on a bit contributes the factor \(1-c_i\). For a finite \(J\subseteq I\), density shows that the cylinder requiring ones on \(J\) is nonempty exactly when
\[
D_J=\{y\in\mathcal K:h_i(y)\geq0\ \text{for every }i\in J\}
\]
is nonempty. Write \(\chi(D)=1\) for nonempty \(D\) and \(\chi(\varnothing)=0\). To make our assignment independent of the linear combination, it suffices to show for every finite list of these sets and integers \(n_J\) that
\[
\sum_J n_J1_{D_J}=0\quad\Longrightarrow\quad\sum_J n_J\chi(D_J)=0.
\]
We allow the ambient compact convex set to be empty here.

Induct on the number of tests appearing, the case of no tests being immediate. Choose one test \(h\geq0\). Take \(t<0\) greater than the maximum of \(h\) on each nonempty \(D_J\) lying entirely in \(h<0\). This is possible by compactness and finiteness. For every \(D=D_J\),
\[
\chi(D)=\chi(D\cap\{h\geq0\})+\chi(D\cap\{h\leq t\})
                 -\chi(D\cap\{h=t\}).
\]
Indeed if \(D\) meets \(h\geq0\), it meets \(h\leq t\) exactly when it meets \(h=t\), by convexity. Otherwise the formula follows from the choice of \(t\). Restrict the relation to the three indicated compact convex parts of \(\mathcal K\). In the first part erase the test \(h\geq0\), and in the other two discard every term requiring it. Apply induction on each part and combine the three equalities by the formula. This proves the implication. Thus extending the prescribed values linearly gives a well-defined finitely additive function on clopens. It is invariant since translation permutes the cylinders and preserves their nonemptiness.

**A flow with positive divergence.** Apply [Paper 1, Cor. 8.2](../prescribed-coverage/offlinepaper.html#8-2-the-clopen-tarski-alternative) to left translation on the countable discrete group \(\Gamma\), a free action. We get a finite set \(U\subseteq\Gamma\) and a partition of \(\Gamma\) into sets \(P_{g,j}\), \(g\in U\), \(j=1,2\), allowing empty sets. For each \(j\) the sets \(gP_{g,j}\), \(g\in U\), partition \(\Gamma\). Put \(S=U\times\{1,2\}\), \(\delta_{(g,j)}=g\) and \(N=|S|+1\).

Let \(\mathcal K\) consist of the arrays \(y\in[0,N]^{\Gamma\times S}\) satisfying
\[
\sum_{s\in S}\bigl(y(b\delta_s,s)-y(b,s)\bigr)\geq N
      \qquad(b\in\Gamma).
\]
This is a closed convex subset of a compact product, invariant under \((gy)(b,s)=y(g^{-1}b,s)\). To see that it is nonempty, set \(y(b,s)=N1_{P_{g,j}}(b^{-1})\) for \(s=(g,j)\). The unshifted terms sum to \(N\). The shifted terms sum to \(N\) for each \(j\), since \((bg)^{-1}\in P_{g,j}\) exactly when \(b^{-1}\in gP_{g,j}\). The difference is \(N\).

Use the tests \(y(b,s)\geq l\) for \(b\in\Gamma\), \(s\in S\) and positive integers \(l\). Write \(X\) for the resulting space with its integer charge. For \(s\in S\) let \(f_s(x)\) count the ones at \((1,s,l)\) for \(1\leq l\leq N\). On an actual pattern \(c(y)\), this reads \(\lfloor y(1,s)\rfloor\), and \(f_s(\delta_s^{-1}c(y))\) reads \(\lfloor y(\delta_s,s)\rfloor\). Rounding down decreases each difference by at most one, so
\[
\sum_{s\in S}\bigl(f_s(\delta_s^{-1}x)-f_s(x)\bigr)\geq N-|S|=1.
\]
It holds first for actual patterns and then throughout \(X\) by continuity and density. An invariant probability would give the left side integral zero. In fact (3) rules out even an invariant finitely additive probability on the clopens.

### 4.3. Retaining topological amenability

Let \(\Gamma\) be exact. We first construct a topologically amenable action with an integer charge. By definition there is a topologically amenable action on a nonempty compact metrizable space \(Y\). For each \(i=(F,n)\) with \(F\subseteq\Gamma\) finite and \(n\geq0\) an integer, choose a continuous map \(a_i\) from \(Y\) to the probabilities on \(\Gamma\) with error less than \(1/(n+1)\) on \(F\). Let \(I\) be the set of these indices. Associate to \(y\in Y\) the array
\[
p_y(b,i)=a_i(b^{-1}y)\qquad (b\in\Gamma,\ i\in I).
\]
Let \(\mathcal K\) be the closed convex hull of these arrays in the product of the spaces \(\ell^1(\Gamma)\), each with its norm topology. The map \(y\mapsto p_y\) is continuous and equivariant for the shift \((gp)(b,i)=p(g^{-1}b,i)\), so \(\mathcal K\) is invariant.

The set \(\mathcal K\) is compact. In each coordinate the original range is compact. Its convex hull is totally bounded. Indeed, replacing each point in a convex combination by a point of a finite \(\varepsilon/2\)-net changes the combination by at most \(\varepsilon/2\). The convex hull of the net is compact as a continuous image of a finite simplex. A finite \(\varepsilon/2\)-net for this hull is therefore an \(\varepsilon\)-net for the original convex hull. Completeness gives compactness of the closed convex hull in that coordinate. Thus \(\mathcal K\) is closed in a product of compact sets. Each \(p\in\mathcal K\) has probabilities as entries, and for \(i=(F,n)\) and \(g\in F\) we have
\[
\|p(g^{-1},i)-g p(1,i)\|_1\leq1/(n+1).
\]
Both requirements are closed and convex and hold on the original arrays.

Apply Section 4.2 to all tests \(p(b,i)(s)\geq t\), \(s\in\Gamma,\ t\in\mathbb Q\), obtaining a space \(Z\) with an integer charge. Each \(z\in Z\) determines a unique array \(p\in\mathcal K\). Require \(p(b,i)(s)\geq t\) for a one and \(p(b,i)(s)\leq t\) for a zero. This relation is closed in \(Z\times\mathcal K\). Its projection onto \(Z\) is compact and contains the dense set of actual patterns. A rational strictly between two distinct values rules out two compatible arrays. Thus the first projection is a continuous bijection of a compact space onto \(Z\), hence a homeomorphism. The resulting map \(z\mapsto q_z\) is continuous and equivariant, since translation permutes the tests.

For a given \(F,\varepsilon\) choose \(i=(F,n)\) with \(1/(n+1)<\varepsilon\). The map \(z\mapsto q_z(1,i)\) is continuous in norm, and \(q_{gz}(1,i)=q_z(g^{-1},i)\). The displayed bound gives topological amenability. Now take the product of \(Z\) with the space \(X\) of Section 4.2. Apply the slice formula after (7) to the two integer charges. The first projection pulls back the probability maps, and an invariant probability would project onto one on \(X\). This proves Proposition 6. \(\square\)

Suppose \(\Gamma\) is nonamenable and its finite element orders are invertible in \(R\). Take the product of the free action of Lemma 4 with the space \(X\) of Proposition 6. The slice formula after (7) combines the \(R\)-charge on the first factor with the integer charge on \(X\). The product action is free, and an invariant probability would project to one on \(X\). There are no isolated points since the first factor has none. Thus the free Cantor action in Proposition 5 can also be required to have no invariant probability and, for an exact group, to be topologically amenable by pulling back the probability maps from \(X\).

## 5. A flow from a choice of ends

An end in a tree gives a direction at each vertex. When the edges already have directions, we can record the disagreements by bits. If every vertex has \(k+1\) outgoing edges, the outgoing sum of the bits minus their incoming sum will be \(k\). Why should the period be as large as \(k\)? A function might read bits in several trees at once, even as the trees themselves vary. We shall show that every new relation on the base comes from weighting the vertex equations, with one weight per tree.

As in §1.1, we write \(C(S,\mathbb Z)_\Gamma=C(S,\mathbb Z)/D_S\) for the group of coinvariants and \([f]\) for the class of \(f\). Thus \([f]=[f\circ g]\) for \(g\in\Gamma\).

### 5.1. Varying the forest

Fix a countably infinite group \(\Gamma\) acting on a compact metrizable zero-dimensional space \(S\) by homeomorphisms. Let \(L\) be a nonempty finite set of layers. On \(V=\Gamma\times L\) put \(g(\gamma,l)=(g\gamma,l)\). For each \(x\in S\) let \(\mathcal F_x\) be a directed graph whose vertices are the elements of a set \(V_x\subseteq V\), called the *active* vertices. We make four assumptions.

(a) For every \(v\in V\) the set of all \(x\) with \(v\in V_x\) is clopen, and \(V_{gx}=gV_x\).

(b) There is a set \(\mathcal E\subseteq V\times V\), a union of finitely many orbits of \(\Gamma\), that contains all edges of all graphs \(\mathcal F_x\). For every \(e\in\mathcal E\) the set of all \(x\) for which \(e\) is an edge of \(\mathcal F_x\) is clopen. The edges of \(\mathcal F_{gx}\) are the pairs \(ge\), where \(e\) is an edge of \(\mathcal F_x\).

(c) If the directions are ignored, then \(\mathcal F_x\) is a forest. In particular loops, double edges and oppositely oriented pairs are excluded.

(d) At every active vertex \(v\) at least two edges begin. We write \(r_v(x)+1\) for their number, so \(r_v(x)\geq1\), and we put \(r_v(x)=0\) if \(v\) is not active for \(x\).

Each vertex has only finitely many possible neighbors. Indeed in each orbit of edges there is at most one edge beginning at a given vertex and at most one ending there, since \(\Gamma\) acts freely on \(V\). Thus \(r_v\in C(S,\mathbb Z)\) and \(r_{gv}(gx)=r_v(x)\). The family is **of type \(k\)** if all vertices are active and \(r_v=k\) everywhere.

Every active vertex has degree at least two, so every component \(T\) is an infinite tree. At a vertex of degree two both edges point out. Two such vertices cannot be adjacent, and every ray therefore has branching vertices arbitrarily far along it.

A ray is a one-sided infinite path without repeated vertices. An *end* of \(T\) is a choice of a ray from each vertex subject to two conditions. First, whenever a ray reaches a vertex \(w\), it continues along the ray from \(w\). Second, on each edge exactly one endpoint takes that edge as its first step. Thus the rays from adjacent vertices have a common tail, and by following a finite path the same holds for any two vertices. Conversely, a common tail determines the ray from any vertex uniquely, since paths in a tree are unique.

### 5.2. The equation at one vertex

Let \(\Omega\) be the set of pairs \((x,\omega)\) where \(x\in S\) and \(\omega\) chooses an end in each component of \(\mathcal F_x\). At each active vertex draw an arrow along the first step of its ray. This puts one arrow on each present edge. For \(e\in\mathcal E\) put \(p_e=1\) if the edge is present and the arrow points to its initial vertex, and \(p_e=0\) otherwise. Exactly one arrow leaves each active vertex. Hence
\[
\sum_{e\text{ begins at }v}p_e-\sum_{e\text{ ends at }v}p_e=r_v
\tag{8}
\]
where both sides vanish at inactive vertices. To check (8), count only present edges. If the edge leading to the end begins at \(v\), exactly one outgoing bit vanishes and all incoming bits vanish. If it ends at \(v\), every outgoing bit is one and precisely one incoming bit is one.

![The edge toward the chosen end is the unique edge directed away from each vertex after reorientation by the bits.](figures/ends.png)
*Figure 2. The end is to the right. Read the labels in the original directions. Both vertices have the same outgoing sum minus incoming sum.*

Conversely, suppose that bits \(p_e\) satisfy (8) for a given \(x\), and are zero on absent edges. On a present edge \(e=(v,w)\) draw the arrow towards \(v\) if \(p_e=1\) and towards \(w\) if \(p_e=0\). The number of arrows leaving an active vertex is its original outdegree minus the left side of (8), hence one. Following the arrows gives a ray, since no edge can be retraced and there are no cycles. These rays are coherent, since every continuation is prescribed by the arrows. Thus the bits come from exactly one choice \(\omega\).

Give \(\Omega\) the topology induced by \(x\) and the bits \(p_e\). Its image in \(S\times\{0,1\}^{\mathcal E}\) is closed, since each condition uses only finitely many bits and clopen tests on \(x\). So \(\Omega\) is compact, metrizable and zero-dimensional. Reading the first step at a given active vertex is continuous, since only finitely many edges can meet it. The group \(\Gamma\) acts by homeomorphisms with \(p_{ge}(gz)=p_e(z)\). The projection to \(S\) is continuous, equivariant and onto.

Here is a direct proof of surjectivity that also allows one prescribed active vertex to have no outgoing arrow. At every other active vertex choose one neighbor to point to. Require that on each edge exactly one endpoint points to the other. For a finite set of active vertices make the choices there, allowing neighbors outside the set and imposing the edge condition only inside. Repeatedly remove a vertex with at most one neighbor in the set, avoiding the prescribed vertex if present. Such a vertex exists in a finite forest while any vertex other than the prescribed one remains. Restore the removed vertices in reverse order. Point to the one neighbor already present if it exists and does not point back. Otherwise choose a neighbor outside the current set, possible by the degree bound. All conditions are closed in the product of the finite lists of choices, and any finite collection holds by this construction. Compactness gives the required arrows.

When all vertices are active we also use the following observation.

(9) *For a family of type \(k\), let \(L'\subseteq L\), and suppose that no edge of any of the graphs \(\mathcal F_x\) joins \(\Gamma\times L'\) to \(\Gamma\times(L\setminus L')\). Then the constant \(k|L'|\) is a sum of differences on \(\Omega\).*

For \(i,j\in L'\) and \(s\in\Gamma\) take the edges \(e=((1,i),(s,j))\) in \(\mathcal E\). This is a finite list. In the sum of (8) over \((1,l)\), \(l\in L'\), the outgoing term for \(e\) pairs with the incoming term for \(s^{-1}e=((s^{-1},i),(1,j))\). Indeed \(p_{s^{-1}e}=p_e\circ s\). All possible edges across the two sets of layers have bit zero. So
\[
 k|L'|=\sum_e(p_e-p_e\circ s),
\]
where \(s\) is the first coordinate of the terminal vertex of \(e\).

### 5.3. The reverse implication

Suppose now that no nonidentity element of finite order fixes any point of \(S\). By projection we regard functions on \(S\) as functions on \(\Omega\).

**Lemma 7 (relations on the base).** Let \(f\in C(S,\mathbb Z)\) be a sum of differences on \(\Omega\). Then there is a function \(a\) with integral values on the pairs \((x,v)\), \(x\in S\), \(v\in V\), with the following properties. It is continuous in \(x\) for every \(v\), and \(a(gx,gv)=a(x,v)\) for \(g\in\Gamma\). It is zero if \(v\) is not active for \(x\), and for every \(x\) it is constant on every component of \(\mathcal F_x\). Finally
\[
[f]=\Bigl[\sum_{l\in L}a(x,(1,l))\,r_{(1,l)}(x)\Bigr]
\]
in \(C(S,\mathbb Z)_\Gamma\).

Conversely, each such weight gives a relation. Multiply (8) at \((1,l)\) by \(a(x,(1,l))\) and sum over \(l\). In the pairing of (9) the weights still agree after translation wherever the edge is present, and elsewhere the bit vanishes. So the weighted sum is a sum of differences. The proof of Lemma 7 occupies §§6–7.4.

We can ensure the hypothesis on elements of finite order by adding a factor. For each \(g\ne1\) of finite order let \(\langle g\rangle\) act on itself by left multiplication. Put
\[
Y=\prod_g\mathrm{Co}_{\langle g\rangle}^\Gamma\langle g\rangle,
\tag{10}
\]
with the product over all such \(g\), taking a one-point space for the empty product. Each such \(g\) acts without fixed points on \(Y\), since evaluation at \(1\) on its own factor commutes with \(g\).

By Lemma 3(b), \(Y\) is a product of finite sets \(Y_j\) indexed by the disjoint union \(J\) of the coset spaces \(\Gamma/\langle g\rangle\). An element \(\gamma\) carries coordinate \(j\) to coordinate \(\gamma j\) by a bijection \(Y_j\to Y_{\gamma j}\). Each index has finite stabilizer, a conjugate of \(\langle g\rangle\). The uniform weights on the finite groups give invariant \(\mathbb Q\)-charges. Lemma 3 gives one on \(Y\).

**Proposition 8 (choosing ends).** Let \(\Gamma\) be a countable infinite group, and let the graphs \(\mathcal F_x\) form a family of forests of type \(k\) over a space \(X\) on which \(\Gamma\) acts with a \(\mathbb Z\)-charge. If a constant is a sum of differences on \(\Omega\times Y\), then it is divisible by \(k\).

Here \(\Omega\) is formed over \(X\) alone. For a single layer, (9) and Proposition 8 give period \(k\) on both \(\Omega\) and \(\Omega\times Y\). The same holds whenever two sets of layers as in (9) have relatively prime sizes. Indeed an integral combination of the two constants gives \(k\) on \(\Omega\), and any equation there pulls back to \(\Omega\times Y\).

## 6. What one stop contributes

### 6.1. Allowing a tree to have a root

**Proof of Lemma 7.** We enlarge \(\Omega\) by allowing the arrows in a tree to lead to a vertex. We can then move that vertex across one edge while keeping every other tree fixed. We shall extend the functions in the given equation to this larger space. We first measure the resulting error at a single stop. Then we show that the errors from finitely many stops add. Section 7 removes the remaining error by sums of differences and brings the equation back to \(S\).

Over each \(x\) put one arrow on each present edge. At an active vertex allow either one outgoing arrow or none. In the latter case put a **stop** there. Inactive vertices have no arrow and no stop. These states \(z\) form a compact zero-dimensional space \(\bar\Omega\). Indeed at each vertex we can record the neighbor to which it points, or the empty choice. The list is finite and the conditions on incident arrows are closed. The action translates all the data. Use the bits \(p_e\) of §5.2 and write \(s_v\) for the indicator of a stop at \(v\). All these functions are continuous. Counting the outgoing arrows now gives
\[
 \sum_{e\text{ begins at }v}p_e-\sum_{e\text{ ends at }v}p_e=r_v+s_v .
\tag{11}
\]

At a stop every incident arrow points in. Moving out along any path we see that the arrows point back all the way. So the tree has just one stop. Conversely, the construction in §5.2 gives a state with a single stop at any prescribed active vertex. Trees without a stop are oriented towards an end, by §5.2. In particular \(\Omega\) is the closed set of states without stops.

Write the given relation on \(\Omega\) as \(f=\sum_i(h_i-h_i\circ g_i)\). Each \(h_i\) has finite range and extends continuously to \(\bar\Omega\). Indeed we can separate its finitely many closed fibers by disjoint clopen neighborhoods and assign any one value elsewhere. Use the same letters for the extensions and put
\[
 F(z)= f(x)-\sum_i\bigl(h_i(z)-h_i(g_i z)\bigr).
\tag{12}
\]
Since \(F\) vanishes on \(\Omega\), the compact set where it is nonzero is covered by the stop conditions at a finite set \(D\) of vertices. For a state with finitely many stops put
\[
 \Sigma(z)=\sum_{g\in\Gamma}F(gz).
\tag{13}
\]
Only finitely many terms are nonzero. Each needs a stop carried into \(D\), and there is at most one group element carrying a specified vertex to another.

This sum is unchanged by translation. It is also unchanged when, over the same \(x\), we change finitely many arrows or stops. Indeed every continuous integer function on \(\bar\Omega\) reads only finitely many vertices besides \(x\), by a finite cover by basic open sets on which it is constant. Thus for two such states \(z,z'\) the difference \(h_i(gz)-h_i(gz')\) can be nonzero only when \(g\) sends a changed vertex into that finite list. Subtract the two sums (13) and reindex these finite contributions by \(g\mapsto g_i g\). They cancel. In particular we can slide a stop along a finite path by reversing the arrows on it.

### 6.2. An end in a different tree

(14) *When the only stop is at \(v\), the sum \(\Sigma\) depends only on \(x\) and \(v\).*

Fix \(x\). With the stop at \(v=(b,l)\), the sum reads only the choices at \(K=bU\) for a fixed finite \(U\subseteq V\). Indeed translate the stop to \((1,l)\), list the finitely many terms allowed by \(D\), and take the union of the vertices they read over all \(l\).

Take one state with this stop as reference. Call the neighbor to which an arrow points the *parent* of its starting vertex, using the reference arrows throughout. The children of \(u\) and their descendants, together with \(u\), form its *cone*. In another state with the same stop the tree of \(v\) is unchanged. Call a vertex changed if its outgoing arrow differs from the reference arrow. It must now point to a child. That child must also change, and the parent must now point back. Thus the changed vertices form disjoint lines. Below a changed vertex \(u\) they follow a single descending ray in its cone, since any changed descendant forces a change at every vertex back to \(u\). We may replace this ray by any descending ray from \(u\), leaving everything outside the cone fixed. Use the reference arrows off the new ray inside the cone. Each edge then carries just one arrow.

We show that such a replacement preserves \(\Sigma\). First, for each vertex \(t\) in a tree without a stop and each integer \(N\geq0\) there is a finite set \(J(t,N)\) such that any set of at most \(N\) vertices disjoint from \(J(t,N)\) can be avoided by a descending ray from \(t\). Consider first a vertex reached from its parent along an edge in the original direction of \(\mathcal F_x\). At least two original edges lead out to children of the same kind. For \(N=0\) just continue along these edges. For \(N+1\) take the union of \(\{t\}\) and the sets \(J(c,N)\) over all children \(c\) reached along original outgoing edges. Their cones are disjoint, so at least one contains at most \(N\) of the vertices to avoid. Continue in that cone by induction. For a general \(t\), first take one original outgoing edge to a child \(c\) and use \(\{t\}\cup J(c,N)\).

On each of the two rays from \(u\) go far enough to reach a vertex \(t\) whose cone misses \(K\). It suffices to go deeper than all vertices of \(K\) in the cone of \(u\). Choose a new stop position \(v'=(b',l')\) in the tree of \(v\) so that \(K'=b'U\) misses each initial segment from \(u\) through the chosen \(t\) and the corresponding set \(J(t,|U|)\). Only finitely many \(b'\) are forbidden, and the tree is infinite with finitely many layers. In each state redirect the tail from its \(t\) to avoid \(K'\). This preserves its reading at \(K\). Now the states agree on \(K'\), since inside the cone of \(u\) both use the reference arrows there. Slide the stop to \(v'\) in both states. The slides make identical changes, so the new readings agree. By Section 6.1 the original sums agree as well.

Finally, starting at a changed vertex in \(K\), follow its parents until we reach an ancestor \(u\) outside \(K\) with a side branch missing \(K\). Such branches occur arbitrarily far along the line by Section 5.1 and are disjoint. Replace the descending ray from \(u\) by one in that branch. This removes the chosen discrepancy and introduces none on \(K\). Repeating finitely often gives the reference reading without changing \(\Sigma\), proving (14).

Call the common value \(a(x,v)\), and put it equal to zero at inactive vertices. The weight in Lemma 7 will be its negative. The slide and translation rules give
\[
 a(x,v)=a(x,w)\quad(v,w\text{ in one tree}),\qquad
 a(gx,gv)=a(x,v).
\tag{15}
\]
For fixed \(v\), the states with exactly that stop form a compact set mapping onto the clopen set of \(x\) where \(v\) is active. The conditions \(s_v=1\) and \(s_w=0\) for all \(w\ne v\) are closed. In (13) only the finitely many \(g\) with \(gv\in D\) can contribute, so the sum is continuous on this compact set. Being constant on the fibers it descends continuously, since a continuous surjection from a compact space to a Hausdorff space is a quotient map.

### 6.3. Separating several stops

Subtract the contribution of stops over the identity. Put
\[
 G(z)=F(z)-\sum_{l\in L} a(x,(1,l))s_{(1,l)}(z).
\tag{16}
\]
For a state with finitely many stops, summing the subtracted term over all translates counts \(a(x,v)\) once per stop \(v\), by (15). Indeed \(b^{-1}\) is the unique element taking \((b,l)\) to \((1,l)\). Thus the total \(\sum_gG(gz)\) is unchanged by a slide. It vanishes for zero or one stop. We claim that it vanishes for every finite number of stops.

Here is the finite test that lets us separate them. Enlarge \(D\) by the vertices over \(1\), so \(G\ne0\) still requires a stop in \(D\). For a finite \(T\subseteq V\) let \(Q(T)=\{g:gT\cap D\ne\varnothing\}\), a finite set. If the total vanishes whenever all stops lie in \(T\), then
\[
 \sum_{g\in Q(T)}G(gz)=0
\tag{17}
\]
whenever all stops in some fixed finite region \(E_T\) lie in \(T\). Indeed the sum is continuous and agrees with the total if all stops lie in \(T\). Cover its compact nonzero set by finitely many stop conditions outside \(T\), and let \(E_T\) consist of the vertices they test.

Suppose the claim holds for fewer than \(n\) stops, where \(n\ge2\). In a state with \(n\) stops let \(T\) consist of all but one of them. Apply (17) to \(T\) and to each singleton \(\{(1,l)\}\). Slide the remaining stop to \(q=(b,l)\) in its own tree so that
\[
 q\notin E_T,\qquad bE_{\{(1,l)\}}\cap T=\varnothing,\qquad
 Q(\{q\})\cap Q(T)=\varnothing .
\]
This is possible since \(Q(\{q\})=Q(\{(1,l)\})b^{-1}\) and each condition excludes only finitely many \(b\) over all \(l\). Write \(z\) for the resulting state. The terms over \(Q(T)\) now sum to zero by (17). Those over \(Q(\{q\})\) sum to zero by the singleton test on \(b^{-1}z\). There are no other nonzero terms. Sliding back proves the claim.

## 7. Removing the stops

### 7.1. What a finite set of observations can see

It remains to show that \(G\) is a sum of differences, and then to return to \(S\). We prove the first assertion for any continuous integer function \(h\) on \(\bar\Omega\) which vanishes on \(\Omega\) and has total zero on every state with finitely many stops. For a finite \(U\subseteq V\), call a tree **visible** if it meets \(U\), and a stop visible if it lies in such a tree. Say that \(h\) reads only the visible trees if its value is determined by \(x\) and the choices on those trees. Choose \(U\) to include the finitely many vertices inspected by \(h\) and a finite set in which \(h\ne0\) requires a stop, as in §6.1. For \(G\) we may use \(D\) for the latter set.

(18) *If \(h\) reads only the visible trees and \(h\ne0\) requires at least \(r\ge1\) visible stops, we can subtract a sum of differences so that \(r+1\) visible stops are required. The resulting function still reads only these trees and has total zero on states with finitely many stops.*

Since there are at most \(|U|\) visible trees and each contains at most one stop, (18) finishes the first assertion after at most \(|U|\) steps. We keep \(U\) fixed even though the successive formulas may involve more and more vertices. The condition that a vertex belongs to a visible tree is open in \(x\), since a finite path to \(U\) witnesses it. We cannot assume it is closed.

### 7.2. Moving unwanted stops out of a finite set

**Proof of (18).** The condition that a given set of \(r\) vertices all carry visible stops is open. Compactness of the set where \(h\ne0\) gives a finite \(D'\subseteq V\) such that \(h\ne0\) requires \(r\) visible stops in \(D'\). Write \(P(A)\) for the set of first coordinates of the vertices in \(A\) and put \(P=P(D')\).

Call a set \(T\) normalized if it has \(r\) elements, lies in \(\bigcup_{p\in P}p^{-1}D'\) and has a vertex over \(1\). These sets form a finite collection. In particular \(p^{-1}A\) is normalized whenever \(A\subseteq D'\), \(|A|=r\) and \(p\in P(A)\). For a state with exactly the stops \(T\), \(h(gz)\ne0\) requires \(gT\subseteq D'\) and all those stops visible in \(gz\). Since \(T\) has a vertex over \(1\), this implies \(g\in P\). Thus the zero total and the visibility requirement give
\[
\begin{aligned}
 &\sum_{g\in P}h(gz)=0,\\
 &h(gz)\ne0\ \Longrightarrow\ gT\subseteq D'
 \text{ and }gT\text{ consists of visible stops in }gz\quad(g\in P).
\end{aligned}
\tag{19}
\]
These finitely many conditions are open. Among states with stops at every vertex in \(T\), those where (19) fails form a compact set. Each has a stop outside \(T\). A finite subcover by such stop conditions gives a finite \(E\supseteq T\) such that (19) holds whenever the stops in \(E\) are precisely \(T\), regardless of other stops.

For each normalized \(T\) we construct a continuous map \(R_T\) keeping \(x\) and the stops in \(T\), and clearing all other stops from \(E\). We do this for every region \(E'\subseteq E\) by induction on its size, protecting all stops in \(T\) even outside \(E'\). The effect on each tree must depend only on \(x\) and the choices in that tree. A tree with no stop in \(E'\setminus T\) must stay fixed.

For the empty region do nothing. Otherwise, for each \(v\in E'\) in a fixed order, make the following pass. Recursively clear \(E'\setminus\{v\}\). If \(v\) then has a stop outside \(T\) and a neighbor outside \(E'\), slide that stop to the first such neighbor in a fixed list. The tests are clopen and each pass consults only \(x\) and the tree being changed. By induction each pass fixes a tree with no stop in \(E'\setminus T\). Some \(v\) has at most one neighbor in \(E'\), since the induced graph is a finite forest. At its pass any unwanted stop there can be moved out, since an active vertex has degree at least two. Then \(E'\) is clear of unwanted stops and later passes do nothing. Taking \(E'=E\) gives \(R_T\).

### 7.3. Counting each set of stops once

For \(A\subseteq D'\) of size \(r\) we want to distinguish one of its first coordinates \(p\) in a way that can be recognized after translation. Order the pairs below using a fixed ordering of finite vertex sets and a finite clopen coloring of \(S\) with ordered colors. The coloring can be chosen so that the pairs
\[
 \bigl(p^{-1}A,\ \text{color of }p^{-1}x\bigr),\qquad p\in P(A),
\]
are distinct. Indeed a tie in the first entry for \(p\ne q\) means that \(qp^{-1}\) preserves the nonempty finite set \(A\). It has finite order since the action on vertices is free. It fixes no point of \(S\) by hypothesis. Thus \(p^{-1}x\ne q^{-1}x\). Choose a clopen set containing the first point and missing the second. It still separates the two images for all points near \(x\), so compactness gives finitely many such sets for each of the finitely many ties. Color by membership in all these sets. This is the only use of the condition on elements of finite order.

For each normalized \(T\) let \(I_T(z)=1\) if every vertex of \(T\) carries a stop and the pair for \(1\) is least among the pairs for \(t\in P(T)\), formed with \(T,x\) in place of \(A,x\). Otherwise put \(I_T(z)=0\). This is a clopen test. Set
\[
 c_{T,p}(z)=I_T(z)h(pR_Tz),\qquad
 H(z)=\sum_T\sum_{p\in P}c_{T,p}(p^{-1}z).
\]
For each \(T\) the unshifted sum \(\sum_{p\in P}c_{T,p}(z)\) vanishes. Indeed when \(I_T(z)=1\), the state \(R_Tz\) satisfies (19). Hence \(H\) is a sum of differences. Each \(c_{T,p}\) requires stops at \(T\ne\varnothing\), so on states with finitely many stops only finitely many translates contribute. By reindexing, the total for \(H\) is zero.

A nonzero term of \(H\) requires that \(pT\subseteq D'\) consist of visible stops of \(z\). Indeed apply (19) to \(R_T(p^{-1}z)\) with \(g=p\). The test \(I_T(p^{-1}z)=1\) already required these stops before clearing, and visibility depends only on the forest. Change the invisible trees over the same \(x\). The test still passes. The choices on the visible trees agree after applying \(pR_Tp^{-1}\) to both states, since clearing acts separately on each tree. Thus the term keeps its value. Interchanging the two states covers a term initially zero. So \(H\) reads only the visible trees.

With fewer than \(r\) visible stops both \(H\) and \(h\) vanish. With exactly \(r\), let their set be \(A\). If \(A\) is not contained in \(D'\), both vanish again. Otherwise a nonzero term requires \(pT=A\), so \(p\in P(A)\). Exactly one such pair \(T,p\) passes the test. Indeed for \(T=p^{-1}A\) and \(t=p^{-1}q\) we have \(t^{-1}T=q^{-1}A\) and \(t^{-1}p^{-1}x=q^{-1}x\). Thus the test picks the unique least pair for \(A,x\). For this term the clearing leaves every translated visible tree unchanged, since every stop on those trees is protected. Its value is \(h(z)\). Hence \(h-H\) has the required properties, proving (18).

### 7.4. Returning to the base

We have proved that \(G\) is a sum of differences. Multiply (11) at \((1,l)\) by \(a(x,(1,l))\) and sum over \(l\). The left side is a sum of differences. Indeed (15) makes the weights agree in each pairing of (9). Thus the weighted sum of the stops has the same class as the negative weighted sum of the \(r_v\). By (12) and (16),
\[
 \Bigl[f+\sum_l a(x,(1,l))r_{(1,l)}(x)\Bigr]=0
 \quad\text{on }\bar\Omega .
\]

We show that a base function \(b\) which is a sum of differences on \(\bar\Omega\) is already one on \(S\). Write \(b=\sum_i(u_i-u_i\circ g_i)\). Each \(u_i\) is a sum of terms \(c(x)p_T\), where \(c\in C(S,\mathbb Z)\) and \(p_T=\prod_{e\in T}p_e\) for a finite set of edges. Indeed the bits and the base determine the state, so together they embed the compact space of states into a Hausdorff product. A finite cover by basic clopen sets of constancy gives a finite clopen partition of the base and finitely many bit tests which together determine \(u_i\). Expand the products of bits and their complements on each part. We can set the coefficient of \(p_T\) to zero wherever any edge in \(T\) is absent.

Suppose the largest degree used is \(n>0\). After translating, collect the coefficients \(c_T\) of the degree \(n\) terms on the right, taking missing coefficients to be zero. If the \(n\) edges in \(T\) are present in different trees, \(c_T(x)=0\). Indeed place a stop at one endpoint of each edge and independently slide it across that edge or leave it in place. Each slide changes just one bit. In the alternating sum over these \(2^n\) states every product missing a tested edge cancels. Only the coefficient of \(p_T\) remains, up to sign. The base function gives zero.

Let \(m_T(x)=1\) if \(c_{gT}(gx)=0\) for every \(g\), and \(m_T(x)=0\) otherwise. This test is clopen. Only finitely many \(c_A\) are nonzero. For each such \(A\), an element carrying \(T\) to \(A\) is determined by the image in \(A\) of a fixed edge of \(T\). In each \(u_i\) multiply the coefficient of \(p_T\) for \(|T|=n\) by \(1-m_T\). Since \(p_{gT}(gz)=p_T(z)\) and \(m_{gT}(gx)=m_T(x)\), the new coefficient on the right is \((1-m_T)c_T=c_T\). The equation is unchanged.

Where a degree \(n\) term remains, all its edges are present and two of them must lie in the same tree. Otherwise the preceding alternating sum would give \(c_{gT}(gx)=0\) for every \(g\). Deleting those two edges gives two outer regions and a middle region. A stop or end cannot lie in both outer regions, so one pair of bit values is impossible. It remains impossible on a neighborhood, since the compact set of states exhibiting that pair has closed image in \(S\). The product of the indicators of this pair is zero. On expanding it, the coefficient of the product of the two bits is \(1\) or \(-1\), so we can express that product as an integral linear combination of \(1\) and the two bits. A finite clopen partition of the support makes this reduction possible on each part.

This lowers the largest degree. At degree zero the equation holds on \(S\), since every \(x\) admits a state. Apply this to the displayed base function and replace \(a\) by \(-a\) to finish Lemma 7. \(\square\)

### 7.5. Why the full product matters

**Proof of Proposition 8.** The action on \(Y\) in (10) is mixing. This means that for nonempty open sets \(U,W\subseteq Y\) we have \(gU\cap W\ne\varnothing\) for all but finitely many \(g\). Indeed take nonempty cylinders in \(U,W\) on finite sets of indices \(J_1,J_2\). Since the stabilizers of indices are finite, \(gJ_1\) misses \(J_2\) for all but finitely many \(g\). We can then prescribe the two patterns independently. Also \(Y\) has infinite period by its rational charge. These two properties and the absence of fixed points for nonidentity elements of finite order are all we need from \(Y\).

Take \(S=X\times Y\), using at \((x,y)\) the forest at \(x\). Its space of choices of ends is \(\Omega\times Y\). If a constant \(m\) is a sum of differences there, Lemma 7 gives
\[
 [m]=\Bigl[k\sum_{l\in L} a_l\Bigr]\quad\text{on } S,\qquad
 a_l(x,y)=a((x,y),(1,l)).
\]
Fix \(x,l\). For every \((g,j)\) in the component of \((1,l)\) we have
\[
 a_l(x,y)=a_j(g^{-1}x,g^{-1}y)
\]
for all \(y\). The functions \(B=a_j(w,\cdot)\), as \(j,w\) vary, form a finite list by compactness, as in the proof of (7).

Let \(U,W\) be any two nonempty level sets of \(a_l(x,\cdot)\). For each \(B\) choose a nonempty level set \(D_B\). By mixing, for all but finitely many \(g\) every \(gD_B\) meets both \(U\) and \(W\). Since the component is infinite and \(L\) is finite, choose \((g,j)\) in the component with such a \(g\). For \(B=a_j(g^{-1}x,\cdot)\) the displayed equality makes \(a_l(x,\cdot)\) constant on \(gD_B\). Thus the values on \(U,W\) agree. Write \(b_l(x)\) for this common value. Apply the \(\mathbb Z\)-charge \(\nu\) on \(X\) in the first variable, as in (7). The constant
\[
 m-k\sum_l\nu(b_l)
\]
is a sum of differences on \(Y\), hence zero. This proves \(k\mid m\). \(\square\)

Replacing \(Y\) by a nonempty closed invariant subset can lower the period of \(\Omega\times Y\). Take \(\Gamma=F_3\times\mathbb Z/2\mathbb Z\) and \(X\) a point. Use one layer and put an edge from \(\gamma\) to \(\gamma d\) for each member \(d\) of a basis of \(F_3\). The forest consists of two Cayley trees and has type \(2\). The involution \(\tau=(1,1)\) exchanges the trees. It is the only nonidentity element of finite order, since \(F_3\) is torsion-free.

Here (10) is the full shift \(\{0,1\}^{F_3}\) with \(\tau\) interchanging the digits. Indeed a coinduced function is determined by its values \(y(u)\) at \((u,0)\), with value \(y(u)+i\) modulo two at \((u,i)\). Hence
\[
 ((g,i)y)(u)=y(g^{-1}u)+i\pmod 2 .
\]
Evaluation at the point of \(X\) is a \(\mathbb Z\)-charge. Thus the period on \(\Omega\times Y\) is \(2\) by (9) and Proposition 8.

Now restrict \(Y\) to the two constant strings. They form a closed invariant set on which \(F_3\) acts trivially and \(\tau\) interchanges the points. On this smaller product let \(\chi\) indicate the zero string. To see (9) explicitly, let \(b_d\) indicate that the ray from \(1\) starts with \(d\). The bit of the edge from \(1\) to \(d\) is \(1-b_d\). By cancellation \(b_d\circ d-b_d\) is one unless the first letter is \(d\) or \(d^{-1}\), when it is zero. Summing over the three generators gives \(2\). Since each generator fixes \(\chi\), multiplying by \(\chi\) writes \(2\chi\) as a sum of differences. Now \(\chi\circ\tau=1-\chi\), so
\[
 1=2\chi-(\chi-\chi\circ\tau).
\]
So the restricted action has period \(1\).

## 8. All periods on one free Borel action

### 8.1. Building two forests from a compression

A free subgroup \(K\) of rank \(k+1\geq2\) gives a family of forests of type \(k\). Join every \(\gamma\) to the elements \(\gamma d\), where \(d\) runs through a basis of \(K\). In general we get forests from the first step in the proof of Theorem A(d).

**Proposition 9 (two forests).** Let \(\Gamma\) be a countable nonamenable group. Then there are a number \(n\geq1\) and a space \(X_0\) on which \(\Gamma\) acts with a \(\mathbb Z\)-charge such that the elements of infinite order have no fixed points in \(X_0\), and such that the following holds with \(L_1=\{1,\ldots,n\}\), \(L_2=\{n+1,\ldots,2n+1\}\) and \(L=L_1\cup L_2\). For every \(k\geq1\) there are a space \(X_k\) on which \(\Gamma\) acts with a \(\mathbb Z\)-charge, a continuous equivariant map \(X_k\to X_0\), and a family of forests of type \(k\) over \(X_k\) with the vertex set \(\Gamma\times L\), in which at most one edge ends at every vertex and no edge joins \(\Gamma\times L_1\) to \(\Gamma\times L_2\). If \(\Gamma\) is exact, then the action on \(X_0\) can be chosen topologically amenable.

**Proof.** *The space \(X_0\).* Let \(X'\) be the space in Proposition 6, chosen topologically amenable for exact groups. It has a \(\mathbb Z\)-charge and no invariant Borel probability. For every element \(g\) of infinite order let \(V_g\) be the space with five points in the proof of Lemma 4, and let \(X_0\) be the product of \(X'\) and of all the spaces \(\mathrm{Co}_{\langle g\rangle}^\Gamma V_g\). If every element has finite order, the empty product of coinduced spaces is a point. Apply Lemma 3 to the coinduced factors and the slice formula after (7) to combine their charge with that on \(X'\). This gives a \(\mathbb Z\)-charge \(\nu_0\) on \(X_0\). The elements of infinite order have no fixed points in \(X_0\). No Borel probability on \(X_0\) is invariant, because its image in \(X'\) would be invariant. If the action on \(X'\) is topologically amenable, then so is the action on \(X_0\).

Let \(u=[X_0\times\{1\}]\) as in Section 2.1. The first step in the proof of Theorem A(d) gives an \(n\geq1\) with \((n+j)u\leq nu\) for all \(j\geq0\). Now let \(k\geq1\) and \(i\in\{1,2\}\). Since \(2(k+1)|L_i|u\leq nu\leq|L_i|u\), there is an injective map
\[
\Phi_i:X_0\times L_i\times\{0,1\}\times\{1,\ldots,k+1\}\longrightarrow X_0\times L_i
\]
that is given piecewise by elements of \(\Gamma\). That is, we can divide the space on the left into finitely many sets \(O\times\{(l,b,c)\}\) with clopen sets \(O\subseteq X_0\), and for each of them there are \(h\in\Gamma\) and \(l'\in L_i\) such that \(\Phi_i(x,l,b,c)=(hx,l')\) for all \(x\in O\).

*Graphs.* For \(x\in X_0\) let \(\mathcal G_x\) be the following directed graph with the vertex set \(V=\Gamma\times L\). It may have loops and several edges between two vertices. At every vertex \(v=(\gamma,l)\) with \(l\in L_i\) there begins one edge with the label \((b,c)\) for every \((b,c)\in\{0,1\}\times\{1,\ldots,k+1\}\). If \(h\) and \(l'\) belong to the set of our partition that contains \((\gamma^{-1}x,l,b,c)\), then this edge ends at \((\gamma h^{-1},l')\). So \(2(k+1)\) edges begin at every vertex, and \(\mathcal G_{gx}=g\mathcal G_x\) for \(g\in\Gamma\).

At most one edge ends at every vertex. For let the edges with the labels \((b,c)\) and \((b_1,c_1)\) that begin at \((\gamma,l)\) and \((\gamma_1,l_1)\) end at the same vertex \((\delta,l')\). Then \(\Phi_i\) has the same value \((\delta^{-1}x,l')\) at \((\gamma^{-1}x,l,b,c)\) and at \((\gamma_1^{-1}x,l_1,b_1,c_1)\). So these points are equal, and the same \(h\) belongs to them. Hence \(\gamma=\delta h=\gamma_1\), and the two edges are equal.

*Cycles.* We consider the cycles of \(\mathcal G_x\) without regard to the directions. A loop is a cycle with one vertex, and two edges between the same two vertices form a cycle with two vertices. A cycle has as many edges as vertices, and at most one of its edges ends at each vertex. So exactly one of them ends at each vertex, and the cycle is directed. More generally, suppose each vertex of a finite set \(H\) sends some edge into \(H\). Choose one such edge per vertex. Their heads are distinct, so they exhaust \(H\) and no further edge can end there. The chosen edges give a permutation of \(H\). Thus \(H\) is a union of disjoint cycles and the edge used at each vertex is forced. Applying this to the union of two cycles shows that they are disjoint or equal.

For \(\beta\in\{0,1\}^V\) let \(\mathcal F_{(x,\beta)}\) be the graph that consists of those edges of \(\mathcal G_x\) for which the first label \(b\) is \(\beta(v)\), where \(v\) is the beginning of the edge. So \(k+1\) edges begin and at most one edge ends at every vertex. Let \(X_k\) be the set of all \((x,\beta)\in X_0\times\{0,1\}^V\) for which \(\mathcal F_{(x,\beta)}\) contains no cycle, and let \(g(x,\beta)=(gx,g\beta)\) with \((g\beta)(v)=\beta(g^{-1}v)\). Then \(\mathcal F_{g(x,\beta)}=g\mathcal F_{(x,\beta)}\). The set \(X_k\) is invariant, and it is closed, because it is a clopen condition that a given cycle occurs. In each nonempty finite set of vertices some vertex sends no retained edge into the set, since otherwise following such edges would give a cycle. It has at most one neighbor in the set. The possible edges lie in finitely many orbits, since only finitely many motions and layers occur in the partitions for the two maps \(\Phi_i\). Each edge test is clopen. Thus the graphs over \(X_k\) are forests of type \(k\), and projection to \(X_0\) is continuous and equivariant. We still have to prove nonemptiness and construct the charge.

### 8.2. Breaking cycles without losing the charge

*The charge.* Fix \(x\in X_0\). A cycle \(C\) of \(\mathcal G_x\) survives precisely when \(\beta\) agrees at each \(v\in C\) with the first label of the cycle edge leaving \(v\). Call \(C\) *critical* if all these labels are zero. For a finite set \(N\subseteq V\) write \(Z_N\) for the condition that \(\beta\) vanishes on \(N\). Assign it the value
\[
w_x(N)=[N\text{ contains no critical cycle}],
\]
where brackets denote the indicator of a condition. In particular \(w_x(\varnothing)=1\).

We split a function \(w\) of finite sets at a vertex \(v\) into its two parts
\[
 w_0(N)=w(N\cup\{v\}),\qquad w_1(N)=w(N)-w_0(N).
\]
For indicators \([Z_N]\) these are the restrictions obtained by multiplying by \([\beta(v)=0]\) and \([\beta(v)=1]\), respectively. Thus to assign a value to a pattern \(q\), start with \(w_x\), take the prescribed part at each vertex of the pattern and evaluate at \(\varnothing\). The splittings commute since insertions commute.

For example, on the subsets of a single critical cycle \(C\) we have \(w_x(N)=1-[C\subseteq N]\), since distinct cycles are disjoint. For a pattern on \(C\) the constant term contributes \([q=0]\). At each split of the second term, restricting \(N\) to the vertices still to be tested, the zero part drops the tested vertex from the required set and the one part does the same with a change of sign. Thus if \(B\) is the set of ones, the pattern has value
\[
\varrho_C(q)=[q=0]-(-1)^{|q|},\qquad |q|=|B|.
\tag{20}
\]

![Weights on a critical two-cycle. The four choices have weights zero, one, one and minus one.](figures/cycle.png)
*Figure 3. Keeping both zero labels would preserve the cycle. Its weight is zero. The negative entry makes the marginal at either single vertex agree with the rule before the whole cycle is visible.*

To check consistency, call a vertex critical if it belongs to a critical cycle. The function \(w_x\) vanishes on sets containing a critical cycle and is unchanged by inserting any noncritical vertex. Both properties pass to each part of every split.

Suppose \(\sum_j a_j[Z_{N_j}]\) vanishes on all permitted choices but \(\sum_j a_jw_x(N_j)\neq0\). Split successively at the vertices of \(\bigcup_jN_j\), each time keeping a part for which the sum is still nonzero. For the resulting function \(w\), inserting a tested vertex either leaves \(w\) fixed or gives the zero function. Indeed these alternatives hold immediately after its split by idempotence of insertion, and later splits preserve them.

Put \(\beta(v)=0\) wherever insertion leaves \(w\) fixed, and put \(\beta(v)=1\) elsewhere. This choice is permitted. Indeed, suppose each vertex of a nonempty finite set \(H\) sends a retained edge into \(H\). At a noncritical vertex the bit is zero. At a critical vertex adjoin its critical cycle to \(H\). By Section 8.1 the edge into the union is forced, so here too the first label is zero. Thus \(H\) contains a critical cycle. Inserting all of \(H\) leaves \(w\) fixed yet forces it to vanish, a contradiction. Now \(w(N_j)=w(\varnothing)[Z_{N_j}(\beta)]\) for every \(j\), contradicting the nonzero sum. Thus the assignments respect all linear relations. In particular each \(x\) has a permitted choice, since the constant one has value one.

Every \(f\in C(X_k,\mathbb Z)\) can be written as a finite sum
\[
f(x,\beta)=\sum_j a_j(x)[Z_{N_j}(\beta)],\qquad a_j\in C(X_0,\mathbb Z).
\]
Indeed, the fibers of \(f\) are compact and open, so finitely many clopen conditions on \(x\) and finitely many bits suffice. Refine into disjoint patterns and express each indicator by splitting one bit at a time as above. Thus \(h_f(x)=\sum_j a_j(x)w_x(N_j)\) is independent of the expression. It is continuous, since only edges beginning in \(N_j\) need be inspected for \(w_x(N_j)\). The identity \(w_{gx}(gN)=w_x(N)\) gives \(h_{f\circ g}=h_f\circ g\). Hence \(f\mapsto\nu_0(h_f)\) is invariant, additive and takes the value one on the constant one. This is the desired \(\mathbb Z\)-charge. \(\square\)

### 8.3. A Borel way to absorb a factor

**Lemma 10 (absorbing a factor).** Let a countable group \(\Gamma\) act by homeomorphisms on nonempty compact metrizable spaces \(X\) and \(W\), with \(W\) zero-dimensional, let \(C\) be a Cantor space, and let \(\Gamma\) act on \(C^\Gamma\) by \((hb)(g)=b(h^{-1}g)\). If there is a Borel map \(X\to W\) that commutes with the actions of \(\Gamma\), then there is a Borel isomorphism from \(X\times C^\Gamma\) to \(X\times C^\Gamma\times W\) that commutes with them.

**Proof.** Let \(\varphi:X\to W\) be the given map. Then \(\Phi(x,b)=(x,b,\varphi(x))\) defines an injective Borel map from \(X\times C^\Gamma\) to \(X\times C^\Gamma\times W\) that commutes with \(\Gamma\). The product \(C\times W\) is compact, metrizable and zero-dimensional, and it has no isolated points because \(C\) has none. Thus there is a homeomorphism \(\theta:C\times W\to C\). In the other direction put
\[
\Psi(x,b,w)=(x,b^\ast),\qquad b^\ast(g)=\theta\bigl(b(g),g^{-1}w\bigr).
\]
This is continuous and equivariant, since the new value at \(g\) for \((hx,hb,hw)\) is \(\theta(b(h^{-1}g),g^{-1}hw)=b^\ast(h^{-1}g)\). Applying \(\theta^{-1}\) at each coordinate recovers \(b\), and at \(1\) it also recovers \(w\). We apply the Schröder–Bernstein construction. Here \(\Phi\) carries Borel sets to Borel sets since its image is a Borel graph and the inverse there is a projection. The graph is Borel because membership means agreement on a countable clopen base. The continuous injection \(\Psi\) is a homeomorphism onto a compact set. So the set
\[
E=\bigcup_{n\geq0}(\Psi\Phi)^n\bigl((X\times C^\Gamma)\setminus\Psi(X\times C^\Gamma\times W)\bigr)
\]
is a Borel set, and it is invariant under \(\Gamma\). The map that agrees with \(\Phi\) on \(E\) and with \(\Psi^{-1}\) outside of \(E\) is the desired isomorphism. Indeed \(E\) contains the complement of the range of \(\Psi\) and its intersection with that range is exactly \(\Psi\Phi(E)\). Thus the second branch maps the complement of \(E\) bijectively onto the complement of \(\Phi(E)\). Both branches have Borel inverses. \(\square\)

### 8.4. Finishing the construction

**Proof of Theorem B.** Use the spaces and forests constructed in the proof of Proposition 9. In particular \(X_k\) consists of pairs \((x,\beta)\), and at each vertex the retained edges are numbered \(1,\ldots,k+1\) by their second labels. The numbering is equivariant. The clopen partitions defining the maps \(\Phi_i\) make the head of each numbered edge a locally constant function of \((x,\beta)\).

For finite \(k\geq1\) let \(H_k\) consist of \(((x,\beta),p)\in X_k\times\{0,1\}^V\) with one bit \(p(v)\) per vertex. Require \(p(v)=0\) if no edge ends at \(v\), and at every vertex require
\[
 \sum_{v\to w}p(w)-p(v)=k.
\]
Thus the bit of each edge is stored at its head. The conditions are closed and equivariant since only finitely many edges can meet any given vertex. Let \(\Omega_k\) be the space of choices of ends over \(X_k\) from Section 5. There is a continuous equivariant map \(\Omega_k\to H_k\). At \(v\) store the bit of the unique incoming edge if present and zero otherwise. Equation (8) gives the required equality, and the edge tests are clopen. In particular \(H_k\) is nonempty.

Let \(Y\) be the space (10) and \(C\) a Cantor space, with the shift on \(C^\Gamma\) as in Lemma 10. Put
\[
 Z_\infty=X_0\times Y\times C^\Gamma,\qquad Z_k=H_k\times Y\times C^\Gamma\quad(1\leq k<\infty).
\]
There are continuous equivariant projections \(H_k\to X_k\to X_0\). Hence elements of infinite order have no fixed points in any \(Z_k\), and nonidentity elements of finite order have none in \(Y\). These actions are free and their spaces are Cantor spaces, since the shift factor rules out isolated points. If \(\Gamma\) is exact, the projections to \(X_0\) give topological amenability by pulling back the witnesses along them.

*The periods.* The shift has a fixed point and hence a \(\mathbb Z\)-charge. By (7) we can drop this factor when computing periods. The integer charge on \(X_0\), viewed in \(\mathbb Q\), and the rational charge on \(Y\) give a \(\mathbb Q\)-charge on \(X_0\times Y\) by the slice formula after (7). Thus \(Z_\infty\) has infinite period by Theorem A(a).

For finite \(k\) sum the vertex equations at \((1,l)\) with sign \(\epsilon_l=-1\) on \(L_1\) and \(+1\) on \(L_2\). For each possible edge \(e=((1,i),(s,j))\) write \(p_e\) for its stored bit when present and zero otherwise. The incoming term at \((1,j)\) for the translated edge \(s^{-1}e\) is \(p_e\circ s\), as in (9). Since the two layers have the same sign whenever the edge is present and \(\sum_l\epsilon_l=1\), we get
\[
 k=\sum_e\epsilon_i(p_e-p_e\circ s).
\]
Thus the period of \(H_k\times Y\) divides \(k\). Conversely, pull any constant sum of differences on \(H_k\times Y\) back to \(\Omega_k\times Y\) by the map above and the identity on \(Y\). Proposition 8 applied to \(X_k\) shows that \(k\) divides this constant. Hence \(Z_k\) has period \(k\).

*Borel maps.* First give the projection \(X_k\to X_0\) a Borel equivariant section. For \(x\in X_0\) put \(\beta(v)=1\) precisely at the vertices of critical cycles of \(\mathcal G_x\). This is equivariant and Borel since there are countably many candidate finite cycles. Each critical cycle is broken at every vertex. The other cycles are disjoint from them and require a nonzero label somewhere, so none survives. Thus \((x,\beta)\in X_k\).

Next give \(H_k\to X_k\) such a section. Call a vertex a *source* if no edge ends there. From every source follow the outgoing edge of second label \(1\) at each step. Put \(p=0\) on these rays, including their sources, and \(p=1\) elsewhere. By uniqueness of the incoming edge, the head of an edge lies on a ray precisely when its tail does and its second label is \(1\). On a ray the sum of the outgoing bits is \(k\) and the stored bit is zero. Elsewhere these values are \(k+1\) and one. The rule is equivariant. Membership in the rays is Borel since it asks for one of countably many finite paths of this kind from a source.

The composite gives a Borel equivariant map \(X_0\times Y\to H_k\) by ignoring \(Y\). In the other direction use the projection \(H_k\times Y\to X_0\). Applying Lemma 10 to these two maps gives equivariant Borel isomorphisms from \(Z_\infty\) to \(Z_\infty\times H_k\) and from \(Z_k\) to \(Z_k\times X_0\). The two products differ only in the order of their factors. Thus all the actions are Borel isomorphic. \(\square\)

## 9. Two pieces per target with a free subgroup

We now make the underlying action particularly concrete. Finite words supply a charge of total one even before we pass to the boundary. The ability to distinguish the empty word will account for the difference between open and clopen pieces.

### 9.1. One tree viewed at two scales

**Lemma 11 (a subgroup with the same boundary).** Let \(\Lambda\) be free on \(a\) and \(b\), let \(k\geq1\), and let \(K\) be the kernel of the homomorphism \(\Lambda\to\mathbb Z/k\mathbb Z\) that sends \(a\) to \(1\) and \(b\) to \(0\). Then the \(k+1\) elements \(a^k\) and \(a^iba^{-i}\), \(0\leq i\leq k-1\), freely generate \(K\), and there is a \(K\)-equivariant homeomorphism \(q_\partial:\partial\Lambda\to\partial K\).

**Proof.** In the right-generator Cayley tree of \(\Lambda\) the lines
\[
L_h=\{h,ha,\ldots,ha^{k-1}\}\qquad(h\in K)
\]
partition the vertices. Indeed the exponent sum of \(a\) modulo \(k\) gives the position \(i\) of a vertex \(ha^i\) on its line. Think of shrinking each line to one vertex. The exits at the two ends lead to \(L_{ha^{\pm k}}\), and the two \(b\)-edges at position \(i\) lead to \(L_{ha^ib^{\pm1}a^{-i}}\), since \(ha^ib^{\pm1}=(ha^ib^{\pm1}a^{-i})a^i\). We shall record the position on the line to prove freeness, and then read the exits to get the map of boundaries.

*The generators.* Let \(D\) be free on \(d,c_0,\ldots,c_{k-1}\), and let \(\pi:D\to\Lambda\) send \(d\) to \(a^k\) and \(c_i\) to \(a^iba^{-i}\). For any set \(Y\) on which \(D\) acts, let \(\Lambda\) act on \(\{0,\ldots,k-1\}\times Y\) by the permutations
\[
a(i,y)=
\begin{cases}
(i-1,y)&i>0,\\
(k-1,dy)&i=0,
\end{cases}
\qquad b(i,y)=(i,c_i y).
\]
Then \(\pi(u)(0,y)=(0,uy)\) for every \(u\in D\). Indeed \(a^k\) passes through position zero once, and \(a^iba^{-i}\) moves from zero to \(i\), applies \(c_i\) and returns to zero. This proves the formula for the generators and hence for their inverses and products.

Take \(Y=D\) with left multiplication. The formula at \((0,1)\) proves injectivity of \(\pi\). The map \((i,u)\mapsto a^{-i}\pi(u)\) commutes with \(a\) and \(b\) by the two formulas for the permutations. Its image contains \(1\), so it is onto \(\Lambda\). Only points with \(i=0\) map into \(K\), and all such points do. Thus \(\pi(D)=K\).

*Reading a word.* Suppose a free group acts by homeomorphisms on a space and we give each point \(z\) a first letter \(\ell(z)\), with clopen sets for the different letters. Suppose for every positive generator \(s\) that
\[
\ell(sz)=s\quad\Longleftrightarrow\quad\ell(z)\ne s^{-1}.
\]
Replacing \(z\) by \(s^{-1}z\) gives the rule for the inverse. Read the letters at \(z,Tz,T^2z,\ldots\), where \(Tz=\ell(z)^{-1}z\). The rule excludes consecutive inverse letters. If \(\ell(z)\ne s^{-1}\), the word at \(sz\) starts with \(s\) and continues with the word at \(z\), since \(T(sz)=z\). Otherwise \(sz=Tz\) and the first letter is cancelled. This gives an equivariant map to the boundary. It is continuous since \(T\) is continuous and every prefix tests finitely many letters.

On \(\partial\Lambda\) write \([s]\) for the cylinder of words starting with \(s\), and put \(U=[a^{-1}]\). Since \(aU=U\sqcup[b]\sqcup[b^{-1}]\), the following sets partition \(\partial\Lambda\). Label them by the exits from the line of the identity.
\[
\ell(z)=
\begin{cases}
d^{-1}&z\in U,\\
d&z\notin a^kU,\\
c_i^{\pm1}&z\in a^i[b^{\pm1}],\quad 0\leq i<k.
\end{cases}
\]
For each positive generator \(s\), its image \(\pi(s)\) takes the set labelled \(s^{-1}\) onto the complement of the set labelled \(s\). For \(d\) this is the definition, and for \(c_i\) it follows by translating \(b[b^{-1}]=\partial\Lambda\setminus[b]\) by \(a^i\). So reading the exits gives a continuous \(D\)-equivariant map \(q:\partial\Lambda\to\partial D\), with \(D\) acting through \(\pi\) on the left.

For the other direction take \(Y=\partial D\) in the permutations above. At \((i,y)\) a first letter \(d^{\pm1}\) of \(y\) gives the letter \(a^{\pm1}\). For a first letter \(c_j^{\pm1}\) move towards the exit at \(j\). Use \(a\) if \(i<j\), \(a^{-1}\) if \(i>j\), and \(b^{\pm1}\) if \(i=j\). The rule for \(b\) is cancellation for \(c_i\). For \(a\) at \(i>0\), the exit is ahead at \(i-1\) exactly when it was not behind at \(i\). At \(i=0\) the new letter is \(a\) exactly when \(dy\) begins with \(d\), that is, when \(y\) does not begin with \(d^{-1}\). Thus we get a continuous \(\Lambda\)-equivariant map to \(\partial\Lambda\). Its restriction to position zero gives a \(D\)-equivariant map \(r:\partial D\to\partial\Lambda\).

Every continuous equivariant self-map of \(\partial D\) is the identity. Indeed take \(d d\cdots\) and its image. Since the rank is at least two we can choose a positive generator \(t\) whose inverse starts neither word. Multiplying both words by \(t^m\) and letting \(m\) tend to infinity shows that \(t t\cdots\) is fixed. Its orbit is dense, since after any prescribed reduced prefix we can insert a letter that cancels neither the last letter of the prefix nor the following \(t\). Thus \(qr\) is the identity.

The compact image of \(r\) is \(K\)-invariant. It contains a word that does not start with \(a^{-1}\), since we can multiply a word starting with \(a^{-1}\) by \(b\). Applying powers of \(a^k\) shows that the image contains \(a a\cdots\). The \(K\)-orbit of this word is its whole \(\Lambda\)-orbit, by the expressions \(ha^i\), and is dense by the same prefix argument. Thus \(r\) is onto, and \(q\) and \(r\) are inverse homeomorphisms. Identifying \(D\) with \(K\) gives \(q_\partial\). \(\square\)

### 9.2. The common factors

**Proof of Theorem C.** Let \(a,b\in\Gamma\) freely generate a free subgroup \(\Lambda\). For a finite \(k\geq1\) let \(K_k\leq\Lambda\) be the subgroup of index \(k\) in Lemma 11. It is free with a basis \(d_1,\ldots,d_{k+1}\). Let
\[
W_\infty=\mathrm{Co}_\Lambda^\Gamma\overline\Lambda,\qquad W_k=\mathrm{Co}_{K_k}^\Gamma\partial K_k\quad(1\leq k<\infty).
\]
By Lemma 3(b) and Lemma 1 the action on \(W_\infty\) has a \(\mathbb Z\)-charge. Write \(Y_{\rm tor}\) for (10), and let \(Y_1\) be the product of the factors for elements of infinite order in Lemma 4, each repeated countably often. Since \(a\) has infinite order, its nontrivial factor occurs infinitely often, so \(Y_1\) has no isolated points and is a Cantor space. By Lemma 3, \(Y_1\) has a \(\mathbb Z\)-charge. Viewing it in \(\mathbb Q\) and using the slice formula after (7) with the charge on \(Y_{\rm tor}\) gives a \(\mathbb Q\)-charge on \(Y=Y_1\times Y_{\rm tor}\). This is a free Cantor action since the two factors together exclude fixed points for all nonidentity elements. Let \(C\) be the underlying Cantor space of \(Y\) and let \(\Gamma\) act on \(C^\Gamma\) as in Lemma 10. The constant functions are fixed points, so this action has a \(\mathbb Z\)-charge. Put
\[
 Z_\infty=W_\infty\times Y\times C^\Gamma,\qquad Z_k=Z_\infty\times W_k\quad(1\leq k<\infty).
\]
These spaces are nonempty, compact, metrizable and zero-dimensional, and they have no isolated points. So they are Cantor spaces. The actions are free because the action on \(Y\) is free.

(a) Viewing the integer charges in \(\mathbb Q\) and applying the slice formula after (7), we see that the action on \(Z_\infty\) has a \(\mathbb Q\)-charge. So its period is \(\infty\). Let \(k\) be finite. The projection to \(W_k\), followed by \(f\mapsto f(1)\), is a continuous map \(Z_k\to\partial K_k\) that commutes with \(K_k\). By (6) the \(2(k+1)\) clopen sets \(C_{K_k}(d_j^{\pm1})\) give a decomposition of \(\partial K_k\) into \(k+1\) copies. Their preimages do the same for \(Z_k\), since preimages preserve partitions and commute with the motions. So \(Z_k\approx(k+1)Z_k\), and by Theorem A(b) the period of \(Z_k\) divides \(k\). It remains to show the reverse divisibility, even when \(k\) has a common factor with the order of a torsion element of \(\Gamma\).

Let \(\Gamma\) act on the set \(V=\Gamma\) by multiplication from the left, and join every \(\gamma\in\Gamma\) to the elements \(\gamma d_1,\ldots,\gamma d_{k+1}\), where \(d_1,\ldots,d_{k+1}\) is the basis of the free group \(K=K_k\) from Lemma 11. The components of this graph \(\mathcal F\) are the cosets \(\gamma K\). Each is a tree, since from \(\gamma\) the paths without immediate reversals correspond to reduced words and distinct reduced words give distinct endpoints. In any nonempty finite part of a coset, take a vertex with a longest reduced word relative to the chosen coset representative. Only cancellation of the last letter can lead to another vertex of that part. Every vertex has degree \(2(k+1)\). So \(\mathcal F\) is a family of forests of type \(k\) with one layer, over every space on which \(\Gamma\) acts, if we let \(\mathcal F_x=\mathcal F\) for all \(x\).

Let \(X=W_\infty\times Y_1\times C^\Gamma\). By Lemma 3 this space has a \(\mathbb Z\)-charge. For the constant forest over \(X\), let \(\omega\) choose an end in each coset tree. Starting at \(\gamma\), read the labels \(d_j^{\pm1}\) on the ray towards \(\omega(\gamma K)\). This gives
\[
f(\gamma)=\gamma^{-1}\omega(\gamma K)\in\partial K,\qquad
f(\gamma\delta)=\delta^{-1}f(\gamma)\quad(\delta\in K).
\]
Indeed moving the starting vertex one edge changes the word by prefixing or cancelling a letter. So \(f\in W_k\). Conversely, from \(f\in W_k\) draw at each vertex \(\gamma\) an arrow along the first letter of \(f(\gamma)\). The displayed identity makes each edge carry exactly one arrow, by cancellation, and following arrows from \(\gamma\) reads precisely \(f(\gamma)\). By Section 5.2 these arrows give a choice of ends. The maps are continuous since each prefix reads only finitely many arrows and conversely each arrow reads one letter. They commute with left translation. Thus \(\Omega\) over \(X\) is equivariantly homeomorphic to \(X\times W_k\).

Reordering factors gives an equivariant homeomorphism \(\Omega\times Y_{\rm tor}\to Z_k\). Pulling a constant sum of differences back along it and applying Proposition 8 gives the required divisibility by \(k\).

For every \(k\) the projection to \(W_\infty\) followed by \(f\mapsto f(1)\) is a continuous map \(Z_k\to\overline\Lambda\) that commutes with \(\Lambda\). Here and in Section 9.3, \([t]\) again denotes the cylinder in \(\overline\Lambda\), including finite words. For either positive generator \(t\), the sets \([t]\) and \(t[t^{-1}]\) partition \(\overline\Lambda\), since cancellation leaves exactly the words without prefix \(t\), including the empty word. Thus the disjoint clopen sets \([a]\sqcup[a^{-1}]\) and \([b]\sqcup[b^{-1}]\) are both equidecomposable with \(\overline\Lambda\) with clopen pieces. So their preimages are disjoint clopen sets that are both equidecomposable with \(Z_k\) with clopen pieces. By Theorem A(c) we have \(iZ_k\approx jZ_k\) whenever \(k\) divides \(j-i\).

### 9.3. Rearranging the exceptional words

(b) Continuous preimages preserve open and closed pieces too. So we can use the map \(Z_k\to\overline\Lambda\) again, and it is enough to cut \(\overline\Lambda\) into \(2m\) sets, each of them open or closed, from which \(\Lambda\) makes \(m\) copies. Let \(L\) be the closed set that consists of the words \(1,b^{-1},b^{-2},\ldots\) and of the infinite word \(b^{-1}b^{-1}\cdots\). Multiplication by \(b\) maps \(L\setminus\{1\}\) onto \(L\). It follows that
\[
\overline\Lambda=[a]\sqcup a[a^{-1}]=B_1\sqcup bB_2,\qquad B_1=[b]\sqcup L,\quad B_2=[b^{-1}]\setminus L,
\]
and that the four sets \([a]\), \([a^{-1}]\), \(B_1\) and \(B_2\) partition \(\overline\Lambda\). Let \(B=B_1\sqcup B_2\). By cancellation, \(a[a^{-1}]=[a^{-1}]\sqcup B\), and with \(n=m-1\)
\[
a^n[a^{-1}]=[a^{-1}]\sqcup B\sqcup aB\sqcup\cdots\sqcup a^{n-1}B.
\]
So \(\overline\Lambda\) is the disjoint union of the \(2m\) sets \(\overline\Lambda\setminus a^n[a^{-1}]\), \([a^{-1}]\), \(a^iB_1\) and \(a^iB_2\), \(0\leq i<n\). The first two sets, with the motions \(1\) and \(a^n\), make one copy, and for each \(i\) the sets \(a^iB_1\) and \(a^iB_2\), with the motions \(1\) and \(a^iba^{-i}\), make another one, since \(a^i(B_1\sqcup bB_2)=\overline\Lambda\). The first two sets are clopen, the sets \(a^iB_1\) are closed, and the sets \(a^iB_2\) are open. After taking preimages in \(Z_k\) all pieces are nonempty. If one were empty, its partner alone would give a whole copy by a single motion and hence exhaust \(Z_k\), leaving nothing for the other copies.

(c) It is enough to find a Borel isomorphism from \(Z_\infty\) to \(Z_k\) for every finite \(k\), since we can compose one inverse with another such isomorphism. By Lemma 10 with \(X=W_\infty\times Y\) and \(W=W_k\) we only need a Borel map \(W_\infty\to W_k\) that commutes with \(\Gamma\). For \(w\in\overline\Lambda\) let \(e(w)\) be the reduced form of the word \(waaa\cdots\) if \(w\) is finite, and let \(e(w)=w\) if \(w\) is infinite. The map \(e:\overline\Lambda\to\partial\Lambda\) commutes with \(\Lambda\). It is a Borel map, because it is the identity on the closed set \(\partial\Lambda\) and \(\Lambda\) is a countable set of isolated points.

Let \(q_\partial:\partial\Lambda\to\partial K_k\) be the homeomorphism in Lemma 11, which commutes with \(K_k\). For \(f\in W_\infty\) let \(\varphi(f)\) be the function \(\gamma\mapsto q_\partial(e(f(\gamma)))\) on \(\Gamma\). For \(\delta\in K_k\) we have \(f(\gamma\delta)=\delta^{-1}f(\gamma)\), and so \(\varphi(f)(\gamma\delta)=\delta^{-1}\varphi(f)(\gamma)\). Hence \(\varphi(f)\) belongs to \(W_k\). The map \(\varphi:W_\infty\to W_k\) is a Borel map, and it commutes with \(\Gamma\), because \(\varphi(gf)(\gamma)=q_\partial(e(f(g^{-1}\gamma)))=\varphi(f)(g^{-1}\gamma)\).

Finally, if \(\Gamma\) is exact, let \(X_0\) be the topologically amenable space with a \(\mathbb Z\)-charge constructed in the proof of Proposition 6. Replace every \(Z_k\), including \(Z_\infty\), by \(Z_k\times X_0\). Projection to \(X_0\) gives topological amenability. Projection to \(Z_k\) preserves freeness and pulls back all the decompositions in (a) and (b), with nonempty pieces still nonempty. The products are again Cantor spaces, their periods are unchanged by (7), and the isomorphisms in (c) extend by the identity on \(X_0\). \(\square\)

## 10. Making an extension free and minimal

### 10.1. Where to insert patterns

Recall that an action is minimal if all of its orbits are dense. By compactness this means that for every nonempty open set finitely many of its translates cover the space. We shall make a free action minimal in such a way that no new equations for constants arise. We construct closed invariant sets \(Y_0\supseteq Y_1\supseteq\cdots\) in a fixed compact space. At step \(n\) we consider the \(n\)-th clopen set of this space. If it still meets \(Y_{n-1}\), we arrange that every orbit in \(Y_n\) visits it. The intersection will be minimal. At every stage there is a continuous equivariant map into \(Y_n\) from one fixed space of known period. We begin with the choice of places at which patterns can be inserted.

**Lemma 12 (colorings and separated sets).** Let \(\Gamma\) be a countable infinite group, and let \(S\subseteq\Gamma\setminus\{1\}\) be finite with \(S=S^{-1}\). Let \(P_S\) be the space of all maps \(c:\Gamma\to\{0,1,\ldots,|S|\}\) with \(c(\gamma s)\neq c(\gamma)\) for all \(\gamma\in\Gamma\) and \(s\in S\), on which \(\Gamma\) acts by \((gc)(\gamma)=c(g^{-1}\gamma)\).

(a) If \(\Gamma\) acts freely on a space \(Z\), then there is a continuous equivariant map \(Z\to P_S\).

(b) To every \(c\in P_S\) belongs a set \(N(c)\subseteq\Gamma\) with the following properties. If \(\gamma\) and \(\gamma'\) are elements of \(N(c)\), then \(\gamma^{-1}\gamma'\notin S\). For every \(\gamma\in\Gamma\) there is an \(s\in S\cup\{1\}\) with \(\gamma s\in N(c)\). Moreover \(N(gc)=gN(c)\) for \(g\in\Gamma\), and whether \(\gamma\) belongs to \(N(c)\) depends only on the values of \(c\) at the points \(\gamma t\), where \(t\) runs through a finite set that depends only on \(S\).

**Proof.** (a) By freeness and compactness, \(Z\) has a finite clopen cover \(U_1,\ldots,U_r\) with \(sU_j\cap U_j=\varnothing\) for all \(s\in S\) and all \(j\). Start with color zero everywhere. In turn for \(j=1,\ldots,r\), recolor each \(z\in U_j\) by the least of \(0,1,\ldots,|S|\) absent from its neighbors \(sz\), \(s\in S\). The rule is continuous since it uses finitely many clopen tests. No two neighbors change together, so the last step affecting either leaves their colors different. Write \(c_0\) for the final coloring. Then \(z\mapsto(\gamma\mapsto c_0(\gamma^{-1}z))\) is the desired map.

(b) We go through the numbers \(0,1,\ldots,|S|\). In the step for the number \(i\) we put all \(\gamma\) with \(c(\gamma)=i\) into \(N(c)\) for which no element \(\gamma s\) with \(s\in S\) was put into \(N(c)\) in an earlier step. Adjacent points occur at different steps. Once a point is selected, all its later neighbors are excluded. Each omitted point has a selected neighbor. Left translation preserves the rule at every step.

To decide membership of a point colored \(i\), inspect its neighbors and ask for membership decisions only at neighbors of strictly lower color. A point of color zero is always selected. By induction, for color \(i\) all tests lie within \(i\) steps of the original point. Thus \(\gamma(S\cup\{1\})^{|S|}\) contains every color needed to decide membership at \(\gamma\). \(\square\)

**Proposition 13 (minimal extensions).** Let \(\Gamma\) be a countable infinite group that acts minimally on a space \(B\) and freely on a space \(Z\). Let \(k\in\{1,2,3,\ldots\}\cup\{\infty\}\), and suppose that both \(B\) and \(B\times Z\) have the period \(k\). Then \(\Gamma\) has a free minimal action on a Cantor space \(X\) with the period \(k\) and with a continuous equivariant map \(X\to B\). If \(\Gamma\) is exact, this action can be chosen topologically amenable. The same \(X\) works for all finite commutative rings \(R\) with unit in the following sense. If the action on \(B\times Z\) has an \(R\)-charge, then so does the action on \(X\).

For example, let \(B\) have one point, and let \(Z\) be the space of Lemma 4 for \(R=\mathbb Q\). Both have infinite period. So every countable infinite group has a free minimal action on a Cantor space with infinite period, and it can be chosen topologically amenable if the group is exact.

### 10.2. A compact space of colorings and probability vectors

**Proof.** *The colors.* Let \(P=\prod_S P_S\), with \(S\) running through the nonempty finite symmetric subsets of \(\Gamma\setminus\{1\}\), and let \(A=B\times P\). By Lemma 12(a) there are continuous equivariant maps \(\kappa_S:Z\to P_S\). The action on \(P\) is free, since for \(g\ne1\) the coloring for \(S=\{g,g^{-1}\}\) distinguishes \(1\) and \(g^{-1}\).

*The probability vectors.* If \(\Gamma\) is not exact, let \(K\) be a point and omit all probability coordinates below. If \(\Gamma\) is exact, take a topologically amenable space \(K\) with a \(\mathbb Z\)-charge as in the proof of Proposition 6. The construction of this factor works for every exact group. Nonamenability is needed there only to exclude an invariant probability.

Write \(\mathrm{Prob}(\Gamma)\) for the probabilities on \(\Gamma\). Let \(i=(F_i,m_i)\) run through the pairs consisting of a finite subset of \(\Gamma\) and an integer \(m_i\geq0\), and put \(\delta_i=1/(m_i+1)\). There is a locally constant map \(a_i:K\to\mathrm{Prob}(\Gamma)\) with
\[
\|a_i(sx)-sa_i(x)\|_1\leq\delta_i\qquad(s\in F_i,\ x\in K).
\tag{21}
\]
Indeed start with a continuous map with error less than \(\delta_i/4\). On each member of a sufficiently fine finite clopen partition use one of its values there, changing the map by less than \(\delta_i/4\) in norm.

Let \(K_i\) be the convex hull of the finite image of \(a_i\). It is compact in the norm of \(\ell^1(\Gamma)\). Choose a finite set \(R_i\subseteq K_i\) and for each \(p\in K_i\) a point \(r_i(p)\in R_i\) with \(\|p-r_i(p)\|_1\leq\delta_i\). In forming the spaces
\[
\mathcal U=A\times\prod_i K_i^\Gamma,\qquad
\mathcal W=A\times\prod_i R_i^\Gamma
\]
we give each \(K_i\) the discrete topology. Thus rounding is continuous. The space \(\mathcal U\) need not be compact, but \(\mathcal W\) is compact, metrizable and zero-dimensional. On each power the action is by \((gu)(\gamma)=u(g^{-1}\gamma)\).

For \(0<r\leq1\) let \(U(r)\) consist of the points \(w=(b,(c_S),(u_i))\in\mathcal U\) for which there is, for every \(i\), a number \(b_i\) with
\[
\|u_i(\gamma s^{-1})-su_i(\gamma)\|_1\leq b_i<(1+r)\delta_i
\qquad(\gamma\in\Gamma,\ s\in F_i).
\tag{22}
\]
These sets are invariant. A stage of the construction consists of \(r\) and a continuous equivariant map \(F:\mathcal U\to\mathcal W\) that leaves the coordinate in \(B\) unchanged. Its closed invariant set is \(Y=\overline{F(U(r))}\). We start with \(r=1\) and the map \(F_0\) that replaces each \(u_i\) by \(r_i\circ u_i\) and leaves the other coordinates alone.

### 10.3. Why no period is lost at a finite stage

For \(x\in K\) let \(u_i^x(\gamma)=a_i(\gamma^{-1}x)\). By (21) applied at \(\gamma^{-1}x\), these fields satisfy (22) with \(b_i=\delta_i\) for every \(r>0\). At every stage we therefore have a map
\[
\Psi:B\times Z\times K\longrightarrow Y,\qquad
\Psi(b,z,x)=F\bigl(b,(\kappa_S(z))_S,(u_i^x)_i\bigr).
\]
It is continuous because the coordinates of the fields are locally constant. It is equivariant since \(u_i^{gx}(\gamma)=u_i^x(g^{-1}\gamma)\). In particular \(Y\) is nonempty.

(23) *If a constant \(m\) is a sum of differences on \(Y\), then \(k\) divides \(m\).* Compose with \(\Psi\). By (7) we can drop the factor \(K\), since it has a \(\mathbb Z\)-charge. Now use the period of \(B\times Z\).

### 10.4. Pasting a pattern with a margin for error

Let \(O\) be a clopen set in \(\mathcal W\) that meets \(Y\). Choose \(w^*=(b^*,(c_S^*),(u_i^*))\in U(r)\) with \(F(w^*)\in O\). By continuity of \(F\) there are a clopen neighborhood \(B^*\) of \(b^*\) and finitely many tests, on finite sets \(E_S,E_i\subseteq\Gamma\), with the following property.

(24) *If \(b\in B^*\) and the tested \(c_S,u_i\) agree with \(c_S^*,u_i^*\) on \(E_S,E_i\), respectively, then \(F(w)\in O\).*

We construct a continuous equivariant map \(T:\mathcal U\to\mathcal U\) that leaves \(b\) unchanged and takes \(U(r/2)\) into \(U(r)\). We shall make the tests succeed at many translates at once. The probability fields need extra space around each test, since an abrupt change could spoil (22).

*The space needed.* For each tested \(i\) take a bound \(b_i^*\) in (22) for \(u_i^*\), and put
\[
\alpha_i=\max\{b_i^*,(1+r/2)\delta_i\},\qquad
\varepsilon_i=\bigl((1+r)\delta_i-\alpha_i\bigr)/4>0.
\]
Let \(S_i=F_i\cup F_i^{-1}\). Choose a function \(\theta_i:\Gamma\to[0,1]\) with finite support \(P_i\), equal to one on \(E_i\), whose values at \(t\) and \(ts\) differ by at most \(\varepsilon_i\) for \(s\in S_i\). Choose an integer \(M>1/\varepsilon_i\). For any finite \(E\) we can make a finitely supported function with values in \(\{0,\ldots,M\}\), equal to \(M\) on \(E\) and changing by at most one along each step in \(S_i\). Start with the zero function for height zero. For height \(M\), first build height \(M-1\) on \(E\cup ES_i\) and then raise the values on \(E\) by one. Every neighbor of \(E\) already had height \(M-1\), since \(S_i\) is symmetric. Use \(E=E_i\) and divide by \(M\). Take a finite set \(J\) containing \(1\), all \(E_S(S\cup\{1\})\) and all \(P_i(S_i\cup\{1\})\) for the tests.

*The places.* There is a clopen set \(D\subseteq B^*\times P\) and a finite set \(H\subseteq\Gamma\) such that \(A=\bigcup_{g\in H}gD\) and, for each \(z=(b,(c_S))\in A\), the sets \(gJ\) with \(g^{-1}z\in D\) are pairwise disjoint. To see this, apply Lemma 12(a) to the free action on \(A\) with the set \(S_J=JJ^{-1}\setminus\{1\}\). Run the selection in the proof of Lemma 12(b) for \(S_J\), admitting only points \(g\) with \(g^{-1}b\in B^*\). There is at least one such point by minimality on \(B\). Every admitted point is selected or has a selected neighbor. The same finite tests as before, together with the clopen tests for admission, decide selection. Let \(D\) be the set where \(1\) is selected. By equivariance \(g\) is selected at \(z\) just when \(g^{-1}z\in D\). Separation gives disjointness, and compactness gives the finite cover.

*The colors.* For each tested \(S\) prescribe the new color \(c_S^*(t)\) at \(gt\) for every selected \(g\) and \(t\in E_S\). These prescriptions agree with the coloring rule, since no two different translates used here have neighboring prescribed points. Give the remaining points the temporary color zero. Go through their old colors \(0,\ldots,|S|\) in order, giving each point of the current old color the least color absent from its neighbors at that moment. This is possible since there are at most \(|S|\) neighbors. No two points changed at the same step are adjacent. Thus after the last step the coloring is proper.

*The fields.* For each tested \(i\) and selected \(g\), put
\[
u_i'(gt)=\theta_i(t)u_i^*(t)+(1-\theta_i(t))u_i(gt)\qquad(t\in P_i).
\]
Leave all other field values and all untested colors unchanged. These rules define \(T\). They commute with translation, since the selected points translate with the input. Each coordinate uses only finitely many tests for selection, since \(J\) is finite, and recoloring takes only finitely many steps with finite neighbor sets. Since field values have the discrete topology, \(T\) is continuous.

Suppose \(w\in U(r/2)\). For a pair \(\gamma,\gamma s^{-1}\) in (22) with either point in \(gP_i\), both points lie in \(gJ\). We can use the formula for \(u_i'\) at both points, with coefficient zero outside \(gP_i\). Using the first coefficient at both points would give a convex combination of two differences of norm at most \(\alpha_i\). Restoring the second coefficient changes the difference by at most \(2\varepsilon_i\), since two probability vectors have distance at most two. Thus \(\alpha_i+2\varepsilon_i<(1+r)\delta_i\) is a uniform bound for the new field, including pairs with neither value changed. Hence \(Tw\in U(r)\). For each selected \(g\), the base point \(g^{-1}b\) lies in \(B^*\), and all the tests in (24) hold at \(g^{-1}Tw\). So
\[
g^{-1}F(Tw)=F(g^{-1}Tw)\in O.
\tag{25}
\]

### 10.5. Placing all the patterns and passing to the limit

List the clopen sets of \(\mathcal W\) as \(O_1,O_2,\ldots\). There are only countably many since each is compact and hence a finite union of members of a countable base. At step \(n\geq1\) keep the previous stage if \(O_n\) misses \(Y_{n-1}\). Otherwise apply Section 10.4 with \(O=O_n\) and replace \((r,F)\) by \((r/2,F\circ T)\). In either case \(Y_n\subseteq Y_{n-1}\), since \(T(U(r/2))\subseteq U(r)\) when we make a change.

(26) *If \(O_n\) meets \(Y_{n-1}\), there is a finite set \(H_n\subseteq\Gamma\) such that every \(\zeta\in Y_n\) satisfies \(g^{-1}\zeta\in O_n\) for some \(g\in H_n\).* Take \(H_n=H\) from Section 10.4. For each input some \(g\in H\) is selected, so (25) gives the assertion on the image of \(U(r/2)\). The union of the sets \(gO_n\) for \(g\in H\) is closed, so it contains the closure \(Y_n\).

*The limit.* The intersection \(X=\bigcap_nY_n\) is compact, nonempty and invariant. Every clopen set of \(\mathcal W\) that meets \(X\) is visited by every orbit in \(X\), by (26). These sets give a base, so the action is minimal. The projection to \(B\) is onto by minimality there. The action on \(X\) is free by the colors. If there were an isolated point, every orbit would contain it, so \(X\) would be a single discrete orbit. This contradicts compactness since \(\Gamma\) is infinite. Thus \(X\) is a Cantor space.

If a constant \(m\) is a sum of differences on \(X\), extend the finitely many continuous integral functions in the equation to \(\mathcal W\), using disjoint clopen neighborhoods of their fibers. The equation holds on a clopen neighborhood of \(X\). This neighborhood contains \(Y_n\) for all large \(n\), since otherwise the nested compact sets outside it would have nonempty intersection. By (23), \(k\mid m\). For \(k=\infty\) this forces \(m=0\). For finite \(k\) the equation for \(k\) on \(B\) pulls back to \(X\). Thus \(X\) has period \(k\).

*Topological amenability.* For exact \(\Gamma\) let \(\varrho_i(\zeta)\) be the \(i\)-th rounded field of \(\zeta\) at \(1\). For \(\zeta=F_0(w)\), \(w\in U(1)\), we have \(\varrho_i(s\zeta)=r_i(u_i(s^{-1}))\). By (22) at \(1\) and the two rounding errors,
\[
\|\varrho_i(s\zeta)-s\varrho_i(\zeta)\|_1\leq4\delta_i\qquad(s\in F_i).
\]
By continuity this holds on \(Y_0\), hence on \(X\). We can prescribe \(F_i\) and make \(\delta_i\) arbitrarily small. This proves topological amenability.

*Charges.* Let \(R\) be a finite commutative ring with unit and suppose \(B\times Z\) has an \(R\)-charge. Apply the slice formula after (7) with the integer charge on \(K\) to obtain an \(R\)-charge on \(B\times Z\times K\). By composition with the maps \(\Psi\) we obtain charges \(\nu_n\) on \(Y_n\). Fix an ultrafilter on the natural numbers containing every tail. For \(f\in C(X,\mathbb Z)\) take a continuous integral extension \(\tilde f\) to \(\mathcal W\). Give \(f\) the value taken by \(\nu_n(\tilde f|_{Y_n})\) on a set of indices in the ultrafilter. There is exactly one such value since \(R\) is finite. Two extensions agree on \(Y_n\) for all large \(n\), by the same compactness argument as for the period. Thus the value is independent of the extension. Taking finite intersections in the ultrafilter gives additivity, invariance and the value one on the constant one. This proves the assertion for every such \(R\) on the same \(X\). \(\square\)

## 11. How much room does a flow need?

### 11.1. Integer flows and copy counts

To apply Proposition 13 we need a minimal base \(B\) and a free space \(Z\) for which \(B\) and \(B\times Z\) have the same period. Taking an arbitrary minimal subset can destroy the lower bound, as the last example of Section 7 warns. We first build a space on which the equation for \(k\) holds locally. We will then force every surviving pattern to recur while keeping control of all constant equations.

Fix \(k\ge1\) and a finitely generated nonamenable subgroup \(H\le\Gamma\). **The graph.** Let \(S\) be a finite set of generators of \(H\) with \(S=S^{-1}\) and \(1\notin S\). Let \(G\) be the graph with the vertex set \(\Gamma\) and the edges \(\{v,vs\}\), \(v\in\Gamma\), \(s\in S\). Its components are the cosets \(vH\), every vertex has \(\Delta=|S|\) neighbors, and \(\Gamma\) acts on \(G\) by multiplication from the left. Let \(d_G\) be the distance in \(G\), with the value \(\infty\) for vertices in different components. For a finite set \(U\subseteq\Gamma\) let \(\partial U\) be the set of all edges with exactly one vertex in \(U\), and for disjoint sets \(U\) and \(W\) let \(e(U,W)\) be the number of edges that join them. Since \(H\) is not amenable, there is an \(\eta>0\) with \(|\partial U|\geq\eta|U|\) for all finite \(U\subseteq\Gamma\). This is the edge form of the Følner criterion on the Cayley graph of \(H\), summed over the cosets.

We also use a left-invariant integral metric \(d\) on \(\Gamma\) with finite balls and \(d\le d_G\). Enumerate \(\Gamma\). Let \(E_n\) consist of \(1\), the generators in \(S\), the first \(n\) elements of the enumeration and their inverses. Put \(K_n=E_n^n\). These finite symmetric sets increase to \(\Gamma\), with \(K_0=\{1\}\) and \(K_mK_n\subseteq K_{m+n}\). Define \(d(v,w)\) as the least \(n\) with \(v^{-1}w\in K_n\). The product inclusion gives the triangle inequality, symmetry gives \(d(v,w)=d(w,v)\), and \(K_0=\{1\}\) gives positive distance between distinct points. The ball of radius \(n\) at \(v\) is \(vK_n\). Each graph edge has length one. The distance of a point from a set and the distance of two sets are the least distances of their points, with value \(\infty\) if a set is empty.

**Flows.** A *flow* is a function \(f\) with integral values on the set of all ordered pairs \((v,w)\) of neighbors in \(G\) with \(f(w,v)=-f(v,w)\). Its divergence at \(v\) is \(\mathrm{div}f(v)=\sum_wf(v,w)\), where \(w\) runs through the neighbors of \(v\). The group acts by \((gf)(v,w)=f(g^{-1}v,g^{-1}w)\). For an integer \(C\geq1\) let \(\mathcal D_C\) be the space of all flows \(f\) with \(|f|\leq C\) and with \(\mathrm{div}f(v)=k\) for all \(v\).

(27) *On every nonempty closed invariant subset of \(\mathcal D_C\) the constant \(k\) is a sum of differences.* For every \(s\in S\) put \(F_s(f)=\max\{f(1,s),0\}\). Since \((sf)(1,s)=f(s^{-1},1)=-f(1,s^{-1})\), the value \(F_s(sf)\) is the negative part of \(f(1,s^{-1})\). Inversion permutes \(S\). Hence
\[
\sum_{s\in S}\bigl(F_s(f)-F_s(sf)\bigr)=\sum_{s\in S}f(1,s)=k.
\]

We give flows the product topology. A flow is recorded by the symbol \((f(v,vs))_{s\in S}\) at \(v\), with entries in \(\{-C,\ldots,C\}\). Antisymmetry and divergence are closed local conditions. Thus \(\mathcal D_C\) is a subshift, a closed invariant part of a full shift on a finite alphabet.

### 11.2. Reserving finite regions

Suppose we must leave all edges touching \(A\) unchanged. Each edge from a set \(U\) outside \(A\) into \(A\) may cost twice its capacity. We lose the freedom to use capacity \(C\) in our direction and may already have \(C\) going the other way. We measure expansion after paying that cost.

**Good sets.** Let \(\lambda>0\). A finite set \(A\subseteq\Gamma\) is called *\(\lambda\)-good* if
\[
C|\partial U|-2C\,e(U,A)\geq\lambda|U|
\tag{28}
\]
for every finite set \(U\subseteq\Gamma\setminus A\).

**Lemma 14 (good sets).** Let \(0<\lambda<C\eta\).

(a) Every finite subset of \(\Gamma\) is contained in a \(\lambda\)-good finite set.

(b) Let \(A\) be \(\lambda\)-good, let \(0<\delta<\lambda\), and let \(A_1,\ldots,A_r\) be finite sets with at most \(m\) points. Let \(a\geq C\Delta m/\delta\) be an integer, and let \(d(A_i,A_j)>2a\) for \(i\neq j\). Then there is a \((\lambda-\delta)\)-good finite set \(A'\) that contains \(A,A_1,\ldots,A_r\) such that every point of \(A'\setminus A\) has a distance of at most \(a\) from one of the sets \(A_i\).

(c) Let \(\mathcal P_1,\ldots,\mathcal P_n\) be families of \(\lambda\)-good finite subsets of \(\Gamma\), let \(\delta_1,\ldots,\delta_n>0\), and let \(b_i\geq C\Delta/\delta_i\) be integers. Suppose that \(d(A,A')>2b_i+1\) for different sets \(A\in\mathcal P_i\) and \(A'\in\mathcal P_j\) with \(i\leq j\). Let \(P\) be the union of all these sets. Then for every finite set \(U\subseteq\Gamma\setminus P\)
\[
C|\partial U|-2C\,e(U,P)\geq(\lambda-\delta_1-\cdots-\delta_n)|U|.
\tag{29}
\]

**Proof.** For disjoint finite sets \(U\) and \(W\) we have \(|\partial(U\cup W)|=|\partial U|+|\partial W|-2e(U,W)\).

(a) Let \(A_0\) be the given set. For finite \(A\supseteq A_0\) let \(\psi(A)=C|\partial A|-\lambda|A|\). Since \(\psi(A)\geq(C\eta-\lambda)|A|\), and since \(\psi\) takes only finitely many values on sets of bounded size, there is an \(A\) for which \(\psi(A)\) is minimal. If \(U\) is finite and disjoint from \(A\), then \(\psi(A\cup U)\geq\psi(A)\), and this is (28).

(b) Now let \(\psi(W)=C|\partial W|-(\lambda-\delta)|W|\), and among all finite sets that contain \(A,A_1,\ldots,A_r\) let \(A'\) be one with the least value of \(\psi\). As in (a), \(A'\) is \((\lambda-\delta)\)-good. Fix \(x\in A'\setminus A\). Let \(W\) be the smallest subset of \(A'\setminus A\) containing \(x\) and closed under taking neighbors in \(A'\setminus A\), and let \(W_0\) be the set of all points of \(W\) that belong to one of the sets \(A_i\). The only edges between \(W\) and \(A'\setminus W\) are those between \(W\) and \(A\). Since \(A\) is \(\lambda\)-good, \(\psi(A')\geq\psi(A'\setminus W)+\delta|W|\). The set \((A'\setminus W)\cup W_0\) contains \(A,A_1,\ldots,A_r\) as well, so
\[
\psi(A')\leq\psi((A'\setminus W)\cup W_0)\leq\psi(A'\setminus W)+C|\partial W_0|\leq\psi(A'\setminus W)+C\Delta|W_0|.
\]
Hence \(\delta|W|\leq C\Delta|W_0|\). So \(W\) meets a number \(p\geq1\) of the sets \(A_i\), and \(|W|\leq C\Delta pm/\delta\leq pa\). Suppose \(x\) has distance greater than \(a\) from every \(A_i\). Choose \(y_i\in W\cap A_i\) for each set met by \(W\). The \(p\) balls of radius \(a\) about these points are disjoint. Each contains at least \(a+1\) points of \(W\). Indeed the ball of radius zero contains \(y_i\). If the intersection with \(W\) failed to grow from radius \(j\) to \(j+1\), with \(j<a\), then the points of \(W\) at distance greater than \(j\) from \(y_i\) would be closed under taking neighbors in \(A'\setminus A\), since one step changes distance by at most one. They include \(x\) and omit \(y_i\), contradicting the minimality of \(W\). Thus \(|W|\ge p(a+1)\), a contradiction.

(c) We use induction on \(n\). For \(n=0\) we have \(C|\partial U|\geq C\eta|U|\geq\lambda|U|\). Now let \(n\geq1\), let \(Q\) be the union of the sets in \(\mathcal P_2,\ldots,\mathcal P_n\), and put \(\lambda'=\lambda-\sum_{i=2}^n\delta_i\).

For \(1\leq r\leq b_1\), give each \(u\in U\) the label \(A\in\mathcal P_1\) if \(d(u,A)\leq r\), and leave it unlabelled if there is no such \(A\). Since \(2r+1\leq2b_1+1\), the label is unique and no edge joins points with different labels. Moreover a point labelled \(A\) can have neighbors in \(P\) only in \(A\). An unlabelled point has no neighbor in any set of \(\mathcal P_1\), since \(r\geq1\).

Partition \(U\) by these labels, taking the unlabelled points as one further class. For each class \(W\) we have
\[
C|\partial W|-2C\,e(W,P)\geq\lambda'|W|.
\]
Indeed for a label \(A\) this follows from (28) for \(A\), and for the unlabelled class it follows from the induction hypothesis for \(Q\). Let \(N_r\) be the number of ordered pairs of neighbors in \(U\) in different classes. Adding over the nonempty classes gives
\[
C|\partial U|-2C\,e(U,P)+C N_r\geq\lambda'|U|.
\]
Each ordered pair is counted at most once as \(r\) varies. For if it is counted, one point is labelled and the other is not. Their distances from the union of \(\mathcal P_1\) must then be \(r\) and \(r+1\), since \(d\) takes integral values and \(d\leq d_G\). Thus \(\sum_{r=1}^{b_1}N_r\leq\Delta|U|\). Averaging the last inequality over \(r\) costs at most \(C\Delta|U|/b_1\leq\delta_1|U|\), giving (29). \(\square\)

## 12. Making every surviving pattern recur

### 12.1. Shapes, holes and marks

Choose an integer \(C>k/\eta\), then choose \(k<\lambda_1<C\eta\). We shall spend a little of the margin above \(\lambda_1\) on enlarging each shape and a little of the margin below it on placing many shapes at once. Choose positive \(\delta_i\) so that, with \(e_0=0\),
\[
e_n=\sum_{i=1}^n\delta_i<\min\{C\eta-\lambda_1,\lambda_1-k\}
\]
for every finite \(n\). Put \(\lambda'_n=\lambda_1-e_n>k\) and choose integers \(b_i\ge C\Delta/\delta_i\).

For \(n=1,2,\ldots\) we shall construct the following data. A *shape of scale \(n\)* consists of a \(\lambda_1\)-good finite set \(B_n\subseteq\Gamma\) with \(1\in B_n\), of a flow \(f_n^\circ\in\mathcal D_C\), and of a finite set \(\Lambda_n\) of pairs \((g,j)\) with \(1\leq j<n\) and \(gB_j\subseteq B_n\). Let \(D_n\) be the largest distance of two points of \(B_n\), and let \(a_n\geq C\Delta|B_n|/\delta_n\) be an integer. There will also be integers \(L_n\) and \(R_n\). We put
\[
T_n=L_n+D_n,\qquad w_n=R_n+T_n+\sum_{i<n}q_i,\qquad q_n=w_n+D_n+a_n,
\]
and we require
\[
L_n\geq\max\{2b_n+1,2a_n,L_{n-1}\},\qquad R_n\geq T_n+\sum_{i<n}q_i+a_n+D_n,
\tag{30}
\]
where \(L_0=0\).

A *marked flow of stage \(n\)*, \(n\geq0\), consists of a flow \(f\in\mathcal D_C\) and of sets \(M_1,\ldots,M_n\subseteq\Gamma\). If \(g\in M_j\), we call \((g,j)\) a mark of scale \(j\) and \(gB_j\) its hole. We impose three conditions.

(M1) If \((g,j)\) is a mark, then \(f(gv,gw)=f_j^\circ(v,w)\) for all neighbors \(v,w\) with \(v\in B_j\), and \((gg',j')\) is a mark for every \((g',j')\in\Lambda_j\).

(M2) If \((g,i)\) and \((g',j)\) are different marks and \(i\leq j\), then either \((g'^{-1}g,i)\in\Lambda_j\) or \(d(gB_i,g'B_j)>L_i\).

(M3) For all \(v\in\Gamma\) and \(1\leq j\leq n\) there is a mark \((g,j)\) with \(d(v,g)\leq R_j\).

In the first case of (M2) we say that \((g,i)\) lies inside \((g',j)\). A mark is an *outer mark* if it does not lie inside another mark. Fix a mark \((g,i)\). Among the holes containing its center \(g\), take one of largest scale, say \(hB_j\). Such a hole exists since \(g\in gB_i\) and there are only \(n\) scales. Its mark is outer, since any containing mark would have larger scale and still contain \(g\). Unless the two marks agree, (M2) forces \((h^{-1}g,i)\in\Lambda_j\), since the holes meet at \(g\). In particular \(gB_i\subseteq hB_j\). Different outer holes are disjoint and nonadjacent by (M2), so this outer mark is unique. By Lemma 14(c) the union \(P\) of all holes satisfies \(C|\partial U|-2C\,e(U,P)\ge\lambda'_n|U|\) for every finite \(U\) outside \(P\), by grouping the outer marks according to scale and starting with \(\lambda_1\). The marked flows of stage \(n\) form a space on which \(\Gamma\) acts.

![A large marked region contains smaller marked regions. Protected edges include the edges crossing the boundary.](figures/holes.png)
*Figure 4. Each outer mark fixes all edges meeting its hole, including edges leaving it. The bound on exterior neighbors at right uses the free tree in Section 13. It is not assumed for the repairs in Section 14.*

For fixed shapes the conditions are closed. A violation of (M1) or (M2) is detected by finitely many coordinates. For (M3) each ball to be checked is finite. The mark coordinates are indicators, so the resulting space is compact. We now explain how to choose the shapes so that an enclosed mark brings all its required descendants.

### 12.2. Enlarging a shape to include the required marks

Let \(n\ge1\). Choose any witness \((f^\circ,M_1^\circ,\ldots,M_{n-1}^\circ)\) of stage \(n-1\), and a finite set \(N_n\) containing \(1\). For stage zero we only need a flow. For this scale choose \(\lambda_1+e_{n-1}\le\lambda_0<C\eta\). By Lemma 14(a) there is a \(\lambda_0\)-good finite set \(A_n\) that contains \(N_n\). For \(j=n-1,n-2,\ldots,1\) we construct \(A_j\) from \(A_{j+1}\) as follows. Let \(G_j\) be the set of all \(g\in M_j^\circ\) with \(d(g,A_{j+1})\leq w_j\). By (M2) and (30) the sets \(gB_j\), \(g\in G_j\), have distances greater than \(L_j\geq2a_j\) from one another. So by Lemma 14(b) with \(\delta=\delta_j\) there is a \((\lambda_0-\delta_j-\cdots-\delta_{n-1})\)-good finite set \(A_j\) that contains \(A_{j+1}\) and all these sets, and every point of \(A_j\setminus A_{j+1}\) has a distance of at most \(a_j\) from one of the sets \(gB_j\), \(g\in G_j\). So every point of \(A_j\) has a distance of at most \(w_j+D_j+a_j=q_j\) from \(A_{j+1}\).

Let \(B_n=A_1\) and \(f_n^\circ=f^\circ\). The total loss was at most \(e_{n-1}\), so \(B_n\) is \(\lambda_1\)-good. Let \(\Lambda_n\) consist of all pairs \((g,j)\) with \(g\in G_j\), \(1\leq j<n\), and of all pairs \((gg',j')\) with \(g\in G_j\) and \((g',j')\in\Lambda_j\). All of these pairs are marks of the chosen witness, and by induction \((gg',j')\in\Lambda_n\) for all \((g,j)\in\Lambda_n\) and \((g',j')\in\Lambda_j\).

(31) *If \(j<n\) and \(d(v,B_n)\leq T_j\), then there is a \((g,j)\in\Lambda_n\) with \(d(v,g)\leq R_j\).* There is a point \(u\in A_j\) with \(d(v,u)\leq T_j+\sum_{i<j}q_i\). First let \(u\in A_{j+1}\). By (M3) there is a \(g\in M_j^\circ\) with \(d(v,g)\leq R_j\). Then \(d(g,u)\leq w_j\), so \(g\in G_j\). Now let \(u\notin A_{j+1}\). Then the distance of \(u\) from \(gB_j\) is at most \(a_j\) for some \(g\in G_j\), and so \(d(v,g)\leq T_j+\sum_{i<j}q_i+a_j+D_j\leq R_j\) by (30).

After constructing \(B_n\) we can increase \(L_n\) and then \(R_n\) as needed subject to (30). The numbers \(w_n,q_n\) are only used for future scales. Inside a single outer mark, all previously required marks and flow values agree by (M1) for its witness. The lists are transitive by construction.

### 12.3. Which pattern to choose

At stage \(n\) take **all** marked flows satisfying (M1)–(M3) for the shapes chosen so far. In Section 13 we impose the same binary restriction on the flows at every stage, including stage zero. Let \(\mathcal A_n\) be the projection onto the flow coordinate. These sets are compact and invariant. They decrease, since on forgetting the marks of the last scale we have a marked flow of the preceding stage. Sections 13 and 14 will prove nonemptiness at every stage. It suffices to construct a subfamily for this purpose. For the next shape we may use any admissible witness.

List the clopen subsets of \(\mathcal D_C\) as \(O_1,O_2,\ldots\). Each is a finite union of cylinders, by compactness. Conversely the cylinders form a basis. Consider these sets in order. If we have \(n-1\) shapes and \(O_j\) misses \(\mathcal A_{n-1}\), pass to the next set without adding a shape. Otherwise choose \(f^\circ\in O_j\cap\mathcal A_{n-1}\) together with witnessing marks. Choose a finite \(N_n\) containing \(1\) such that agreement with \(f^\circ\) on the edges incident to \(N_n\) implies membership in \(O_j\). Use this witness and \(N_n\) in Section 12.2 to make the shape of scale \(n\).

(32) *If \(O_j\) gave rise to scale \(n\), then for every \(f\in\mathcal A_n\) there is a \(g\in\Gamma\) with \(d(1,g)\le R_n\) and \(g^{-1}f\in O_j\).* Indeed (M3) supplies a mark \((g,n)\) within this distance of \(1\). By (M1) the flow \(g^{-1}f\) agrees with \(f_n^\circ\) on the edges incident to \(B_n\supseteq N_n\).

Let \(n(j)\) be the number of shapes after \(j\) steps, starting with \(n(0)=0\). Then
\[
B=\bigcap_{j\ge0}\mathcal A_{n(j)}
\]
is nonempty, compact and invariant. Every \(O_j\) meeting \(B\) gave rise to a shape when we considered it. By (32) the orbit of every point of \(B\) meets \(O_j\). Thus the action on \(B\) is minimal. Recording the values on the pairs \((v,vs)\), \(s\in S\), at each \(v\) identifies \(B\) with a subshift on a finite alphabet.

### 12.4. Passing the period to the limit

Fix a compact zero-dimensional \(\Gamma\)-space \(Z\). Assume that every constant which is a sum of differences on \(\mathcal A_n\times Z\) is divisible by \(k\) at every stage. By (27) the constant \(k\) is a sum of differences on \(B\), and hence on \(B\times Z\). Conversely, let a constant \(m\) be a sum of differences on \(B\) or on \(B\times Z\). In both cases it is one on \(B\times Z\). The integer-valued functions in the equation extend continuously to \(\mathcal D_C\times Z\). Indeed their finitely many clopen level sets in the closed subspace can be separated by disjoint clopen neighborhoods. The equation holds on a clopen set that contains \(B\times Z\). The sets \(\mathcal A_{n(j)}\times Z\) are decreasing compact sets with intersection \(B\times Z\). Thus the equation holds on one of them. Hence \(k\) divides \(m\). So \(B\) and \(B\times Z\) both have period \(k\). All that remains is to produce marked flows with this finite-stage guarantee.

## 13. A shared ray in two different forests

Suppose that \(\Gamma\) contains a free subgroup of rank two. We give a binary construction for \(k\ge2\). At each finite stage we first place the required patterns, leaving the other edges blank. The edges still available at a vertex will suffice to grow a tree there. The key point is that *two* completions, even with different placements of the patterns, have a common path on which to compare their coefficients.

### 13.1. The color space and the available room

Take \(Z=U=\prod_S P_S\), where \(S\) runs over all nonempty finite symmetric subsets of \(\Gamma\setminus\{1\}\) and \(P_S\) is as in Lemma 12. This action is free. If \(g\ne1\), the field for \(\{g,g^{-1}\}\) has different colors at \(1\) and \(g^{-1}\). The free action of Lemma 4 with a rational charge maps equivariantly and continuously into \(U\) by Lemma 12(a) in each coordinate. Pushing the charge forward proves that \(U\) has infinite period.

We need one more fact about \(U\). Given \(u,u'\in U\), every neighborhood of \(u'\) contains a point obtained from \(u\) by changing finitely many colors in finitely many factors. It suffices to meet a cylinder. In each affected factor copy \(u'\) on the prescribed finite set and keep \(u\) outside that set and its neighbors. No prescribed point is adjacent to an untouched point. Fill the remaining finite buffer greedily. At most \(|S|\) colors are excluded and \(|S|+1\) are available.

Let \(r=k+3\). By Lemma 11 the given free subgroup of rank two contains a subgroup \(H\) of index \(r-1\) freely generated by \(d_1,\ldots,d_r\). Use these generators and their inverses in Section 11. The graph is a forest of degree \(\Delta=2r\). By removing a leaf or an isolated vertex at each step, we see that a finite nonempty set \(A\) spans at most \(|A|-1\) edges. Each contributes twice to the sum of degrees, so \(|\partial A|\ge 2r|A|-2(|A|-1)\). We may take \(\eta=2r-2\). Use
\[
C=1,\qquad\lambda_0=2r-3,\qquad\lambda_1=2r-\tfrac{13}4,\qquad\delta_i=2^{-i-2}.
\]
Since \(e_n<1/4\), the same \(\lambda_0\) works at every scale and \(\lambda'_n>2r-\tfrac72>k\). We require \(f(v,vd_i)\in\{0,1\}\) on every positive edge. The reverse value is its negative. Retain all marked flows with this property. We show by induction that these spaces are nonempty and have the guarantee in Section 12.4.

### 13.2. Placing the holes before choosing the flow

For \(n=0\) use no marks. At a positive stage construct the shape as in Sections 12.2–12.3 and choose \(L_n,R_n\) satisfying (30). For each \(u\in U\) place outer marks in descending order \(n,n-1,\ldots,1\). Whenever placing a mark, include its entire translated list of inner marks.

At scale \(j\) consider the sites at distance greater than \(R_j\) from all already present centers of scale \(j\). On these sites take a maximal set of centers at pairwise distances greater than \(R_j\). Use the colors of \(u\) for the punctured \(d\)-ball of radius \(R_j\), in increasing color order as in Lemma 12(b), ignoring ineligible sites. Thus every site is within \(R_j\) of a center of scale \(j\). No subsequent step removes marks. This proves (M3), and each test is continuous and equivariant since it uses finitely many color rounds in finite balls.

Two new holes of equal scale are at distance greater than \(L_j\), since \(R_j\ge L_j+2D_j\). If a new hole were at distance at most \(L_j\) from a larger outer hole, its center would be within \(T_j\) of that hole. By (31) a center of scale \(j\) would already lie within \(R_j\), a contradiction. This proves (M2) for outer marks. It holds inside each copied list by the witness, and between lists by containment and monotonicity of the \(L_i\).

Let \(P=P(u)\) be the union of the holes. Copy the prescribed flow to every edge touching an outer hole. Set it to zero on all other edges. Call this partial assignment, extended by zero, \(h_u\). No edge touches two outer holes. The nested prescriptions hold by the witness. The value at each edge is continuous in \(u\) since only finitely many translates of the finitely many shapes can touch it.

### 13.3. Filling the exterior

If \(v\notin P\), applying the estimate after (M3) to the singleton \(\{v\}\) gives
\[
2r-2e(\{v\},P)\ \ge\ 2r-\tfrac72 .
\]
The integer \(e(\{v\},P)\) is at most one. Put
\[
b_v(u)=k-\mathrm{div}\,h_u(v).
\]
This is zero on \(P\). Elsewhere it is one of \(k-1,k,k+1\), since at most one incident edge has a prescribed value. At least \(r-1=k+2\) positive edges from \(v\) have both ends outside \(P\).

Declare the vertices outside \(P\) active. A positive edge is eligible if both endpoints are active. At each active vertex take the first \(b_v(u)+1\) eligible positive edges in the order \(d_1,\ldots,d_r\). We have enough edges and take at least two. This gives the forest of Section 5 over \(U\), with one layer and \(r_v=b_v\). All vertex and edge conditions are clopen and equivariant. The underlying graph is a subgraph of the free Cayley forest.

For a choice of ends add the bit \(p_e\) to \(h_u\) on each selected positive edge, with the opposite change on its reverse. These edges previously had value zero. By (8) the added divergence at \(v\) is \(b_v(u)\), giving divergence \(k\) everywhere. The result is binary on positive edges and respects (M1). We have proved nonemptiness, including at stage zero, and obtained a continuous equivariant map
\[
\Omega\longrightarrow\mathcal A_n\times U
\]
by keeping \(u\) as second coordinate. Surjectivity is unnecessary.

### 13.4. Making the coefficient constant

Suppose \(m\) is a sum of differences on \(\mathcal A_n\times U\). Pull the equation back along this map. By Lemma 7, on \(U\) we have
\[
[m]=[a(u,1)b_1(u)].
\]
The coefficient \(a(u,v)\) is continuous in \(u\), equivariant and constant on each component of the selected forest. The problem is that these components depend on \(u\).

![Two choices at each of three successive vertices share at least one generator.](figures/ray.png)
*Figure 5. For period two, each selection contains at least two of the first three labels. The common label can change from step to step. It still gives a ray in both forests.*

Take two color fields for which \(1\) is active. At a vertex active for both, each selection includes at least \(k\) of the first \(k+1\) generators. At most one of these generators is ineligible, and we take at least \(k\) in the fixed order. Thus the selections share at least \(2k-(k+1)=k-1\ge1\) of these generators. A common step keeps both endpoints active in both fields and preserves each coefficient.

First suppose that \(u,u'\) differ at only finitely many coordinates. By compactness \(a(u,1)\) depends on a fixed finite set of coordinates. By equivariance \(a(u,v)=a(v^{-1}u,1)\), so only finitely many \(v\) can give different coefficients for the two fields. Indeed only finitely many translates of the observation set can meet a changed coordinate.

Suppose the two root coefficients differ. In the free subgroup on \(d_1,\ldots,d_{k+1}\) consider the vertices \(v\) active for both fields with
\[
             a(u,v)=a(u,1),\qquad a(u',v)=a(u',1).
\]
This set is finite and contains \(1\). Choose \(v\) in it maximizing the exponent sum, the homomorphism to \(\mathbb Z\) taking each of these generators to \(1\). A common step gives another such vertex \(vd_i\) with exponent sum larger by one. This contradiction proves equality at the root.

Now allow arbitrary \(u,u'\) with active root. The neighborhood of \(u'\) on which the root remains active and its coefficient remains unchanged contains a finite modification of \(u\) by Section 13.1. Thus we can choose \(a_0\) equal to the root coefficient wherever the root is active, taking \(a_0=0\) if this set is empty. On the complement \(b_1=0\). Finally the divergence of \(h_u\) at \(1\) is a sum of differences by the calculation in (27), which uses only antisymmetry and equivariance. Hence
\[
[m]=a_0[b_1]=a_0[k]\quad\text{on }U.
\]
The infinite period of \(U\) gives \(m=a_0k\). This is the finite-stage guarantee. Section 12.4 now gives a minimal binary flow subshift \(B\) with both \(B\) and \(B\times U\) of period \(k\). At \(v\) it suffices to record the \(r\) bits on the positive edges from \(v\). Antisymmetry recovers the reverse values continuously, so the alphabet can be taken to be \(\{0,1\}^r\).

## 14. Repairing the flow in a one-ended group

**Proposition 15 (minimal subshifts of finite period).** Let \(\Gamma\) be a countable nonamenable group and \(k\ge1\) an integer. There are a minimal subshift \(B\) on a finite alphabet and a free Cantor action \(Z\) of \(\Gamma\) such that \(B\) and \(B\times Z\) both have period \(k\).

**Proof.** In any construction of this pair we may multiply the free space by a Cantor space with trivial action. This makes the free space a Cantor space, and the projection and its equivariant section preserve the period of the product in both directions. Thus for \(k\ge2\) Section 13 proves the proposition if \(\Gamma\) contains a free subgroup of rank two.

Suppose now that every finitely generated nonamenable subgroup of \(\Gamma\) has one end. In Section 15 we show why this covers the remaining groups, and give a short proof for \(k=1\) valid for every group in the proposition. Here we use a free space \(Z\) of period \(k\) from Theorem B. Its equation for \(k\) gives a flow. Each time we insert a new pattern into the flow, the divergence may change just outside the pattern. We shall correct this change using only edges outside the holes.

Use the graph and metrics of Section 11. We specify the generators below. One end means that deleting finitely many vertices leaves exactly one infinite component in the Cayley graph of \(H\). Equivalently we may delete finitely many edges, since degrees are finite. We shall use the following equivalent form.

(33) *If a component of \(G\) is divided into two infinite sets, then infinitely many edges join these sets.* For otherwise we could remove finitely many edges and get finitely many connected parts, each of them contained in one of the two sets. At least two of them would be infinite, and \(H\) would have more than one end. Conversely, if deleting finitely many edges leaves two infinite components, one of them and its complement contradict (33).

### 14.1. Starting with a bounded flow

Take \(Z=Z_k\) from Theorem B and write
\[
k=\sum_i(h_i-h_i\circ g_i),\qquad h_i\in C(Z,\mathbb Z),\quad g_i\ne1.
\]
Choose a finite symmetric set \(S\subseteq\Gamma\setminus\{1\}\) containing the \(g_i\) and satisfying \(|SF|\ge4|F|\) for all finite \(F\subseteq\Gamma\). Indeed, by the Følner criterion there is a finite symmetric set containing \(1\) which increases cardinalities by a factor bounded away from one. Take a power giving a factor at least five, remove \(1\) and add the required elements and their inverses. By inversion \(|FS|\ge4|F|\) as well. In particular \(H=\langle S\rangle\) is nonamenable, so (33) holds. Each point of \(FS\setminus F\) is the outer endpoint of a boundary edge of \(F\), so we may take \(\eta=1\).

For \(s\in S\) set
\[
\varphi_0(z)(v,vs)
=\sum_{i:g_i=s}h_i(v^{-1}z)
 -\sum_{i:g_i=s^{-1}}h_i(s^{-1}v^{-1}z).
\]
Reversing the pair interchanges the two sums, even if \(s=s^{-1}\). Summing over \(s\) gives the equation for \(k\) at \(v^{-1}z\). This map is continuous and equivariant. Since the functions \(h_i\) are bounded, we may take an integer \(C>k\) strictly larger than all absolute values of the flow. Use Section 12 with \(\lambda_1=(C+k)/2\), \(\delta_n=(\lambda_1-k-e_{n-1})/2\) and \(\lambda_0=\lambda_1+e_{n-1}\) at scale \(n\). Indeed \(e_n\) stays strictly below \(\lambda_1-k=C-\lambda_1\), since each step uses half the remaining margin.

**One graph for all finite periods.** We can choose \(H\) and \(S\) independently of \(k\). In Section 8.1 fix one injection giving \((n+1)u\le nu\) on \(X_0\). To reduce any larger number of copies to \(n\), apply this injection repeatedly, leaving the other copies in place at each step. This gives the maps \(\Phi_i\) for every \(k\), since \(|L_i|\ge n\). All their motions are products of the finitely many motions of the fixed injection. The edge displacements in the forests belong to the subgroup generated by these motions, as do the motions in the signed sum giving \(k\) in Section 8.4. Now
\[
h-h\circ(st)=(h-h\circ s)+(h\circ s-(h\circ s)\circ t).
\]
Thus we may use just the original motions and their inverses in every equation. Include them, except for \(1\), in the same expanding set \(S\) for all \(k\). The space \(Z_k\) and the bound \(C\) may still depend on \(k\).

### 14.2. Routing a finite defect

**Repairing a flow.** Let \(P\subseteq\Gamma\), and let \(f\) be a flow with \(|f|\leq C\). A pair \((v,w)\) of neighbors is called *free* if \(v,w\notin P\) and \(f(v,w)<C\). A *free path* is a path \(v_0,v_1,\ldots,v_l\) for which all pairs \((v_{i-1},v_i)\) are free. If we add \(1\) to \(f\) at the pairs of such a path of positive length without repeated vertices, and subtract \(1\) at the opposite pairs, then \(|f|\leq C\) remains true. The divergence increases by \(1\) at \(v_0\) and decreases by \(1\) at \(v_l\), and it does not change at the other vertices. We shall need the following condition.

(34) *If \(Q\) is a component of \(G\), and if \(Q\setminus P\) is divided into two infinite sets \(U\) and \(U'\), then there are infinitely many free pairs \((v,w)\) with \(v\in U\) and \(w\in U'\).*

This condition persists under finite changes of \(P\) and \(f\). Indeed, a partition for the new holes gives one for the old holes by moving only finitely many points. Only finitely many of the old free pairs can be lost, since degrees are finite.

(35) *Let the connected components of the graph that \(G\) induces on \(P\) have at most \(m\) points. Suppose that for some \(p\) there is a free path with at most \(p\) edges from \(v\) to \(w\) whenever \(v,w\notin P\) and \(d_G(v,w)\leq m+1\). Then (34) holds, and for all \(t\geq1\) and all \(v,w\notin P\) with \(d_G(v,w)\leq t\) there is a free path from \(v\) to \(w\) with at most \(pt\) edges.* For the second assertion follow a path in \(G\) of length at most \(t\). Keep track of the last vertex outside \(P\). Until the next exterior vertex we visit at most \(m\) distinct vertices, all in one component of \(P\). Removing repetitions puts the two exterior vertices at distance at most \(m+1\). Join them by a free path of length at most \(p\). There are at most \(t\) such joins.

For the first assertion let \(\tau(x)=x\) for \(x\notin P\). For each component of \(P\) choose one neighbor outside \(P\). This is possible since the component is finite and its component in \(G\) is infinite. Let \(\tau(x)\) be this same neighbor for every \(x\) in the component. Then \(d_G(x,\tau(x))\le m\). If \(x,x'\) are neighbors and both lie in \(P\), their images agree. Otherwise one endpoint is fixed, so \(d_G(\tau(x),\tau(x'))\le m+1\). Let \(Q\), \(U\) and \(U'\) be as in (34). By (33), applied to the sets of all \(x\in Q\) with \(\tau(x)\in U\) and with \(\tau(x)\in U'\), there are infinitely many edges \(\{x,x'\}\) with \(\tau(x)\in U\) and \(\tau(x')\in U'\). For each of them a free path with at most \(p\) edges leads from \(\tau(x)\) to \(\tau(x')\), and it contains a free pair \((v,w)\) with \(v\in U\) and \(w\in U'\). Since \(d_G(x,v)\leq m+p\), we get infinitely many different pairs in this way.

**Lemma 16 (repairing a flow).** Let \(P\) and \(f\) be as above, and let (34) hold. Suppose that there is a number \(\lambda'>k\) with \(C|\partial U|-2C\,e(U,P)\geq\lambda'|U|\) for all finite \(U\subseteq\Gamma\setminus P\). Suppose also that \(\mathrm{div}f(v)\neq k\) only for finitely many \(v\), all of them outside \(P\), and that the sum of the numbers \(k-\mathrm{div}f(v)\) is \(0\) over every component of \(G\). Then there is a flow \(f'\in\mathcal D_C\) that differs from \(f\) only at finitely many pairs, all of them pairs of points outside \(P\). For every such \(f'\) and any two points \(v,w\notin P\) of the same component of \(G\) there is a path from \(v\) to \(w\) that is free for \(f'\).

**Proof.** Put \(\beta(v)=k-\mathrm{div}f(v)\). For a nonempty finite set \(U\subseteq\Gamma\setminus P\), write \(c(U)\) for the sum of \(C-f(v,w)\) over pairs of neighbors with \(v\in U\) and \(w\notin U\cup P\). Write \(c'(U)\) for the same sum with \(f\) replaced by \(-f\). In the sum of the divergences over \(U\) the internal edges cancel. Each boundary edge leaving \(U\) contributes \(C\) after adding its unused capacity, except that an edge into \(P\) contributes at least \(-C\). Hence
\[
\sum_{v\in U}\mathrm{div}f(v)+c(U)\ge C|\partial U|-2C\,e(U,P)\ge \lambda'|U|>k|U|.
\]
Apply the same argument to \(-f\) with target \(-k\), using \(\lambda'>-k\). The two inequalities give
\[
c(U)>\sum_{v\in U}\beta(v),\qquad c'(U)>-\sum_{v\in U}\beta(v).
\tag{36}
\]
Fix \(v\in Q\setminus P\) in a component \(Q\). Let \(U\) consist of the points reachable from \(v\) by free paths and put \(U'=Q\setminus(P\cup U)\). No free pair leads from \(U\) to \(U'\). Suppose no point of \(U\) has negative defect. If \(U\) were finite then \(c(U)=0\) would contradict (36). Thus \(U\) is infinite and (34) makes \(U'\) finite. If \(U'\) were nonempty, then \(c'(U')=0\) and (36) would give strictly positive total defect on \(U'\). This contradicts the zero total on \(Q\), since the defect vanishes on the holes and is nonnegative on \(U\). Thus \(U'\) is empty and the defect vanishes on \(U\). All defect sums here have finite support.

Whenever \(\beta(v)>0\), the preceding argument therefore gives a free path to some \(w\) with \(\beta(w)<0\). Remove repetitions and change \(f\) by one along the path. The defect at \(v\) falls by one and the defect at \(w\) rises by one. Every hypothesis persists and the nonnegative integer \(\sum_x\max\{\beta(x),0\}\) decreases by one. When there is no positive defect, the zero total on each component forces every defect to vanish. This gives the required flow.

For any such repair \(f'\), condition (34) persists and every defect is zero. Applying the reachability argument to \(f'\) at each exterior \(v\) gives all the asserted free paths. \(\square\)

### 14.3. Maintaining short routes

We shall construct continuous equivariant maps \(\varphi_n\) from \(Z\) to the space of marked flows of stage \(n\) with the following property. Put \(m_n=\max\{1,|B_1|,\ldots,|B_n|\}\). Each component of the graph induced on the union of the holes has at most \(m_n\) vertices, since it lies in a single outer hole.

(M4) There is a number \(p_n\) such that for every \(z\in Z\) the following holds for the flow in \(\varphi_n(z)\) and the union \(P\) of its holes. If \(v,w\notin P\) and \(d_G(v,w)\leq m_n+1\), then there is a free path with at most \(p_n\) edges from \(v\) to \(w\).

For \(n=0\) there are no marks, and \(\varphi_0\) is the map that we have constructed. All pairs are free, because \(|\varphi_0(z)|<C\). So we can take \(p_0=2\).

Condition (M4) is required only on the image of \(\varphi_n\). When Section 12.3 calls for a new shape, choose its witness among all marked flows of stage \(n-1\). We need no short routes in this witness. Apply Section 12.2 and choose \(L_n\) and a provisional \(R_n\) satisfying (30). Only \(R_n\) may have to be increased later.

**One insertion.** Let \((f,M_1,\ldots,M_{n-1})=\varphi_{n-1}(z)\) with \(z\in Z\). We insert the new shape at \(1\). Each step updates the list of outer marks. Delete the conflicting old outer marks with all their descendants first. Then add the new outer mark \((v,j)\) together with the marks \((vg',j')\) for \((g',j')\in\Lambda_j\). Equivalently, recover the complete set of marks from the updated outer list and its prescribed inner lists after each step.

For the first step delete all old outer marks \((g,j)\) with \(j<n\) and \(d(gB_j,B_n)\leq L_j\), and then insert \((1,n)\). Next go through \(j=n-1,n-2,\ldots,1\). As long as there is a point \(v\in\Gamma\) at distance greater than \(R_j\) from the center of every present mark of scale \(j\), choose such a point. Delete all outer marks \((g,i)\) with \(i<j\) and \(d(gB_i,vB_j)\leq L_i\), and then insert \((v,j)\). Always delete before inserting.

(37) *After every step (M2) holds.* It is enough to consider outer marks. For let two marks lie inside two different outer marks or be equal to them. Then the distance of their holes is at least the distance of the outer holes, and the numbers \(L_i\) do not decrease with \(i\). Two marks inside the same outer mark \((g,j)\) satisfy (M2), because they are translates of marks of the witness used to construct \(B_j\). Now suppose that \((v,j)\) is added, and let \((g,l)\) be another outer mark that is present after this step. If \(l<j\), then \(d(gB_l,vB_j)>L_l\), because the other ones have been removed. Let \(l=j\) and \(d(gB_j,vB_j)\leq L_j\). Then \(d(v,g)\leq L_j+2D_j\leq R_j\) by (30). Let \(l>j\) and \(d(vB_j,gB_l)\leq L_j\). Then \(d(v,gB_l)\leq T_j\), and by (31), applied to \(B_l\), there is a mark \((gg',j)\) inside \((g,l)\) with \(d(v,gg')\leq R_j\). Both contradict the choice of \(v\).

We bound the region in which these choices are made. Put
\[
W=\max_{1\le i\le n}(L_i+R_i+D_i)
\]
using the provisional radius. Centers of conflicting outer marks are at distance at most \(3W\), and every descendant center lies within \(W\) of the outer center. Thus after inserting at \(1\), the outer list has changed only within \(3W\) of \(1\). Suppose that at the start of scale \(j\) all changes of the outer list lie within distance \(r\) of \(1\). Every point \(v\) still needing a mark of scale \(j\) has lost one within \(R_j\) of it, by (M3) for the old configuration. Hence \(d(1,v)\le r+W+R_j\). Visit this finite ball in a fixed order, inserting at \(v\) if it still needs a mark. At this scale only smaller outer marks are deleted, so coverage at scale \(j\) can only increase. Now all changes of the outer list lie within \(r+4W+R_j\) of \(1\). Descending induction gives a uniform finite bound and proves (M3) for \(j<n\). Each decision is clopen since the possible conflicts and the marks that can cover any one site are tested in finite balls.

Let \(P'\) be the union of the holes that we have now. Let \(f_1\) be the flow with \(f_1(v,w)=f_j^\circ(g^{-1}v,g^{-1}w)\) if \(v\) or \(w\) belongs to the hole \(gB_j\) of any outer mark \((g,j)\) now present, and with \(f_1(v,w)=f(v,w)\) for all other pairs. This is well defined, because outer holes are not adjacent. The flow \(f_1\) satisfies \(|f_1|\leq C\) and (M1), with divergence \(k\) at all points of \(P'\). Unchanged outer holes already had their prescribed values, so \(f_1\) differs from \(f\) only at finitely many pairs. The changes on the two orientations of each edge cancel in the sum of \(k-\mathrm{div}f_1\) over each component of \(G\), so that sum is \(0\). By (M4) for \(n-1\) and (35), condition (34) holds for \(f\) and the union of the old holes, and hence for \(f_1\) and \(P'\). The estimate after (M3) uses only separation and goodness of the outer holes, so it applies to \(P'\) with \(\lambda'_n>k\). Thus by Lemma 16 there is a flow \(f'\in\mathcal D_C\) that differs from \(f_1\) only at finitely many pairs of points outside \(P'\).

For each input choose one such correction \(\theta=f'-f_1\). The same correction works on a clopen neighborhood. Indeed, all possible defects of \(f_1\) lie in a fixed finite set. Require the same defects there, the same values of \(f_1\) on the support of \(\theta\), and that the endpoints of these pairs stay outside \(P'\). These are clopen tests on finitely many old marks and flow values. Take a finite subcover of \(Z\), order it and use the correction of the first member containing the input. The resulting \(f'\) depends continuously on the input. Record at each site its outer marks, the indicator of membership in the union of the holes, and its outgoing flow values. The changed outer centers lie in a fixed finite ball. Each changed hole lies within \(W\) of one of these centers. The corrections chosen above have a common finite support bound, since there are only finitely many of them. We have proved the following.

(38) *The insertion at \(1\) gives a continuous function of \(z\) whose site data agree with the original data outside a fixed ball of radius \(\rho\) about \(1\).*

By Lemma 16 any two points \(v,w\notin P'\) of the same component can be joined by a free path for \(f'\). By compactness for given \(v\) and \(w\) there is a bound for the least number of edges of such a path that does not depend on \(z\). Indeed the condition that both endpoints lie outside \(P'\) is clopen on \(Z\). The validity of each fixed path is also clopen, by the finite tests above. A finite subcover of the compact set of inputs with these endpoints gives the bound.

### 14.4. Simultaneous insertions

**Many insertions.** Let \(A(z,v)\) be the original data at \(v\) and \(B(z,v)\) the data after insertion at \(1\). To insert at \(g\), use \(B(g^{-1}z,g^{-1}v)\). By (38) and equivariance of \(A\) this agrees with \(A(z,v)\) for \(d(g,v)>\rho\). For a set \(N\subseteq\Gamma\) with pairwise distances greater than \(s\ge 2\rho\), copy these data simultaneously. If \(d(g,v)\le\rho\) for some \(g\in N\), use \(B(g^{-1}z,g^{-1}v)\) at \(v\). Otherwise use \(A(z,v)\). At most one center qualifies. We will choose \(N\) so that every point lies within \(s\) of a center.

First require \(s\ge 2\rho+6W\). Every ball of radius \(3W\) meets the changes from at most one insertion. In that ball the site data agree with the original ones or with the result of one insertion. This checks the divergence and the flow prescription on each outer hole, since a hole and its incident edges lie within \(D_i+1\) of its center at scale \(i\). It also checks separation, since conflicting centers have distance at most \(3W\). Recovering the inner lists therefore gives (M1) and (M2). To check (M3) at \(v\) for \(j<n\), we need only the outer centers within \(R_j+W\) of \(v\), since every mark lies within \(W\) of its outer center. Thus this condition too follows from the old configuration or a single insertion. For \(j=n\) take \(R_n\ge s\) and use the covering property of \(N\). This increase affects neither the separation tests nor the earlier radii.

For (M4) let \(t=m_n+1\) and \(p=p_{n-1}t\). By (M4) for \(n-1\) and (35), for \(\varphi_{n-1}(z)\) there is a free path with at most \(p\) edges between any two points outside of the holes whose distance in \(G\) is at most \(t\). By the compactness argument following (38) there is a common bound \(p'\) for the length of a free path after the insertion at \(1\) between any two points outside the resulting holes, in the same component of \(G\) and in the \(d\)-ball of radius \(\rho+p+2t\) about \(1\). Only finitely many pairs occur in this ball.

Require also \(s>2\rho+p+p'+2t\), and let \(v\) and \(w\) be points outside of the holes of the final result with \(d_G(v,w)\leq t\). If \(d(v,g)>\rho+p+t\) for all \(g\in N\), then nothing has been changed at the points whose distance from \(v\) is at most \(p+t\), and the old free path from \(v\) to \(w\) is still free. If \(d(v,g)\leq\rho+p+t\) for some \(g\in N\), then \(d(w,g)\le\rho+p+2t\) because \(d\le d_G\). Neither endpoint lies in the region changed by any other insertion. Both are therefore outside the holes after the insertion at \(g\) alone. Translating the bound at \(1\), we get a free path from \(v\) to \(w\) with at most \(p'\) edges. Its points have a distance of at most \(\rho+p+t+p'\) from \(g\). The insertions at the other elements of \(N\) do not change anything there. So this path is free in the final result, too. Hence (M4) holds with \(p_n=\max\{p,p'\}\).

Fix \(s\) satisfying both inequalities and use the enlarged \(R_n\) in \(w_n,q_n\) for future scales. By Lemma 12, applied to \(Z\) and to the set of all \(g\neq1\) with \(d(1,g)\leq s\), there is a continuous equivariant choice of sets \(N=N_z\), \(z\in Z\), with the required properties. Let \(\varphi_n(z)\) be the result of the insertions at the points of \(N_z\) into \(\varphi_{n-1}(z)\). For a fixed \(v\), only the finitely many \(g\) in its \(\rho\)-ball can supply its new data. Membership of each such \(g\) in \(N_z\) is clopen. Each candidate value is continuous in \(z\) by (38), as is the original value. Thus the resulting data vary continuously. Translating \(z,v\) and the centers together translates the output, since \((hg)^{-1}hz=g^{-1}z\) and \((hg)^{-1}hv=g^{-1}v\). Recovering the inner lists uses only finitely many possible outer centers at each site and commutes with translations. This gives the continuous equivariant map \(\varphi_n\).

Let \(\psi_n(z)\) denote the flow part of \(\varphi_n(z)\). The map \(z\mapsto(\psi_n(z),z)\) is continuous and equivariant into \(\mathcal A_n\times Z\). Hence any constant equation there holds on \(Z\), which has period \(k\) by Section 14.1. The limit of Section 12 is therefore minimal and both it and its product with \(Z\) have period \(k\). This proves the proposition under the one-end hypothesis.

## 15. The classification for a prescribed group

**Period one.** The equation for one persists on every closed invariant subset and on every product. By [Paper 1, Cor. 8.2](../prescribed-coverage/offlinepaper.html#8-2-the-clopen-tarski-alternative), applied to left translation as in Section 4.2, there are a finite partition \((P_i)_{i\in I}\) of \(\Gamma\), motions \(g_i\in\Gamma\) and labels \(t_i\in\{1,2\}\) such that for each \(t\) the sets \(g_iP_i\) with \(t_i=t\) partition \(\Gamma\). For \(x\in\Gamma\) record at \(v\) the vector of bits \(\bigl(1_{P_i}(v^{-1}x)\bigr)_{i\in I}\). This gives an equivariant map into the shift with alphabet \(\{0,1\}^I\). In the closure \(K\) of the image let \(Q_i\) be the clopen set where the \(i\)-th bit at \(1\) is one. The \(Q_i\) partition \(K\), and for each label \(t\) the sets \(g_iQ_i\) with \(t_i=t\) partition \(K\). Indeed these finite clopen conditions hold on the dense image. Hence
\[
\sum_i1_{Q_i}=1,\qquad \sum_i1_{g_iQ_i}=\sum_{t=1}^2\sum_{i:t_i=t}1_{g_iQ_i}=2.
\]
Moving \(Q_i\) by \(g_i\) to copy \(t_i\) therefore gives \(K\approx 2K\). By Theorem A(b) the period of \(K\) divides \(2-1=1\). Take a nonempty minimal closed invariant subset as \(B\). It exists by Zorn's lemma, since compactness gives nonempty intersection for every descending chain of nonempty closed invariant sets. For \(Z\) use the free Cantor action of Lemma 4 with \(R=\mathbb Q\). The inclusion \(B\to K\) and the projection \(B\times Z\to B\) pull back the equation for one.

If \(\Gamma\) has a free subgroup on \(d_1,d_2\), we can again use just one bit per positive generator. Take the fixed forest on the left cosets and a minimal closed invariant subset of its space of choices of ends. At \(v\) write \(a_v\) for the first letter on the ray to the chosen end, so the ray begins at \(v\) with the step to \(va_v\). Record the bits
\[
p_i(v)=1-1_{\{a_v=d_i\}},\qquad i=1,2.
\]
The ray from \(vd_i^{-1}\) starts with \(d_i\) exactly when the ray from \(v\) does not start with \(d_i^{-1}\). Thus \(p_i(v)-p_i(vd_i^{-1})\) is zero if \(a_v=d_i^{\pm1}\) and one otherwise. Summing over \(i\) gives divergence one, as in (8). The map to the two bits at each vertex is continuous and equivariant, so its image is a minimal subshift. By (27) it has period one, also after taking the product with \(Z\).

### 15.1. Why the two subgroup cases suffice

We prove that a finitely generated nonamenable group \(H\) which fails (33) contains a free subgroup of rank two. Choose a finite symmetric generating set \(S\) with \(|SF|\ge4|F|\) and \(|FS|\ge4|F|\) for all finite \(F\subseteq H\), as in Section 14.1, adding generators if needed. Call a subset \(A\) of \(H\) with finite edge boundary a *cut*, and write \(D_A\) for the finite set of endpoints of its boundary edges. For a fixed \(t\in H\), membership in \(A\) agrees at \(x\) and \(xt\) except for finitely many \(x\). Indeed a word for \(t\) must cross the boundary at one of its finitely many steps if membership changes. Thus the cuts are independent of the finite generating set.

Call an infinite cut a *region*. Every region \(A\) contains a translate \(xT\) of any given finite set \(T\), since all but finitely many \(x\in A\) work. Also any finite set \(F\) satisfies \(FS\subseteq F\cup D_F\), so \(|F|\le|D_F|\).

**Four disjoint regions.** By failure of (33) some cut \(B\) and its complement \(B^c\) are both infinite. Every region \(A\) splits into two regions. Choose finite subsets of \(B\) and \(B^c\), each with more than \(|D_A|+|D_B|\) points, and translate them together into \(A\) by some \(x\). Then \(A\cap xB\) and \(A\cap xB^c\) have boundary endpoints in \(D_A\cup xD_B\). Each contains more points than it has boundary endpoints, so both are infinite. Splitting \(B\) and \(B^c\) gives four disjoint regions.

**Translating a complement.** For cuts \(A,B\) we claim that, apart from finitely many \(x\),
\[
x\in B,\quad x^{-1}\in A \quad\Longrightarrow\quad xA^c\subseteq B.
\]
Under these hypotheses we can assume \(xD_A\subseteq B\) and \(x^{-1}D_B\subseteq A\), by the finite exceptions just proved. If \(y\notin A\) and \(xy\notin B\), then \(y\notin D_A\) and \(xy\notin D_B\). Thus for every neighbor \(u\) of \(y\) we have \(u\notin A\) and \(xu\notin B\). By connectedness this holds throughout \(H\). This contradicts \(x^{-1}\in A\).

We next show that for every region \(A\) some \(z\) satisfies \(zA^c\subseteq A\). Otherwise the claim with \(B=A\) gives \(x^{-1}\notin A\) for all but finitely many \(x\in A\). Applying the claim to \(A^c,A\), choose such an \(x\) with \(xA\subseteq A\). All positive powers of \(x\) belong to \(A\), so \(x\) has infinite order since \(x^{-1}\notin A\). For every \(g\in A\), the elements \(x^ng^{-1}\) lie in \(A\) for all large \(n\), by the finite exceptions for right multiplication. Since these elements are distinct, they eventually avoid the finite exceptional set for inversion in \(A\). Their inverses \(gx^{-n}\) therefore lie outside \(A\) for all large \(n\). Just before its first exit the sequence \(g,gx^{-1},gx^{-2},\ldots\) visits
\[
D=\{u\in A:ux^{-1}\notin A\},
\]
a finite set. Consequently \(A\subseteq D\{1,x,x^2,\ldots\}\).

Expansion rules this out. Put \(r=2|D|\), choose \(zS^r\subseteq A\), and let \(I_m=\{1,x,\ldots,x^{m-1}\}\). For some \(m\ge1\) we have \(zS^r\subseteq D I_m\), whence
\[
4^r m\le |zS^r I_m|\le |D I_{2m}|\le2|D|m,
\]
a contradiction.

For any two regions \(A,B\), apply the claim to both \(A,B\) and \(A^c,B\). For all but finitely many \(x\in B\) we get either \(xA^c\subseteq B\) or \(xA\subseteq B\). In the latter case \(xzA^c\subseteq B\) by the preceding argument.

**Ping-pong.** Name the four disjoint regions \(X_1,X_2,Y_1,Y_2\). Choose \(g_i\) with \(g_iY_i^c\subseteq X_i\), so \(g_i^{-1}X_i^c\subseteq Y_i\). Assign \(X_i\) to \(g_i\) and \(Y_i\) to \(g_i^{-1}\). Each letter sends the three regions other than the one assigned to its inverse into its own region. For a nonempty reduced word choose a starting region different from the one excluded by its last letter and from the one assigned to its first. Reading from right to left, the word sends this region into the region of its first letter, disjoint from the starting one. It cannot represent \(1\).

Hence if \(\Gamma\) has no free subgroup of rank two, every finitely generated nonamenable subgroup has one end. Section 14 then applies. In the other case Section 13 applies for \(k\ge2\), and we have proved the assertion for \(k=1\) in both cases. This completes the proof of Proposition 15. \(\square\)

**Proof of Theorem D.** For finite \(k\) take \(B,Z\) from Proposition 15. For infinite period take a point as \(B\) and the free space of Lemma 4 with a rational charge as \(Z\), using Theorem A(a). In either case Proposition 13 gives a free minimal Cantor action of the required period, with the option of topological amenability when \(\Gamma\) is exact. \(\square\)

### 15.2. What the period measures

For a concrete torsion example, let \(\Gamma=F_2\times\bigoplus_{j\ge1}\mathbb Z/2\mathbb Z\). It contains a free subgroup, and every free action of this group has a free involution. Section 13 with \(k=2\) and Proposition 13 give a free minimal Cantor action on which the constant two is a sum of differences and the constant one is not. By Proposition 5 no free Cantor action of this group admits a normalized charge modulo two. The common steps of Section 13.4 prove divisibility without such a charge.

For every countable exact nonamenable group, (1) realizes congruence modulo each positive integer and equality itself. One can do this within a single Borel isomorphism class by Theorem B, or with every orbit dense by Theorem D. For a general countable nonamenable group the same period statements hold. A finite period alone leaves the threshold to be determined, as Figure 1 illustrates.

## References

**[AE14]** Pere Ara and Ruy Exel, [*Dynamical systems associated to separated graphs, graph algebras, and paradoxical decompositions*](https://doi.org/10.1016/j.aim.2013.11.009), Advances in Mathematics **252** (2014), 748-804. Cited by the numbering of arXiv:1210.6931v2.

**[BO08]** Nathanial P. Brown and Narutaka Ozawa, [*\(C^\ast\)-Algebras and Finite-Dimensional Approximations*](https://doi.org/10.1090/gsm/088), Graduate Studies in Mathematics **88**, American Mathematical Society, Providence, RI, 2008.

**[BP26]** Paolo Boldrini and Akshara Prasad, [*Topologically free minimal actions without dynamical comparison*](https://arxiv.org/abs/2607.01896), arXiv:2607.01896v2 (2026).

**[EM06]** Heath Emerson and Ralf Meyer, [*Euler characteristics and Gysin sequences for group actions on boundaries*](https://doi.org/10.1007/s00208-005-0747-y), Mathematische Annalen **334** (2006), no. 4, 853-904. Cited by the numbering of arXiv:math/0505050v1.

**[ES16]** George A. Elliott and Adam Sierakowski, [*K-theory of certain purely infinite crossed products*](https://doi.org/10.1016/j.jmaa.2016.05.001), Journal of Mathematical Analysis and Applications **443** (2016), no. 1, 409-430. Cited by the numbering of arXiv:1110.6614v1.

**[ES26]** Samuel Evington and Philipp Sibbel, [*\(C^\ast\)-diagonals with Cantor spectrum in Cuntz algebras*](https://doi.org/10.1016/j.jfa.2026.111418), Journal of Functional Analysis **290** (2026), no. 12, article 111418. Cited by the numbering of arXiv:2506.22163.

**[Ele21]** Gábor Elek, [*Free minimal actions of countable groups with invariant probability measures*](https://doi.org/10.1017/etds.2020.11), Ergodic Theory and Dynamical Systems **41** (2021), no. 5, 1369-1389. Cited by the numbering of arXiv:1805.11149.

**[LMW26]** Chunlin Liu, Xin Ma and Jianchao Wu, [*Groupoid strict comparison for ample groupoids: fiberwise supramenability and topological amenability*](https://arxiv.org/abs/2610.08511), arXiv:2610.08511 (2026).

**[Mat15]** Hiroki Matui, [*Topological full groups of one-sided shifts of finite type*](https://doi.org/10.1515/crelle-2013-0041), Journal für die reine und angewandte Mathematik **705** (2015), 35-84. Cited by the numbering of arXiv:1210.5800v3.

**[Mel25]** Julien Melleray, [*Clopen type semigroups of actions on 0-dimensional compact spaces*](https://doi.org/10.4171/GGD/844), Groups, Geometry, and Dynamics **19** (2025), no. 3, 957-987.

**[RS12]** Mikael Rørdam and Adam Sierakowski, [*Purely infinite \(C^\ast\)-algebras arising from crossed products*](https://doi.org/10.1017/S0143385710000829), Ergodic Theory and Dynamical Systems **32** (2012), no. 1, 273-293. Cited by the numbering of arXiv:1006.1304.

**[Suz17b]** Yuhei Suzuki, [*Construction of minimal skew products of amenable minimal dynamical systems*](https://doi.org/10.4171/GGD/388), Groups, Geometry, and Dynamics **11** (2017), no. 1, 75-94. Cited by the numbering of arXiv:1503.01317v3.

**[Suz17c]** Yuhei Suzuki, [*Amenable minimal Cantor systems of free groups arising from diagonal actions*](https://doi.org/10.1515/crelle-2014-0071), Journal für die reine und angewandte Mathematik **722** (2017), 183-214. Cited by the numbering of arXiv:1312.7098v4.

**[TW16]** Grzegorz Tomkowicz and Stan Wagon, [*The Banach-Tarski Paradox*](https://doi.org/10.1017/CBO9781107337145), second edition, Encyclopedia of Mathematics and its Applications **163**, Cambridge University Press, 2016.

**[Weh05]** Friedrich Wehrung, [*Embedding simple commutative monoids into simple refinement monoids*](https://arxiv.org/abs/math/0503155), arXiv:math/0503155v1 (2005).
