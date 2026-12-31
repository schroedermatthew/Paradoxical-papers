The goal is truth, not credit.

# Free Minimal Cantor Models of a Single Borel Action

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

For every countable nonamenable group we construct one free Borel action with a minimal Cantor topology for each positive integer and for infinity. The integer is the order of the constant one in the group of continuous integer coinvariants. For an exact group we can make all the actions topologically amenable. Then the integer determines exactly which finite numbers of copies of the space are clopen equidecomposable.

All the topologies agree on a common invariant dense \(G_\delta\). We also prescribe how the models fit together. Retaining any set of rows of integer flows gives a model whose period is the greatest common divisor of the row indices. Over a common factor the only continuous equivariant maps between the models are the projections that forget rows. This gives continuum many different extensions even at period one.

## 1. Three copies from two rows of data

Suppose a Cantor space admits a clopen rearrangement into seven copies of itself. Suppose it also admits one into eleven. Can we make three copies? The first operation gains six and the second gains ten. Starting with one copy, apply the first operation twice to reach thirteen. Run the second operation backwards on eleven of them. The answer is yes.

Now ask whether the information needed for the two operations can be separated. Can we forget the first operation and lose the ability to make three copies? Can we do the same with the second? Can we forget both and lose *every* change of count? For any countable exact nonamenable group we will do all three while keeping the group action unchanged up to a Borel isomorphism defined at every point.

![A diamond of four models obtained by retaining both flow rows, either row or neither.](figures/diamond.png)
*Figure 1. Solid arrows forget one row. The dashed arrow forgets both. For an exact group only the top space can be rearranged into three copies. Each pair of spaces is Borel isomorphic over the same factor.*

### 1.1. What is fixed

A **Borel model** of an action on a standard Borel space \(W\) will mean here a compact metrizable space \(X\) with a continuous action and an equivariant Borel bijection \(W\to X\) with Borel inverse. Pulling the topology back gives the original Borel sets on \(W\). An action is **free** if only the identity fixes a point and **minimal** if every orbit is dense. A Cantor space is a nonempty compact metrizable zero-dimensional space without isolated points. Throughout, our compact spaces are metrizable and zero-dimensional unless otherwise specified. All actions are on the left. A set is clopen if it is both open and closed.

Let a countable group \(\Gamma\) act by homeomorphisms on a nonempty compact metrizable zero-dimensional space \(X\), and let \(iX=X\times\{1,\ldots,i\}\) for \(i\geq1\). We write \(iX\approx jX\) if \(iX\) can be cut into finitely many clopen pieces from which one can make \(jX\) by moving each piece with an element of \(\Gamma\) and placing it in one of the \(j\) copies. So there are clopen sets \(P_1,\ldots,P_N\subseteq X\), elements \(g_l\in\Gamma\) and numbers \(a_l\) and \(b_l\) such that
\[
iX=\bigsqcup_{l=1}^NP_l\times\{a_l\},\qquad jX=\bigsqcup_{l=1}^Ng_lP_l\times\{b_l\}.
\]

Let \(C(X,\mathbb Z)\) be the group of all continuous functions \(X\to\mathbb Z\). The **period** of the action is the least integer \(k\geq1\) for which the constant function \(k\) is a finite sum of functions \(f-f\circ g\) with \(f\in C(X,\mathbb Z)\) and \(g\in\Gamma\). If there is no such integer, the period is \(\infty\). We say that \(\infty\) divides \(0\) but no other integer.

An action of \(\Gamma\) by homeomorphisms on a compact metrizable space \(X\), zero-dimensional or not, is **topologically amenable** if for every finite \(F\subseteq\Gamma\) and every \(\varepsilon>0\) there is a map \(x\mapsto a_x\) from \(X\) to the set of all probabilities on \(\Gamma\) that is continuous for the norm of \(\ell^1(\Gamma)\) and satisfies \(\|a_{gx}-ga_x\|_1<\varepsilon\) for all \(g\in F\) and \(x\in X\). Here \((ga)(\gamma)=a(g^{-1}\gamma)\). A countable group is **exact** if it has such an action on some nonempty compact metrizable space. See [BO08, Chapter 5] and [RS12, Lemma 6.5].

Let \(D_X\) denote the subgroup of these **sums of differences**. In the group of coinvariants
\[
 C(X,\mathbb Z)_\Gamma=C(X,\mathbb Z)/D_X
\]
write \([f]\) for the class of \(f\). The period is precisely the order of \([1]\). A continuous equivariant map \(W\to X\) pulls any equation for a constant back to \(W\), since \(f\circ g\) pulls back to the translate by \(g\) of the pulled-back function.

Here is the relation to counting copies, from [P5, Theorem A]. If \(iX\approx jX\), then the period divides \(j-i\). For finite period the converse holds once both counts reach a threshold. If the action is topologically amenable and there is no invariant Borel probability, the threshold can be taken to be one. The proof in [P5, §2.3] gives the comparison for whole copies. For a general comparison theorem see Liu, Ma and Wu [LMW26, Theorem B].

**Theorem A (simultaneous minimal models).** For every countable nonamenable group \(\Gamma\) there is one free Borel action with free minimal Cantor models of all periods
\[
1,2,3,\ldots,\infty .
\]
None admits an invariant Borel probability. The topologies on the underlying Borel space can be chosen to agree on a single invariant subset which is a dense \(G_\delta\) in each topology.

If \(\Gamma\) is exact, we can require topological amenability in all the models. In the chosen model of period \(d\), for all positive \(i,j\), we then have
\[
iX\approx jX\quad\Longleftrightarrow\quad d\mid j-i.
\]

For an amenable group every nonempty compact metrizable action admits an invariant probability [P5]. Integration annihilates all sums of differences and takes \(1\) to \(1\), so only infinite period is possible. For a nonexact group we make no assertion that the threshold is one.

### 1.2. What forgetting a coordinate does

Write \(\mathbb N_+=\{1,2,\ldots\}\). For \(J\subseteq\mathbb N_+\) put \(d(J)=\gcd J\), with \(d(\varnothing)=\infty\). Equivalently the subgroup of \(\mathbb Z\) generated by \(J\) is \(d(J)\mathbb Z\), with \(\infty\mathbb Z=\{0\}\). In particular the gcd of an infinite nonempty set is already the gcd of a finite subset.

The models will be arrays. A row of index \(k\) consists of integer values on edges of a graph. The divergence equations of the row will force \([k]=0\). Whether additional integers vanish is the main issue in the proof.

A **factor map** is a continuous equivariant surjection. Given factor maps \(\pi_I:X_I\to R\) and \(\pi_J:X_J\to R\), a map \(T:X_I\to X_J\) is **over \(R\)** if \(\pi_J T=\pi_I\).

**Theorem B (one model for each set of rows).** Let \(\Gamma\) be as in Theorem A. There are free minimal Cantor actions on \(R\) and on \(X_J\) for every \(J\subseteq\mathbb N_+\), with factor maps \(\pi_J:X_J\to R\), having the following properties.

(a) The period of \(X_J\) is \(d(J)\). No space admits an invariant Borel probability. If \(\Gamma\) is exact, all these actions can be made topologically amenable.

(b) The \(X_J\) are equivariantly Borel isomorphic over \(R\). There is one invariant dense \(G_\delta\) set \(D\subseteq R\) over which every \(\pi_J\) has singleton fibers and restricts to a homeomorphism onto \(D\).

(c) A continuous map \(X_I\to X_J\) over \(R\) exists exactly when \(J\subseteq I\). In that case it is unique, automatically equivariant and given by forgetting \(I\setminus J\).

(d) The two projections identify \(X_{I\cup J}\) with the fiber product
\[
X_I\times_{X_{I\cap J}}X_J.
\]
In other words, two points can be put together in exactly one way if they agree after both are projected to the coordinates they share.

**Why A follows.** Use \(W=X_\varnothing\) with its Borel sets and transport the topologies of the singleton models to \(W\) by (b). The empty model gives infinite period. The set \(\pi_\varnothing^{-1}(D)\) is invariant, nonempty and \(G_\delta\) in each topology. It is dense by minimality. All isomorphisms over \(R\) identify this set with \(D\) in exactly the same way. Thus the induced topologies coincide. The copy statement follows from [P5, Theorem A].

Even at period one the sets containing \(1\) give continuum many pairwise nonisomorphic extensions of \(R\). The qualification “over \(R\)” matters. We do not classify maps that can change the factor coordinate.

### 1.3. Where the difficulty lies

The separate realization results [P5, Theorems B and D] allow either a fixed Borel action or minimality in every model. Passing to a minimal closed subsystem of each model separately can destroy the Borel identifications. Even the period can decrease, since restriction preserves old equations and may introduce new ones.

**What is fixed in a measured model?** For a countably infinite group, Weiss [Wei12] obtains a topologically free minimal Cantor action that models every free probability-preserving action by varying the invariant probability on the Cantor space. Here topological freeness means that each nonidentity element has fixed set with empty interior. We use the formulation in [Ele21, p. 1 of the preprint]. Elek [Ele21, Theorem 2] makes the target action free. For each free Borel action with invariant probability \(\mu\), the equivariant Borel embedding is defined on an invariant Borel set of \(\mu\)-measure one. Zucker [Zuc19, Theorem 3] obtains a continuum of such free minimal models whose product is minimal. Hartman and Zimhoni [HZ26] treat essentially free nonsingular actions.

In Theorem B we choose one Borel action with **no** invariant probability. We change its topology and require equivariant Borel bijections on *every* orbit, including orbits outside the common dense set of unique lifts. For example, the model with both rows in Figure 1 and the model with neither row are Borel isomorphic on their entire spaces. The projection that forgets the two rows loses information, as we show in Section 7.5. Section 7.3 explains how to preserve the information needed to invert the map.

For a different use of singleton fibers, Cortez and Gómez [CG24] construct almost one-to-one extensions over minimal equicontinuous systems with a free orbit for residually finite groups, with control of invariant probabilities. Our common factor has no invariant probability. The invariant we vary is the order of the unit in the group associated to clopen equidecomposition. For the clopen type semigroup see Melleray [Mel25, §2.2].

We first construct a minimal base \(B\) on which no nonzero constant is a sum of differences. Over it we record marks specifying larger and larger finite patterns. The marks and \(B\) together form \(R\). We then add binary sequences at the vertices and rows of bounded integer flows. Each marked pattern must recur in every orbit. The vertices left unmarked give us the freedom to change one flow without changing any of the others.

There are two different existence problems. A Borel rule for completing a flow is enough to identify Borel actions. To rule out extra *continuous* equations we need continuous tests at every finite stage. Sections 3–7 build the spaces and the Borel rule. Section 8 reduces the period calculation to finite tests. Sections 9 and 10 supply those tests by different arguments depending on the subgroup available in \(\Gamma\).

One can read the two halves of the proof separately. For the Borel argument, first grant the properties (i)–(iii) at the start of Section 3 and go directly to Section 4. For the obstruction to a smaller period, start at Section 8. In Case I the test space carries a flow whose values can be corrected along short paths. In Case II the test space carries choices of ends of trees. Both arguments must work with a finite list of prescribed patterns already in place.

The accompanying Lean formalization proves Theorems A and B, including both finite tests. The proofs here and in Lean follow the same arguments. Lean checks the formal proofs and does not read the text. The proof guide matches the numbered statements to their formal versions.

## 2. Passing equations between spaces

We use three facts about continuous integer functions. They will explain why the tests for the lower bound have to be continuous.

### 2.1. Finite observations

Every continuous integer function on a compact space has finite range and clopen level sets. On a closed subspace of a product of finite alphabets, cover each level set by relative cylinders on which the function is constant. Compactness gives a finite subcover. Taking all the coordinates used on all the levels gives one finite test. To extend the function to the whole product, give each pattern on the test its common value if it occurs on the subspace, and zero otherwise.

A continuous integer function on a closed subset of any compact zero-dimensional space extends too. Cover the space by clopen sets each meeting at most one level set. This is possible because the levels are closed and finite in number. Refine a finite subcover to a clopen partition. Give each part meeting a level the value of that level. The other parts can be assigned arbitrary integer values.

(1) *Let \(Y_0\supseteq Y_1\supseteq\cdots\) be nonempty closed invariant subsets of a compact zero-dimensional space on which \(\Gamma\) acts, and let \(Y=\bigcap_nY_n\). If a constant \(m\) is a sum of differences on \(Y\), then it is one on \(Y_n\) for some \(n\). If \(\pi\) is a continuous equivariant map from \(Y_0\) to another compact zero-dimensional space with an action, then \(\pi(Y)=\bigcap_n\pi(Y_n)\), and so the same holds for \(\pi(Y)\) and the sets \(\pi(Y_n)\).*

In fact the periods of the \(Y_n\) eventually equal the period of \(Y\). Every equation on \(Y_n\) restricts to \(Y\), so the period of \(Y\) divides that of \(Y_n\). This settles the case of infinite period. For finite period \(d\), write \(d=\sum_i(f_i-f_i\circ g_i)\) on \(Y\). Extend the finitely many \(f_i\) to the ambient space. The points of \(Y_n\) where this equation fails for the extensions form decreasing compact sets with empty intersection. One of them must be empty, so the period of every sufficiently late stage divides \(d\). The periods therefore agree. Since the constants that are sums of differences form the subgroup generated by the finite period, the assertion follows for every \(m\).

For the second assertion let \(\zeta\in\bigcap_n\pi(Y_n)\). The sets \(Y_n\cap\pi^{-1}(\zeta)\) are compact, nonempty and decreasing. So they have a common point. It belongs to \(Y\), and hence \(\zeta\in\pi(Y)\). The other inclusion is clear. The sets \(\pi(Y_n)\) are closed, invariant and decreasing, so the first assertion applies to them.

This argument works for any clopen condition on fixed extensions. We will use it once for an implication between values at neighboring vertices.

### 2.2. Taking out a factor with a charge

An **integer charge** \(\nu\) on a compact action \(K\) is an invariant finitely additive integer function on the clopen sets, of total value one. Negative values are allowed. For \(h\in C(K,\mathbb Z)\), set
\[
\nu(h)=\sum_{r\in h(K)} r\,\nu(h^{-1}(r)).
\]
Taking a common refinement of the level sets shows additivity. Invariance gives \(\nu(h\circ g)=\nu(h)\). A rational charge works the same way, so applying it to an equation on \(K\) rules out any nonzero constant as a sum of differences.

For an integer charge we can also remove \(K\) from a product [P5, (7)]. Given \(f\in C(Z\times K,\mathbb Z)\), put \(If(z)=\nu(f(z,\cdot))\). For fixed \(z\), the open set of pairs \((w,x)\) where \(f(w,x)=f(z,x)\) contains \(\{z\}\times K\). By compactness it contains \(U\times K\) for a neighborhood \(U\) of \(z\). Thus the entire slice, and hence \(If\), is locally constant in \(z\). This gives an additive map to \(C(Z,\mathbb Z)\) fixing functions of \(z\). By invariance \(I(f\circ g)=(If)\circ g\). Applying \(I\) to an equation for a constant on \(Z\times K\) gives the same equation on \(Z\) with each function replaced by its image.

Here are the existence results from the companion paper that we use. Countable products and coinduction preserve integer charges [P5, Lemma 3]. Every countably infinite group has a free compact action with a rational charge [P5, Lemma 4]. Every countable nonamenable group has a compact action with an integer charge and no invariant probability, and for exact groups we may take this action topologically amenable [P5, Proposition 6]. We do not require freeness in this last application.

### 2.3. Two choices of subgroup

From now on let \(\Gamma\) be countable and nonamenable. By [P5, §§14.1, 15.1] we may choose a subgroup \(H\leq\Gamma\) of one of the following kinds.

* **Case I.** There is a finitely generated nonamenable subgroup \(H\) of \(\Gamma\) with one end. We can then repair flows by finite changes as in Section 9.
* **Case II.** There is a free subgroup \(H\) of rank two in \(\Gamma\). We shall choose ends in a forest on the vertices outside the prescribed sets.

Use Case II whenever possible, taking the free group of rank two, which is nonamenable. Otherwise the finitely generated nonamenable subgroup obtained below has one end, as does every such subgroup by the same argument of [P5, §15.1]. Indeed, [P5, §15.1] obtains a free pair from a cut into two infinite sets with finite edge boundary, by ping-pong on four disjoint infinite sets with finite edge boundary.

In Case I we need the same subgroup \(H\) and the same finite symmetric generating set \(S_0\) for all finite periods in Section 4.3. In [P5, §8.1] fix a single clopen injection of \(n+1\) copies into \(n\). By adding copies and iterating, any finite number of copies fits into \(n\). Thus the two injections used there for every period can be taken with motions in the subgroup generated by the finite list of motions of this one injection. The equations for the periods in [P5, §8.4] use only the corresponding edge displacements.

As in [P5, §14.1], take a finite symmetric set \(S_0\) omitting \(1\), containing all nonidentity motions of the fixed list and satisfying \(|S_0F|\geq4|F|\) for every finite \(F\subseteq\Gamma\). Then \(H=\langle S_0\rangle\) is nonamenable by this expansion and has one end by our case assumption. Each difference along a word can be written as a sum of differences along its letters by iterating
\[
 f-f\circ(st)=(f-f\circ s)+(f\circ s-(f\circ s)\circ t).
\]
Thus the initial flows of [P5, §14.1] can all use this same \(S_0\).

### 2.4. A positive divergence

Let \(K_H\) be the charged action of \(H\) without invariant probability. There is a finite symmetric generating set \(S\) of \(H\), omitting \(1\), and there are nonnegative continuous integer functions \(a_s\) on \(K_H\) such that
\[
\sum_{s\in S}(a_s(x)-a_s(sx))\geq1.
\tag{2}
\]
Apply the first step of [P5, §2.3] to the action of \(H\) on \(K_H\). This step uses only the absence of an invariant probability on a compact space with a clopen base. It gives a sum of continuous integer differences that is at least one everywhere. Add constants to make the individual functions nonnegative. Write each resulting function \(f\) as the sum of the indicators of the clopen sets \(\{f\geq r\}\) for \(1\leq r\leq\max f\). Keeping the levels separate gives a finite index set \(I\), elements \(s_j\in H\) and continuous functions \(b_j:K_H\to\{0,1\}\) with
\[
\sum_{j\in I}\big(b_j(x)-b_j(s_jx)\big)\geq1.
\]
Add the displacements to a finite generating set, include inverses and remove \(1\). In Case I start with \(S_0\). Taking \(a_s=\sum_{j\in I,\,s_j=s} b_j\) on the resulting set \(S\) proves (2), since the terms at the identity vanish.

For Section 3 we keep the separate labels, so every coordinate has height at most one. Put \(K_1=\{x\in K_H^\Gamma:x(vh)=h^{-1}x(v),\ v\in\Gamma,\ h\in H\}\), with \((gx)(v)=x(g^{-1}v)\). Choosing representatives of the left cosets identifies this coinduced space with a product of copies of \(K_H\). It has an integer charge by [P5, Lemma 3].

A *field* is a map \(u\) from \(\Gamma\) to the box \([0,1]^I\). Give the box the discrete topology and use the product topology on fields. Write \(u_j(v)\) for the coordinates and put
\[
D u(v)=\sum_{j\in I}\big(u_j(v)-u_j(vs_j^{-1})\big).
\]

The shift convention is the same for every array. The field \(u^x_j(v)=b_j(x(v))\) depends continuously and equivariantly on \(x\in K_1\), since each coordinate uses one evaluation and the labels are finite in number. Since \(x(vs_j^{-1})=s_jx(v)\), the inequality for the separate labels gives \(Du^x(v)\geq1\) everywhere. This will keep the subgroup from acquiring an invariant probability as we make the action minimal.

## 3. A minimal base that preserves periods

We construct a free minimal action of \(\Gamma\) on a Cantor space \(B\) with infinite period. For exact \(\Gamma\) the action will be topologically amenable. We require three more properties.

(i) No Borel probability on \(B\) is \(H\)-invariant.

(ii) For every nonempty compact metrizable zero-dimensional space \(Z\) with a free action of \(\Gamma\), the periods of \(B\times Z\) and \(Z\) are equal.

(iii) In a compact space \(\mathcal W\) of arrays there are decreasing nonempty closed invariant sets \(B_t\) with intersection \(B\). Given two nonempty relatively clopen subsets of \(B_t\), there are points \(\zeta,\zeta'\), one in each, such that for every relatively clopen \(O\subseteq B_t\)
\[
g^{-1}\zeta\in O\quad\Longleftrightarrow\quad g^{-1}\zeta'\in O
\]
for all but finitely many \(g\in\Gamma\).

In particular, the two translates eventually agree on every continuous test with values in a finite discrete set, by applying (iii) to its finitely many level sets. This includes each finite coordinate test. We use (i) for the Borel completion, (ii) for the one-ended subgroup and (iii) for the free subgroup. The order of the quantifiers in (iii) lets us choose a path *after* choosing the two points.

### 3.1. Inputs and rounding

We use three kinds of arrays. A positive divergence will give (i), proper colorings will ensure freeness, and fields of probabilities will give topological amenability in the exact case. We first allow infinitely many symbols. Give each alphabet the discrete topology and use the product topology on the arrays. Thus exact agreement on finitely many coordinates specifies a basic neighborhood. The norm on probabilities will serve for estimates and finite approximations.

For the divergence use the fields of Section 2.4, with the separate labels \(j\in I\) and seed \(u^x\).

For every finite nonempty symmetric \(T\subseteq\Gamma\setminus\{1\}\), let \(\mathcal C_T\) consist of the proper colorings of the graph with edges \(\{v,vs\}\), \(s\in T\), using colors \(0,\ldots,|T|\). Put \(\mathcal C=\prod_T\mathcal C_T\). It is compact and the action is free. Indeed, for \(g\ne1\) the layer for \(\{g,g^{-1}\}\) has different colors at \(1\) and \(g^{-1}\).

Every free compact action on \(Z\) as in (ii) admits a continuous equivariant map \(\kappa:Z\to\mathcal C\). For each \(T\), cover \(Z\) by finitely many clopen sets each disjoint from its translates by \(T\), using freeness and compactness. Start with color zero everywhere. Go through the sets in order, assigning each point in the current set a color missing among its neighbors, by a fixed rule. There is always a spare color, and no two points treated together are neighbors. Each edge has different colors at its ends after the last pass treating either end. These finitely many passes give a continuous proper coloring. Reading it at \(v^{-1}z\) gives the color at \(v\).

Suppose now that \(\Gamma\) is exact. Take a topologically amenable compact action \(K\) with an integer charge, by Section 2.2. Use an index \(i=(F,m)\) for each finite \(F\subseteq\Gamma\) and each integer \(m\geq0\). Write \(F_i=F\) and \(\delta_i=1/(m+1)\). Choose a locally constant map \(a_i\) on \(K\) with finite range in the probabilities on \(\Gamma\) such that
\[
\|a_i(sy)-sa_i(y)\|_1\leq\delta_i
\qquad(y\in K,\ s\in F_i).
\tag{3}
\]
Indeed start with error less than \(\delta_i/4\), then approximate within \(\delta_i/4\) by taking a sample value on each member of a finite clopen partition. Translation preserves the norm. Let \(P_i\) be the closed convex hull in \(\ell^1(\Gamma)\) of the sample values. It consists of probabilities, since these form a closed convex set. It is compact in the norm. Indeed the convex hull of the finite set is totally bounded, and its closure is complete in \(\ell^1(\Gamma)\).

In the nonexact case use the same indices, with \(K=K_1\), \(F_i=\varnothing\) and \(\delta_i=1\). Take \(a_i\) constant at the point mass at \(1\) and \(P_i\) the singleton consisting of that probability. These constant layers can then be ignored.

An input is a triple \(w=(u,c,(p_i)_i)\) with \(u\) as above, \(c\in\mathcal C\) and \(p_i:\Gamma\to\ell^1(\Gamma)\). Denote the space of inputs by \(\mathcal U\). For \(0<r\leq1\) put \(\beta(r)=3/4-r/2\). Let \(U(r)\) consist of the inputs with \(\inf_v Du(v)>\beta(r)\) and with the following property for every \(i\). All values of \(p_i\) belong to \(P_i\), and for some \(d_i<(1+r)\delta_i\) we have
\[
\|p_i(vs^{-1})-sp_i(v)\|_1\leq d_i
\qquad(v\in\Gamma,\ s\in F_i).
\tag{4}
\]
These sets are invariant, and \(U(r/2)\subseteq U(r)\). The field \(p_i^y(v)=a_i(v^{-1}y)\) satisfies (4) with \(d_i=\delta_i\) by (3). Thus for every \(Z\) as in (ii) a single continuous equivariant map
\[
w(z,x,y)=\big(u^x,\kappa(z),(p_i^y)_i\big),
\qquad (z,x,y)\in Z\times K_1\times K,
\]
takes its values in every \(U(r)\). Such a \(Z\) exists by [P5, Lemma 4].

For the output let \(L=16|I|+1\). Replace \(u_j(v)\) by the digit \(\lfloor L u_j(v)\rfloor\), and write \(\hat u_j(v)\) for this digit divided by \(L\). In each difference of two coordinates the two fractional parts differ by at most one. Thus
\[
|D\hat u(v)-Du(v)|\leq |I|/L<1/8.
\tag{5}
\]
For each \(i\) take a finite \(\delta_i\)-net \(R_i\subseteq P_i\) in the norm and round each value in \(P_i\) within \(\delta_i\) to a member of \(R_i\) by a fixed rule. Send values outside \(P_i\) to any fixed member of \(R_i\). Keep all colors. This gives a continuous equivariant map
\[
F_0:\mathcal U\longrightarrow\mathcal W
=\big(\{0,\ldots,L\}^I\big)^\Gamma\times\mathcal C\times\prod_i R_i^\Gamma .
\]
Here continuity uses the discrete input alphabets. The target is compact, metrizable and zero-dimensional since there are countably many finite coordinates and the coloring conditions are closed. Its action is free by the coloring factor.

Put \(B_0=\overline{F_0(U(1))}\). Since \(\beta(1)=1/4\), by (5) every point of \(F_0(U(1))\) satisfies
\[
D\hat u(v)>1/8\qquad(v\in\Gamma).
\tag{6}
\]
At each \(v\) this is a clopen condition on the digits, so it holds throughout \(B_0\).

### 3.2. Copying a pattern without losing the inequalities

Fix \(0<r\leq1\), a witness \(w^*\in U(r)\) and a finite list of its coordinates to be copied. We will copy the pattern at many centers \(g\) in an arbitrary input \(w\in U(r/2)\). At each center we want the resulting input, translated by \(g^{-1}\), to agree with \(w^*\) on the list. We first find how far apart the centers must be.

For a finite set \(E\) of sites and a finite symmetric set \(T\) of steps, we can choose a weight \(\theta:\Gamma\to[0,1]\) of finite support, equal to one on \(E\), changing by at most \(1/N\) along each \(T\)-edge. Here \(N\) is any positive integer. To see this, construct integer weights between zero and \(N\) by induction, taking zero everywhere for \(N=0\). For \(N>0\) first construct the weights for \(N-1\) on the enlarged set \(E\cup ET\), then raise the weight on \(E\) to \(N\). Every neighbor of \(E\) already has weight \(N-1\), so adjacent weights differ by at most one. Divide by \(N\).

For the box field take \(E\) to be the sites to be copied and \(T\) the set of the \(s_j\) and their inverses. For a single center \(g\) put \(\lambda(v)=\theta(g^{-1}v)\), \(\tilde u(v)=u^*(g^{-1}v)\) and
\[
u'(v)=\lambda(v)\tilde u(v)+(1-\lambda(v))u(v).
\]

![The weight of a witness is one on the copied set and decreases to zero in N steps.](figures/taper.png)
*Figure 2. Two neighboring vertices use almost the same mixture. The resulting error in divergence comes only from incoming terms.*

(7) *For every \(v\in\Gamma\) we have \(Du'(v)\geq\min\{Du^*(g^{-1}v),Du(v)\}-|I|/N\).*

Indeed, if we used the same weight \(\lambda(v)\) in every term, we would obtain the convex combination of the two divergences. For \(y=vs_j^{-1}\) the correction to the incoming term is
\[
-\big(\lambda(y)-\lambda(v)\big)\big(\tilde u_j(y)-u_j(y)\big).
\]
Its absolute value is at most \(1/N\). This proves (7). Let \(d\) be the minimum of \(\inf_v Du^*(v)\) and \(\beta(r/2)\). Both exceed \(\beta(r)\). Take
\[
1/N<(d-\beta(r))/(|I|+1).
\]
Then \(d-|I|/N>\beta(r)\). This choice works for every \(w\in U(r/2)\).

For each probability layer on the list use its own \(E\), take \(T=F_i\cup F_i^{-1}\) and interpolate in the same way inside \(P_i\). Let \(d_i^*\) be a bound in (4) for the witness. Using the weight at \(v\) for both ends of an edge gives error at most
\[
d=\max\{d_i^*,(1+r/2)\delta_i\}<(1+r)\delta_i
\]
by convexity. Changing the weight at \(vs^{-1}\) adds at most \(2/N\), since two probabilities have distance at most two. Take \(1/N<((1+r)\delta_i-d)/4\) in this layer. Then \(d+2/N<(1+r)\delta_i\). Leave the unlisted probability layers unchanged.

For each interpolated field put the support \(P\) of its weight and the set \(PT\) into a common finite set \(J\). For each color layer on the list put \(E\cup ET\) into \(J\), where \(E\) consists of the sites to be copied and \(T\) is the step set of the layer.

Suppose the translates \(gJ\) at the chosen centers are pairwise disjoint. Use each mixture on \(gP\) and keep the old field elsewhere. The estimates still hold. Indeed, if a term in the divergence at \(v\) uses a site in \(gP\), then \(v\in gJ\). Thus all changed terms there belong to the same insertion. The same holds for the two ends of each probability test. In each listed color layer prescribe the witness colors on every \(gE\). These prescriptions are proper since there are no edges between distinct copies. Give the other vertices temporary color zero. Go through the *original* color classes in order, recoloring the vertices outside the prescribed sets in the current class with a color missing among their present neighbors, by a fixed rule. Each class is independent, so the result is proper. The resulting input belongs to \(U(r)\).

### 3.3. Making the pattern recur

List the clopen sets of \(\mathcal W\) as \(O_1,O_2,\ldots\). They form a countable basis since each is a finite union of cylinders. Start with \(r_0=1\) and the map \(F_0\) of Section 3.1. At stage \(t\) we have a continuous equivariant map \(F_t:\mathcal U\to\mathcal W\) and
\[
B_t=\overline{F_t(U(r_t))}.
\]
If \(O_{t+1}\) misses \(B_t\), keep \(r_t,F_t\) for the next stage. Otherwise take \(w^*\in U(r_t)\) with \(F_t(w^*)\in O_{t+1}\), by density. By continuity at \(w^*\), agreement on a finite list of input coordinates suffices to put the image in \(O_{t+1}\). Apply Section 3.2 to this list with \(r=r_t\).

Choose the centers from the original coloring array \(c\). On the graph with step set \(JJ^{-1}\setminus\{1\}\) use the coloring argument of Section 3.1 for the free action on \(\mathcal C\). Select a maximal independent set \(N(c)\) by going through the colors in order and taking all vertices of the current color with no previously selected neighbor. For an empty step set take every vertex. Membership at any vertex is clopen in \(c\) since there are only finitely many passes, each testing finitely many neighbors. The choice is equivariant. The sets \(gJ\), \(g\in N(c)\), are pairwise disjoint, since an intersection would put the relative displacement in \(JJ^{-1}\). Put \(D=\{c:1\in N(c)\}\). This clopen set records the centers, since \(g\in N(c)\) exactly when \(g^{-1}c\in D\). Every \(N(c)\) is nonempty by maximality, so the translates of \(D\) cover \(\mathcal C\). By compactness some finite \(G\subseteq\Gamma\) meets every \(N(c)\).

Perform the insertions of Section 3.2 at all these centers. This defines a continuous equivariant map \(T:\mathcal U\to\mathcal U\). Indeed, each site lies in only finitely many possible translates of \(J\), the center tests are clopen and the recoloring takes finitely many passes. All rules translate with the centers. The inequalities were needed only to prove that \(T(U(r_t/2))\subseteq U(r_t)\).

Put \(r_{t+1}=r_t/2\) and \(F_{t+1}=F_t\circ T\). Then \(B_{t+1}\subseteq B_t\), and by the choice of the list, for every \(w\in U(r_{t+1})\) some \(g\in G\) satisfies
\[
g^{-1}F_{t+1}(w)=F_t(g^{-1}T(w))\in O_{t+1}.
\tag{8}
\]
The union of \(gO_{t+1}\) over \(g\in G\) is closed, so it contains \(B_{t+1}\).

Every \(B_t\) is nonempty, closed and invariant. Hence \(B=\bigcap_t B_t\) is nonempty. Any basis set meeting \(B\) met the approximation when its turn came. By (8) every orbit in \(B\) meets it. This proves minimality. The action is free since it is free on \(\mathcal W\). An isolated point would have an open orbit, which by minimality would be all of \(B\). Compactness would make this discrete orbit finite, contrary to freeness and the infinitude of \(\Gamma\). Thus \(B\) is a Cantor space.

For (i), let \(\phi_j(\zeta)\) be the digit of the box field at \(1\) in coordinate \(j\). Then
\[
\sum_{j\in I}\big(\phi_j(\zeta)-\phi_j(s_j\zeta)\big)=L D\hat u(1)>L/8
\]
on \(B\) by (6). Integration against an \(H\)-invariant probability would give zero, since each \(s_j\) is in \(H\).

For exact \(\Gamma\), read the rounded probability of layer \(i\) at \(1\), calling it \(A_i(\zeta)\). On \(F_0(U(1))\) we have
\[
\|A_i(s\zeta)-sA_i(\zeta)\|_1\leq 4\delta_i\qquad(s\in F_i).
\]
Indeed the translated value is read at \(s^{-1}\), and rounding the two values adds at most \(2\delta_i\) to the bound in (4). The \(A_i\) are continuous, so this holds on \(B_0\), hence on \(B\). For each finite test set we can make \(4\delta_i\) arbitrarily small. This proves topological amenability.

### 3.4. Products and finite changes

Put \(K_*=K_1\times K\). It has an integer charge by [P5, Lemma 3]. Let \(Z\) be as in (ii). Using the map \(w\) of Section 3.1 we have for every \(t\) a continuous equivariant map
\[
Z\times K_*\longrightarrow B_t\times Z,\qquad
(z,x,y)\longmapsto \big(F_t(w(z,x,y)),z\big).
\]
A constant which is a sum of differences on \(B_t\times Z\) pulls back to one on \(Z\times K_*\), hence is one on \(Z\) by Section 2.2. The projection to \(Z\) gives the converse. If a constant is a sum of differences on \(B\times Z\), then by (1) it is one on some \(B_t\times Z\), and thus on \(Z\). Again the projection gives the converse. This proves (ii) for \(B\) and for every \(B_t\).

Take for \(Z\) the free action with a rational charge of [P5, Lemma 4]. Its period is infinite by Section 2.2. Any equation for a constant on \(B\) or \(B_t\) pulls back to the corresponding product with \(Z\), so the constant must be zero. This proves that \(B\) and all \(B_t\) have infinite period.

For (iii), fix \(t\) and a single input \(w_0\) in the image of \(Z\times K_*\) under \(w\). This image is compact and invariant. In particular the orbit of \(w_0\) lies in a compact subset of \(\mathcal U\), even though \(\mathcal U\) itself need not be compact.

Given a nonempty relatively clopen subset of \(B_t\), take a witness in \(U(r_t)\) whose \(F_t\)-image belongs to it. As in Section 3.3, a finite list of coordinates suffices for this among inputs in \(U(r_t)\). Copy this list into \(w_0\) at the single center \(1\). For the fields, use the actual bounds of both inputs at \(r_t\) in Section 3.2. Their strict margins allow us to make the errors \(|I|/N\) and \(2/N\) small enough to stay in \(U(r_t)\). For a color layer copy the colors on \(E\), keep the original colors outside \(E\cup ET\) and fill the remaining finite set one vertex at a time using spare colors. No edge joins \(E\) to the unchanged region. Thus in each layer only finitely many sites change.

Do this separately for the two given sets, starting each time from \(w_0\). Write \(w_1,w_2\) for the resulting inputs and \(\zeta=F_t(w_1)\), \(\zeta'=F_t(w_2)\). Suppose that for some relatively clopen \(O\subseteq B_t\) the translates disagree about membership in \(O\) for infinitely many \(g\). Take an ultrafilter on \(\Gamma\) containing this infinite set and all cofinite sets. Along it \(g^{-1}w_0\) has a limit \(w_\infty\) by compactness. For a fixed coordinate at \(v\) in any one layer the translated inputs read the original values at \(gv\). Only finitely many \(g\) can put this site among the changes in that layer. Thus \(g^{-1}w_1\) and \(g^{-1}w_2\) both converge to \(w_\infty\) along the same ultrafilter.

By continuity and equivariance, \(g^{-1}\zeta\) and \(g^{-1}\zeta'\) both converge to \(F_t(w_\infty)\), which lies in \(B_t\) since \(B_t\) is closed. The limit belongs either to \(O\) or to its relatively open complement. The two translates therefore agree about membership along the ultrafilter, a contradiction. This proves (iii) with the same pair for every test. We use this property only on the approximations \(B_t\).

## 4. The graphs and their integer flows

### 4.1. Many outgoing arrows and few incoming ones

Apply the clopen compression result of [P5, §2.3] to the action of \(H\) on \(B\), using (i). It gives a single positive integer \(\ell\) such that any finite number of copies of \(B\) fits into \(\ell\) copies by clopen pieces. In particular, for any integer \(D_*\geq1\) we have an injection
\[
\Phi:B\times\{1,\ldots,D_*\ell\}\longrightarrow B\times\{1,\ldots,\ell\}.
\]
On each input copy \(i\) it has the form \(\Phi(x,i)=(sx,i')\) with \(s\in H\) and \(i'\) locally constant in \(x\), since a finite composition of clopen rearrangements is again one. We will specify \(D_*\) below.

For \(b\in B\) and \(v\in\Gamma\) use this rule at \((v^{-1}b,i)\). Draw an arrow of label \(i\) from \(v\) to \(w=vs^{-1}\). Its target satisfies \(w^{-1}b=sv^{-1}b\). The arrows for \(gb\) are the translates by \(g\) of the arrows for \(b\), with the same labels.

(9) *At every vertex \(D_*\ell\) arrows begin and at most \(\ell\) arrows end. At most \(\ell\) arrows at a vertex are loops. Every arrow joins two points of the same coset \(vH\).*

To see this, let two arrows with the labels \(i\) and \(i_1\) that begin at \(v\) and \(v_1\) end at the same vertex \(w\), and suppose that the same number \(i'\) belongs to both. Then \(\Phi\) has the same value \((w^{-1}b,i')\) at \((v^{-1}b,i)\) and at \((v_1^{-1}b,i_1)\). So \(i=i_1\) and \(v^{-1}b=v_1^{-1}b\), and the two applications use the same motion \(s\). Thus \(v=ws=v_1\). Hence for each of the \(\ell\) numbers \(i'\) at most one arrow ends at \(w\). A loop at \(v\) is an arrow that ends at \(v\).

The last assertion holds because \(s\in H\).

We ignore the loops in all flows and cuts and keep their formal coordinates zero. Parallel edges are counted separately.

### 4.2. Expansion and the choice of parameters

**Fixed edges.** In Case I put \(S=S_0\) from Section 2.3. The displacements used in (2) need not be steps of this graph. We use the edges \(\{v,vs\}\), \(s\in S\), of the Cayley graph \(G\) on the cosets of \(H\). In Case II let \(\sigma,\tau\) be a basis of \(H\). For every \(m\geq1\) the conjugates \(\sigma^i\tau\sigma^{-i}\), \(1\leq i\leq m\), of one free generator by powers of the other are a basis \(s_1,\ldots,s_m\) of a free subgroup \(F_m\leq H\), by restricting the free basis of the kernel of index \(m+1\) in [P5, Lemma 11] to these \(m\) elements. The number \(m\) will be specified below. We use the tree edges \(v\to vs_i\). They form a forest whose components are the cosets \(vF_m\), and each of its trees has \(2m\) edges at every vertex.

Let \(G_b\) be the graph with the vertex set \(\Gamma\) that consists of these fixed edges and of the arrows for \(b\) that are not loops. So \(G_{gb}=gG_b\). For a finite set \(U\subseteq\Gamma\) let \(\partial U\) be the set of the edges of \(G_b\) with exactly one vertex in \(U\), and for disjoint sets \(U\) and \(W\) let \(e(U,W)\) be the number of the edges that join them. Ignoring directions, the degree of every vertex of \(G_b\) is at most \(\Delta\), and \(|\partial U|\geq\eta|U|\) for all finite \(U\). With \(\Delta_0=(D_*+1)\ell\) and \(\eta_0=(D_*-1)\ell\) we can take
\[
\begin{array}{c|cc}
 &\Delta&\eta\\ \hline
\mathrm{I}&\Delta_0+|S|&\eta_0\\
\mathrm{II}&\Delta_0+2m&\eta_0+2m-2
\end{array}
\]
Indeed, by (9) at most \(D_*\ell+\ell\) arrows begin or end at a vertex. For \(U=\varnothing\) the claimed weak bound is immediate. Let \(U\) be finite and nonempty. Then \(D_*\ell|U|\) arrows begin in \(U\), and by (9) at most \(\ell|U|\) arrows end in \(U\), including the loops. So at least \((D_*-1)\ell|U|\) arrows lead from \(U\) to its complement. In Case II the fixed edges with both vertices in \(U\) form a forest, so there are fewer than \(|U|\) of them. Since \(2m\) fixed edges meet every vertex, more than \((2m-2)|U|\) fixed edges belong to \(\partial U\).

Put \(h=\lceil(\Delta-\eta+3)/2\rceil\). The difference \(\Delta-\eta\) is \(2\ell+|S|\) in Case I and \(2\ell+2\) in Case II. So \(h\) is independent of \(D_*\) and \(m\). Set \(q=2h+4\). In Case II take \(m\geq q+2h+4\). In both cases take \(D_*\) large enough that
\[
\eta>6,\qquad D_*\ell-\ell-h\geq q+1+h+\ell+2.
\]
The number \(\ell\) depends only on the action of \(H\) on \(B\). So we can choose \(h\) and \(q\), then \(m\), then \(D_*\) and finally \(\Phi\).

Fix a left invariant metric \(d\) on \(\Gamma\) with integral values and finite balls for which the two vertices of every edge of every graph \(G_b\) have the distance one. This is possible since only finitely many displacements \(v^{-1}w\) occur for the edges \(\{v,w\}\). They are the elements of \(S\) or the elements \(s_i^{\pm1}\), and the elements \(s^{\pm1}\) for the finitely many \(s\neq1\) that belong to the sets of the partition for \(\Phi\). Enumerate \(\Gamma\). Let \(T_n\) consist of these displacements, \(1\), the first \(n\) terms of the enumeration and all their inverses. Define \(d(v,w)\) to be the least nonnegative \(n\) with \(v^{-1}w\in T_n^n\). These finite symmetric sets of products increase, exhaust the group and start with the identity alone. Since \(T_n^nT_m^m\subseteq T_{n+m}^{n+m}\), the triangle inequality holds. Every edge has length one, so \(d\) is bounded above by graph distance.

All balls are closed. We use \(d\) for all separations and diameters and specify graph distances separately.

### 4.3. What a row records

**The \(k\)-th family.** For each finite \(k\geq1\) we use the following flows over a point \(b\in B\). They have integral values with a common bound \(C_k\) in absolute value, and finitely many coordinates per vertex. Divergence is outgoing minus incoming. On the unoriented edges of \(G\) we use the antisymmetric convention below.

**Case I.** Here a flow of the \(k\)-th family consists of numbers \(f(v,vs)\) with \(f(vs,v)=-f(v,vs)\) for \(v\in\Gamma\) and \(s\in S\), and of one number for every arrow for \(b\) that is not a loop. So at a vertex \(v\) there is one coordinate for every \(s\in S\) and one for every label. We require that the divergence is \(k\) at every vertex. For each \(d\geq1\), [P5, §14.1] gives a compact free \(\Gamma\)-space \(Z_d\) of period \(d\) and a continuous equivariant bounded integer flow of divergence \(d\) on the graph with steps \(S_0\). This gives the initial flows \(\varphi^d(z)\) for all \(d\) on the same graph \(G\). For each \(k\) choose an integer \(C_k\geq k\) such that
\[
 C_k>\max_{d\mid k}(k/d)\|\varphi^d\|_\infty .
\tag{10}
\]
There are finitely many divisors. Thus on a *single* \(Z_d\) we can start every row divisible by \(d\) with \((k/d)\varphi^d\) and zero extra arrows. The strict inequality will leave paths available for repairs.

**Case II.** We use two separate copies indexed by \(p=q,q+1\), each with \(k\) layers indexed by \(\mathbb Z/k\mathbb Z\). The vertices of a copy are the pairs \((v,i)\) with \(v\in\Gamma\) and \(i\in\mathbb Z/k\mathbb Z\). We lift each fixed edge \(v\to vs_j\) to the edges \((v,i)\to(vs_j,i+1)\), with addition modulo \(k\). Extra arrows stay in their layer, so an arrow from \(v\) to \(w\) is lifted to the arrows \((v,i)\to(w,i)\). A flow of the \(k\)-th family gives each lifted edge of both copies one of the values \(-1,0,1\), so \(C_k=1\), and we require the divergence \(p\) at each vertex \((v,i)\) of the copy \(p\). At a vertex \(v\) there are coordinates for the \(m\) lifted fixed edges and the \(D_*\ell\) lifted arrows that begin at \((v,i)\), for both copies and all \(i\).

In Case II each fixed edge that meets a vertex \(v\) has exactly one lift that meets \((v,i)\), for every layer \(i\). The lift of the fixed edges is a forest. Indeed project any finite nonempty set of lifted vertices to the fixed forest. Choose a vertex with at most one neighbor in the projected set. A lift of this vertex in the given set has at most one neighbor there, by uniqueness of the lifted incident edge. This excludes a cycle.

### 4.4. Reading an equation from a row

Let \(X\) be a compact \(\Gamma\)-space with a continuous equivariant map to \(B\). Thus each point of \(X\) determines a graph. We distinguish two statements about its edge values.

(11) *If \(X\) carries a continuous equivariant flow of the \(k\)-th family, the constant \(k\) is a sum of differences on \(X\). Independently, in Case II fix just one copy. If every point of \(X\) gives integers to the lifted edges of this copy, continuously and equivariantly, then the sum of the divergences of these integers at the vertices \((1,i)\), \(i\in\mathbb Z/k\mathbb Z\), is a sum of differences on \(X\), whether the divergence equations hold or not.* Consider Case I first. For every \(s\in S\) let \(F_s(x)=\max(f(1,s),0)\). Then \(F_s(sx)=\max(-f(1,s^{-1}),0)\), so summing the differences gives \(\sum_s f(1,s)\), also for involutions.

For the extra arrows we split each value at \(1\) according to the finitely many possible displacements. For a label \(\iota\) and an element \(s\neq1\) that belongs to a set of the partition for \(\Phi\) let \(F_{\iota,s}(x)\) be the value at the arrow with the label \(\iota\) that begins at \(1\) if this arrow ends at \(s^{-1}\), and let \(F_{\iota,s}(x)=0\) otherwise.

The first case is a clopen condition on the base point, so \(F_{\iota,s}\in C(X,\mathbb Z)\). The sum of the values at the arrows that begin at \(1\) is \(\sum_{\iota,s}F_{\iota,s}(x)\). The arrow with the label \(\iota\) that begins at \(s\) ends at \(1\) exactly when the corresponding arrow at \(1\) for the point \(s^{-1}x\) ends at \(s^{-1}\), and then its value is \(F_{\iota,s}(s^{-1}x)\). So the sum of the values at the arrows that end at \(1\) is \(\sum_{\iota,s}F_{\iota,s}(s^{-1}x)\), and for each displacement the incoming term is a translate of the outgoing one. Together we obtain
\[
k=\sum_s\big(F_s-F_s\circ s\big)+\sum_{\iota,s}\big(F_{\iota,s}-F_{\iota,s}\circ s^{-1}\big).
\]
In Case II we sum over the layers of a copy. Let \(F_j(x)\) be the sum over all layers \(i\) of the values at the lifts of the fixed edge \(1\to s_j\) that begin at \((1,i)\), and define \(F_{\iota,s}\) as before, but with the sum of the values over all layers. The lifts of fixed edges that end at the vertices \((1,i)\) are the lifts of the edges \(s_j^{-1}\to1\), one for every layer and every \(j\), and the sum of their values over the layers is \(F_j(s_jx)\). So the sum of the divergences at the vertices \((1,i)\) is
\[
\sum_j\big(F_j-F_j\circ s_j\big)+\sum_{\iota,s}\big(F_{\iota,s}-F_{\iota,s}\circ s^{-1}\big).
\]
This calculation does not use the divergence equations, which proves the second assertion. For a flow of the \(k\)-th family the sum is \(kp\) in the copy \(p\). So \([kq]=[k(q+1)]=0\), and subtraction gives \([k]=0\).

## 5. Marked regions

A mark does two jobs. It forces an exact copy of a pattern and reserves the edges the pattern needs. In particular, fixing only the edges internal to a marked region would leave the divergence on its boundary undetermined. We fix all edges meeting it. We first control how many edges this can cost a vertex outside.

### 5.1. Enlarging a finite set

Fix \(b\). A finite set \(A\subseteq\Gamma\) is **\(\lambda\)-good** if
\[
|\partial U|-2e(U,A)\geq\lambda|U|
\quad\text{for every finite }U\subset\Gamma\setminus A.
\tag{12}
\]
All edges are counted with multiplicity in \(G_b\).

**Lemma 1 (good sets).** Let \(0<\lambda<\eta\).

(a) Every finite subset of \(\Gamma\) is contained in a \(\lambda\)-good finite set.

(b) Let \(A\) be \(\lambda\)-good, let \(0<\delta<\lambda\), and let \(A_1,\ldots,A_r\) be finite sets with at most \(m\) points. Let \(a\geq \Delta m/\delta\) be an integer, and suppose \(d(x,y)>2a\) whenever \(x\in A_i,\ y\in A_j\) and \(i\neq j\). Then there is a \((\lambda-\delta)\)-good finite set \(A'\) that contains \(A,A_1,\ldots,A_r\) such that every point of \(A'\setminus A\) has a distance of at most \(a\) from one of the sets \(A_i\).

**Proof.** For disjoint finite sets \(U\) and \(W\) we have \(|\partial(U\cup W)|=|\partial U|+|\partial W|-2e(U,W)\).

(a) Let \(A_0\) be the given set. For finite \(A\supseteq A_0\) let \(\psi(A)=|\partial A|-\lambda|A|\). Since \(\psi(A)\geq(\eta-\lambda)|A|\), and since \(\psi\) takes only finitely many values on sets of bounded size, there is an \(A\) for which \(\psi(A)\) is minimal. If \(U\) is finite and disjoint from \(A\), then \(\psi(A\cup U)\geq\psi(A)\), and this is (12).

(b) Now let \(\psi(W)=|\partial W|-(\lambda-\delta)|W|\), and among all finite sets that contain \(A,A_1,\ldots,A_r\) let \(A'\) be one with the least value of \(\psi\). As in (a), \(A'\) is \((\lambda-\delta)\)-good. Let \(W\) be a connected component of the graph that \(G_b\) induces on \(A'\setminus A\), and let \(W_0\) be the set of all points of \(W\) that belong to one of the sets \(A_i\). The only edges between \(W\) and \(A'\setminus W\) are those between \(W\) and \(A\). Since \(A\) is \(\lambda\)-good, \(\psi(A')\geq\psi(A'\setminus W)+\delta|W|\). The set \((A'\setminus W)\cup W_0\) contains \(A,A_1,\ldots,A_r\) as well, so
\[
\psi(A')\leq\psi((A'\setminus W)\cup W_0)\leq\psi(A'\setminus W)+|\partial W_0|\leq\psi(A'\setminus W)+\Delta|W_0|.
\]
Hence \(\delta|W|\leq \Delta|W_0|\). So \(W\) meets a number \(p\geq1\) of the sets \(A_i\), and \(|W|\leq \Delta pm/\delta\leq pa\). Choose a point \(p_i\in W\cap A_i\) for each set met. If some point of \(W\) is farther than \(a\) from \(p_i\) in \(d\), then \(W\cap B_d(p_i,a)\) has at least \(a+1\) points. Indeed every integer distance from zero through \(a\) occurs along a path to that point in \(W\), since the distance changes by at most one across an edge. If \(p\geq2\), every \(p_i\) has such a distant point, and these balls are pairwise disjoint by separation. This gives \(|W|\geq p(a+1)\), a contradiction. Thus \(p=1\), and since \(|W|\leq a\), the same count puts every point of \(W\) within \(a\) of the chosen point. \(\square\)

Put \(\lambda_0=\eta-1,\ \lambda_1=\eta-2\) and \(\delta_j=2^{-j-2}\) for \(j\geq1\). The sum of all losses \(\delta_j\) in Lemma 1(b) is less than one. Goodness will be needed only on the graph where a pattern is first chosen.

### 5.2. Marks, patterns and compatibility

We consider points
\[
y=\big(b,(M_j)_{j\geq1},(c_k)_{k\geq1},(f_k)_{k\geq1}\big).
\]
Here \(b\in B\) is the base point, the \(M_j\) are subsets of \(\Gamma\), which will be the sets of the centers of the marks of scale \(j\), every \(c_k\) gives a label \(c_k(v)\in2^{\mathbb N}\) to each vertex \(v\in\Gamma\), and \(f_k\) gives an integer of absolute value at most \(C_k\) to each flow coordinate of the \(k\)-th family of Section 4 at each vertex. At a given vertex each family has finitely many flow coordinates with finite ranges. The group acts on \(b\) and by left shifts on all the arrays, with \(gM_j=\{gv:v\in M_j\}\) and \((gc_k)(v)=c_k(g^{-1}v)\).

Let \(Y_0\) be the set of all these points for which every \(f_k\) is a flow of the \(k\)-th family over \(b\). So the loops have the value zero, and the divergence equations hold.

The equation at a vertex uses finitely many coordinates, and clopen tests on \(b\) decide which of the arrows end at this vertex. So \(Y_0\) is a closed invariant subset of a product of \(B\), of finite sets and of Cantor spaces, and it is compact, metrizable and zero-dimensional. At stage zero there are no other restrictions. The space \(Y_0\) is not empty. In Case I take \(b\in B\) and one \(z\in Z_1\). For each \(k\) use \(k\varphi^1(z)\) on the fixed edges and zero on the arrows. These values fit by (10). In Case II the filling in Section 7, without marks, gives the flows.

At every scale \(j\geq1\) we shall specify the following data. We take them from a point of \(Y_{j-1}\), which is called the witness, as described in Section 6. Let \(b_j^\circ\) be the base point of this witness.

* A finite *shape* \(A_j\subseteq\Gamma\) with \(1\in A_j\).
* A finite list \(\Lambda_j\) of pairs \((u,i)\) with \(1\leq i<j\) and \(uA_i\subseteq A_j\). The list is closed in the following sense. If \((u,i)\in\Lambda_j\) and \((u',i')\in\Lambda_i\), then \((uu',i')\in\Lambda_j\).
* A *pattern*. For each \(k\leq j\) it prescribes the full labels \(c_k(v)\) for \(v\in A_j\), and the values of the \(k\)-th family at all edges of the graph for \(b_j^\circ\) that meet \(A_j\). For \(k>j\) it prescribes neither.
* A nonempty clopen set \(E_j\subseteq B\) that contains \(b_j^\circ\).

On \(E_j\) we require the following for all \(b\in E_j\).

(E1) At each site outside \(A_j\) at most \(h\) edges enter \(A_j\).

(E2) At every site within distance one of \(A_j\), every arrow label has the same target as for \(b_j^\circ\), including a loop when present. This fixes all edges meeting \(A_j\), since an incoming arrow has length at most one.

(E3) For every \((u,i)\in\Lambda_j\) we have \(u^{-1}b\in E_i\).

(E4) Finitely many further clopen tests hold, which are specified in Section 6.

Let \(y\) be a point with the base point \(b\). We call \(v\in\Gamma\) *admissible at scale \(j\)* if \(v^{-1}b\in E_j\). If \(g\in M_j\), we call \((g,j)\) a *mark* of scale \(j\) with the *center* \(g\) and the *hole* \(gA_j\). Suppose that \(g\) is admissible at scale \(j\). By (E2) the translation by \(g\) takes the edges for \(b_j^\circ\) that meet \(A_j\) to the edges of \(G_b\) that meet \(gA_j\) and keeps the labels. So it makes sense to say that the translated pattern holds on the hole \(gA_j\). This means that \(c_k(gv)\) is the prescribed label of \(v\) for all \(v\in A_j\) and \(k\leq j\), and that \(f_k\) has the prescribed values at the translates of the edges that meet \(A_j\), for all \(k\leq j\).

Here (E1) is a consequence of (E2) once \(A_j\) is \(\lambda_1\)-good at the witness. Apply (12) there to \(\{v\}\) outside \(A_j\). Twice the number of edges into \(A_j\) is at most \(\Delta-\lambda_1=\Delta-\eta+2\). The incident edge data in (E2) transfer this count to every admissible occurrence.

To keep track of the indices, consider a mark of scale three by itself. It fixes whole binary sequences for rows one through three throughout its hole, and the three flows along *every* edge meeting the hole. A listed mark of scale two inside it must agree on rows one and two. The fourth label may be varied at a site there until a mark of scale at least four covers that site. The fact that a higher scale can protect an earlier row, while the reverse is impossible, is used twice in Section 7.

### 5.3. Separation and coverage

We use the following distances. \(L_j\) separates holes, \(R_j\) bounds the distance to a center, and \(Q_j\) bounds how far the construction of a larger shape spreads in the step for scale \(j\).

Write \(D_j=\operatorname{diam}A_j\) for the largest distance of two points of \(A_j\). Choose an integer \(a_j\geq\Delta|A_j|/\delta_j\), then \(L_j,R_j\) with \(L_0=0\) and
\[
\begin{split}
L_j&\geq\max(3,2a_j,L_{j-1}),\\
T_j&=L_j+D_j,\\
R_j&\geq T_j+\sum_{i<j}Q_i+a_j+D_j,\\
w_j&=R_j+T_j+\sum_{i<j}Q_i,\\
Q_j&=w_j+D_j+a_j .
\end{split}
\]

We can increase \(R_j\) before fixing \(w_j,Q_j\). Section 9 specifies an additional lower bound in Case I involving only the data already known at this step.

Let \(Y_n\) be the set of all points of \(Y_0\) that satisfy the following conditions for all \(j\leq n\). The sets \(M_j\) with \(j>n\) are not restricted. Both marks in (M2) are taken at scales at most \(n\).

(M1) Each \(g\in M_j\) is admissible at scale \(j\). The translated pattern holds on its hole \(gA_j\), and \((gu,i)\) is a mark for every \((u,i)\in\Lambda_j\).

(M2) For different marks \((g,i),(g',j)\) with \(i\leq j\), either \((g'^{-1}g,i)\in\Lambda_j\) or \(d(gA_i,g'A_j)>L_i\).

(M3) Every *admissible* \(v\) at scale \(j\) is within \(R_j\) of a center in \(M_j\).

These conditions are closed. For a fixed \(g\) the condition in (M1) says that \(g\notin M_j\) or that finitely many clopen tests hold and countably many digits of labels have prescribed values. For a fixed pair of marks (M2) is a clopen condition, and so is (M3) for a fixed \(v\), because only finitely many centers are possible. So the sets \(Y_n\) are closed and invariant, and \(Y_0\supseteq Y_1\supseteq\cdots\).

The action on \(B\) is minimal, \(B\) is compact, and \(E_j\) is nonempty and open. So there is a finite set \(F\subseteq\Gamma\) with \(B=\bigcup_{g\in F}gE_j\). Let \(e_j\) be the largest of the numbers \(d(1,g)\), \(g\in F\). For \(b\in B\) and \(v\in\Gamma\) there is a \(g\in F\) with \(v^{-1}b\in gE_j\), and then \(vg\) is admissible at scale \(j\). So every site is within \(e_j\) of an admissible site, and by (M3) every \(M_j\) with \(j\leq n\) has the covering radius \(R_j+e_j\) for the points of \(Y_n\).

![A mark forces a smaller mark inside it. Disjoint outer holes have a buffer.](figures/marks.png)
*Figure 3. A listed descendant repeats its prescribed data. The alternative to nesting is separation of the whole holes, including their boundaries.*

### 5.4. What remains free outside

**Outer marks.** In the first alternative of (M2) we say that the mark \((g,i)\) *lies inside* the mark \((g',j)\) and call it a descendant of the larger one. Then \(gA_i\subseteq g'A_j\). At stage \(n\) a mark of a scale \(j\leq n\) is called an *outer mark* if it lies inside no other mark of a scale at most \(n\).

(13) *Let \(y\in Y_n\). Every mark of a scale at most \(n\) is an outer mark or lies inside exactly one outer mark. If \((g,i)\) and \((g',j)\) are different outer marks with \(i\leq j\), then \(d(gA_i,g'A_j)>L_i\geq3\). So distinct outer holes are disjoint and nonadjacent.*

Since the lists are closed, a mark that lies inside \((g',j)\) also lies inside every mark that \((g',j)\) lies inside. The scales increase in this process and are at most \(n\). So every mark that is not an outer mark lies inside an outer mark. Two different outer marks do not lie inside each other, so (M2) gives the inequality, and \(L_i\geq3\). The two vertices of an edge have the distance one. If a mark were inside two different outer marks, its hole would be contained in both of their holes.

For the \(k\)-th family only the following set is protected.
\[
P_{k,n}=\bigcup_{k\leq j\leq n}\ \bigcup_{g\in M_j} gA_j
\]
By (13) this is the union of the holes of the outer marks of scales at least \(k\). For a mark of a scale \(j\geq k\) is an outer mark, or it lies inside an outer mark of a larger scale, and then its hole is contained in the outer hole.

Put \(\lambda'=\eta-2h\). Section 4.2 gives \(\lambda'\geq q+1+\ell+2>3\).

(14) *Let \(y\in Y_n\) with the base point \(b\), let \(k\geq1\), and let \(P=P_{k,n}\). Then \(|\partial U|-2e(U,P)\geq\lambda'|U|\) for every finite set \(U\subseteq\Gamma\setminus P\). Every vertex outside \(P\) has at most \(h\) edges into \(P\). Every connected component of the graph that \(G_b\) induces on \(P\) has at most \(\max(|A_1|,\ldots,|A_n|)\) points.* For \(n=0\) the protected set is empty. At a positive stage an exterior vertex cannot neighbor two distinct outer holes, since their distance would then be at most two. So (E1) for one hole bounds its total number of edges into \(P\) by \(h\). Thus
\[
|\partial U|-2e(U,P)\geq\eta|U|-2h|U|=\lambda'|U|.
\]
By (13) each component lies in one outer hole.

Now let \(y\) belong to \(Y_n\) for all \(n\), and let \(P_k=\bigcup_nP_{k,n}\). These sets increase with \(n\). Let \(U\subseteq\Gamma\setminus P_k\) be finite. For \(v\notin P_k\) only finitely many neighbors matter, so one finite stage already gives its final count of edges into \(P_k\). It is at most \(h\) by (14). Summing the bound over \(v\in U\) gives the same inequality for \(P_k\).

The statements (13) and (14) and their proofs use only the base point and the marks. They use admissibility and (M2) with the fixed lists.

An infinite increasing chain of nested holes need not have an outermost member. We do not pass the finite component assertion to the limit.

## 6. Making every surviving pattern recur

Let \(n\geq1\). Suppose that the data of all scales below \(n\) have been chosen and that \(Y_{n-1}\neq\varnothing\). We choose the data of scale \(n\).

### 6.1. The scheduled test

A *cylinder* is a subset of \(Y_0\) that is given by finitely many conditions of the following kinds. The base point belongs to a given clopen subset of \(B\). A given site belongs, or does not belong, to a given set \(M_j\). Finitely many digits of a given label \(c_k(v)\) have given values. A given flow coordinate of \(f_k\) has a given value.

We call the numbers \(j\) that occur the marker indices and the numbers \(k\) the label and flow indices of the cylinder. The cylinders form a countable clopen basis of \(Y_0\). Put them in a sequence in which each of them occurs infinitely often. At step \(n\) take the \(n\)-th member if it meets \(Y_{n-1}\), its marker indices are below \(n\), and its label and flow indices are at most \(n\). Otherwise take the whole space. Choose a point \(y^\circ\) of \(Y_{n-1}\) in this set and call it the witness. Write \(b^\circ\) for its base point and \(M_j^\circ\), \(c_k^\circ\), \(f_k^\circ\) for its other coordinates.

Let \(N\subseteq\Gamma\) be a finite set that contains the entire \(d\)-ball of radius \(n\) about \(1\), all sites tested for marks or labels, the source of every tested flow coordinate, including a formal loop coordinate, and both endpoints of every tested edge of the witness. The tests on the base point will be imposed directly in \(E_n\).

### 6.2. Building the list of descendants

Work in the graph for \(b^\circ\). By Lemma 1(a) there is a finite set \(W_n\supseteq N\) that is \(\lambda_0\)-good for \(b^\circ\). Descend from \(j=n-1\) to \(1\). Suppose that \(W_{j+1}\) has been constructed and that it is \((\lambda_0-\delta_{j+1}-\cdots-\delta_{n-1})\)-good. Select all centers \(g\in M_j^\circ\) of the witness with \(d(g,W_{j+1})\leq w_j\). There are finitely many of them, because the balls are finite.

Two different marks of the same scale \(j\) do not lie inside each other, since \(\Lambda_j\) contains only smaller scales. So by (M2) for the witness the holes \(gA_j\) of the selected centers have pairwise distances greater than \(L_j\geq2a_j\).

Each of them has \(|A_j|\) points, and \(a_j\geq\Delta|A_j|/\delta_j\).

By Lemma 1(b) with \(\delta=\delta_j\) there is a finite set \(W_j\) that contains \(W_{j+1}\) and all these holes, that is \((\lambda_0-\delta_j-\cdots-\delta_{n-1})\)-good, and such that every point of \(W_j\setminus W_{j+1}\) has a distance of at most \(a_j\) from one of these holes. The center \(g\) belongs to its hole, because \(1\in A_j\). So every point of \(W_j\) has a distance of at most \(a_j+D_j+w_j=Q_j\) from \(W_{j+1}\).

Put \(A_n=W_1\). The loss in goodness is less than \(1\), so \(A_n\) is \(\lambda_1\)-good for \(b^\circ\). Let \(\Lambda_n\) consist of all pairs \((g,j)\) with \(j<n\) and a selected center \(g\) of scale \(j\), and of all their descendants \((gu,i)\) with \((u,i)\in\Lambda_j\). By (M1) all of them are marks of the witness. Their holes are contained in \(A_n\), and \(\Lambda_n\) is closed in the sense of Section 5, because the lists \(\Lambda_j\) with \(j<n\) are.

The pattern of scale \(n\) is copied from the witness. For \(k\leq n\) it consists of the labels \(c_k^\circ(v)\), \(v\in A_n\), and of the values of \(f_k^\circ\) at all edges of the graph for \(b^\circ\) that meet \(A_n\). Now \(D_n\), \(a_n\) and \(L_n\) are defined as in Section 5.

**The set \(E_n\).** Let \(E_n\) be the set of all \(b\in B\) with the properties (E1), (E2) and (E3) for the scale \(n\) and with the following property, which makes (E4) precise.

(E4) For every \(j<n\) and every \(v\in\Gamma\) with \(d(v,A_n)\leq T_j\) we have \(v^{-1}b\in E_j\) exactly when \(v^{-1}b^\circ\in E_j\). Moreover \(b\) satisfies the conditions on the base point in the test of step \(n\).

The point \(b^\circ\) has these properties. For (E3) note that the pairs in \(\Lambda_n\) are marks of the witness, whose centers are admissible by (M1). Each of the properties is a clopen condition on \(b\), since only finitely many possible incident edges need to be checked, and (E2) implies (E1). So \(E_n\) is a clopen set that contains \(b^\circ\).

Here is why we enlarge the shape one scale at a time. The new list already covers the sites where an additional mark could cause a conflict.

(15) *Fix \(1\leq j<n\). Let \(b\in E_n\), and let \(v\) be admissible at scale \(j\) for \(b\) with \(d(v,A_n)\leq T_j\). Then \(d(v,u)\leq R_j\) for some \((u,j)\in\Lambda_n\).*

By (E4) the site \(v\) is also admissible at scale \(j\) for \(b^\circ\). So it is enough to check the implication at \(b^\circ\). Since every point of \(W_i\) has a distance of at most \(Q_i\) from \(W_{i+1}\), there is a point \(u'\in W_j\) with \(d(v,u')\leq T_j+\sum_{i<j}Q_i\). First let \(u'\in W_{j+1}\). By (M3) for the witness there is a center \(g\in M_j^\circ\) with \(d(v,g)\leq R_j\). Then \(d(g,W_{j+1})\leq R_j+T_j+\sum_{i<j}Q_i=w_j\), so \(g\) was selected, and \((g,j)\in\Lambda_n\).

Now let \(u'\notin W_{j+1}\). Then \(u'\) has a distance of at most \(a_j\) from the hole of a selected center \(g\) of scale \(j\), and \(d(v,g)\leq T_j+\sum_{i<j}Q_i+a_j+D_j\leq R_j\).

By translation (15) holds at every admissible site. That is, if \(g\) is admissible at scale \(n\) for \(b\), and \(v\) is admissible at scale \(j<n\) for \(b\) with \(d(v,gA_n)\leq T_j\), then \(d(v,gu)\leq R_j\) for some \((u,j)\in\Lambda_n\).

(16) *Let \(y\in Y_n\) and \(g\in M_n\). Then \(g^{-1}y\) belongs to the set that was taken at step \(n\).*

So every occurrence of the new mark forces the whole scheduled test. We may assume that \(g=1\) and that the set is a cylinder. Let \(b\) be the base point of \(y\). By (M1) we have \(b\in E_n\), so by (E4) the conditions on the base point hold. Consider a condition on a site \(v\in N\) and a set \(M_j\) with \(j<n\). If \(v\in M_j^\circ\), then the center \(v\) was selected, since \(N\subseteq W_{j+1}\). So \((v,j)\in\Lambda_n\), and \(v\in M_j\) by (M1). Conversely, let \(v\in M_j\). The holes \(vA_j\) and \(A_n\) of the different marks \((v,j)\) and \((1,n)\) have the point \(v\) in common, because \(1\in A_j\) and \(N\subseteq A_n\). So by (M2) we have \((v,j)\in\Lambda_n\), and hence \(v\in M_j^\circ\). Thus \(y\) and the witness satisfy the same conditions of this kind.

By (M1) the pattern holds on \(A_n\). By (E2) the edges that meet \(N\) are the same for \(b\) and for \(b^\circ\). So for \(k\leq n\) the labels \(c_k\) on \(N\) and the values of \(f_k\) at all edges that meet \(N\) are those of the witness. In particular, a tested arrow that is a loop at the witness remains a loop. Its source is in \(N\), and a nonloop with that source and label would change the incident edges in (E2). Its formal value stays zero. Since the witness belongs to the cylinder, so does \(y\).

### 6.3. Choosing the marks continuously at a finite stage

At each finite stage there is a continuous equivariant choice of marks over \(B\).

(17) *For every \(b\in B\) there are sets \(M_1(b),\ldots,M_n(b)\subseteq\Gamma\) with the following properties. Every \(g\in M_j(b)\) is admissible at scale \(j\) for \(b\), and \(gu\in M_i(b)\) for all \((u,i)\in\Lambda_j\). The conditions (M2) and (M3) hold for all \(j\leq n\). Moreover \(M_j(gb)=gM_j(b)\), and for a fixed site \(v\) the condition \(v\in M_j(b)\) is a clopen condition on \(b\).*

Start with empty sets and descend from the scale \(j=n\) to \(1\). At the scale \(j\) use the coloring argument of Section 3.1 for the free action on \(B\) and the finite set of all \(g\neq1\) with \(d(1,g)\leq R_j\). It gives every site a color that depends continuously and equivariantly on \(b\), such that two different sites with a distance of at most \(R_j\) have different colors. Go through the finitely many colors. In the pass for a color, take all sites \(v\) of this color that are admissible at scale \(j\) and farther than \(R_j\) from every center of scale \(j\) that is present before the pass. For all of them at the same time insert the mark \((v,j)\) together with its descendants \((vu,i)\), \((u,i)\in\Lambda_j\).

We check the properties. The centers \(v\) are admissible by the choice, and their descendants by (E3), because \((vu)^{-1}b=u^{-1}(v^{-1}b)\). Marks are never removed, so the lists are complete. After the passes for the scale \(j\) every admissible site at scale \(j\) is within \(R_j\) of a center of this scale. For in the pass for its color it was already within \(R_j\) of a center, or it became one. This is (M3), and no covering is lost later.

For (M2) call a mark a *center mark* if it was inserted at its own center and not as a descendant. We show first that after every pass the holes of two different center marks \((v,j)\) and \((g,l)\) with \(j\leq l\) have a distance greater than \(L_j\). Let \((v,j)\) be inserted in the present pass. When the scale \(j\) is processed, there are no center marks of smaller scales. If \((v',j)\) is inserted in the same pass, then \(v\) and \(v'\) have the same color, so \(d(v,v')>R_j\). If \((g,j)\) is any mark of scale \(j\) that was present before the pass, then also \(d(v,g)>R_j\). In both cases the holes have a distance greater than \(R_j-2D_j\geq L_j\). Thus equal scales are separated as required.

Now let \((g,l)\) be a center mark with \(l>j\), and suppose that \(d(vA_j,gA_l)\leq L_j\). Then \(d(v,gA_l)\leq T_j\), and by the translated form of (15) for the scale \(l\) there is a \((u,j)\in\Lambda_l\) with \(d(v,gu)\leq R_j\). The mark \((gu,j)\) was inserted together with \((g,l)\). This contradicts the choice of \(v\). So a conflict with a higher center mark is impossible.

It follows that the holes of the center marks are pairwise disjoint. The hole of a descendant is contained in the hole of its center mark.

Now consider two different marks that are not both center marks. If they lie inside two different center marks, or one of them lies inside a center mark and the other one is another center mark, then their holes are contained in the holes of these two center marks, and (M2) follows from the separation of the center marks, because the numbers \(L_i\) do not decrease. If they lie inside the same center mark \((v,l)\), then they are the translates by \(v\) of two marks of the witness of scale \(l\). This witness belongs to \(Y_{l-1}\), so (M2) holds for these two marks, and hence for their translates. If one of them is the center mark \((v,l)\) and the other one lies inside it, then the first alternative of (M2) holds.

At each fixed site every step of this procedure is decided by finitely many clopen tests on \(b\), for the colors, the admissible sites and the marks that are present in a bounded part of \(\Gamma\). There are finitely many steps. So the choice is continuous, and it is equivariant.

**Labels and flows.** Let \(b\in B\), and let marks be given as in (17). We use the prescribed labels wherever a pattern requires them and a fixed zero sequence elsewhere. So for \(k\leq n\) the label \(c_k(v)\) is prescribed if \(v\) lies in the hole of a mark of a scale \(j\) with \(k\leq j\leq n\). Two such marks prescribe the same label. For by (M2) one of them, \((g,i)\), lies inside the other one, \((g',j)\), and the pattern of scale \(j\) was copied from a witness in \(Y_{j-1}\) in which \((g'^{-1}g,i)\) is a mark, so that by (M1) this witness has the labels of the pattern of scale \(i\) on the smaller hole.

The labels depend continuously on \(b\). Only centers within the largest diameter of the finitely many shapes can prescribe a label at a given site, and these are finitely many clopen tests. Section 7.1 supplies flows of all families for every such choice of marks and labels. If we let \(M_j\) be empty for \(j>n\), we get a point of \(Y_n\). So \(Y_n\neq\varnothing\), and the construction can go on.

These choices need not agree from one stage to the next. We choose marks and labels continuously at each finite stage and obtain the limit by compactness.

**The limit.** Consequently \(Y=\bigcap_nY_n\) is a nonempty closed invariant set. The action on \(Y\) is minimal. For let \(y\in Y\), and let a cylinder meet \(Y\). The cylinder occurs infinitely often in our sequence. So there is a step \(n\) at which it is the \(n\)-th member, its marker indices are below \(n\), and its label and flow indices are at most \(n\). It meets \(Y_{n-1}\), so it is the set that was taken at this step. By minimality of \(B\) and openness and nonemptiness of \(E_n\), there is an admissible site at scale \(n\). By (M3) there is a center \(g\in M_n\) within \(R_n\) of it. By (16) the translate \(g^{-1}y\) belongs to the cylinder. Hence every orbit in \(Y\) is dense in \(Y\).

## 7. A common Borel action

### 7.1. Completing all the rows

Fix \(k\geq1\). At stage \(n\) use only marks of scales \(j\leq n\), ignoring all higher scales. Assume admissibility, the presence of all listed descendants and (M2)–(M3). In the limit require these conditions at every finite stage. Here the marks are part of the input. They need not have been selected continuously from \(b\). Write \(P=P_{k,n}\) or \(P=P_k\), respectively.

**The prescribed values.** Every mark \((g,j)\) with \(j\geq k\) prescribes the values of the \(k\)-th family at all edges that meet its hole. These required values are compatible. To see this, let an edge meet the holes of two different marks \((g,i)\) and \((g',j)\) with \(k\leq i\leq j\).

The distance of these holes is at most \(1\). So by (M2) the first mark lies inside the second one, and the two marks that prescribe an edge are nested.

The pattern of scale \(j\) was copied from a witness in \(Y_{j-1}\) in which \((g'^{-1}g,i)\) is a mark. By (M1) this witness has the values of the pattern of scale \(i\) at all edges that meet the smaller hole. So the larger pattern came from a witness that satisfies the smaller one, and the two marks prescribe the same value. This argument uses just pairs of marks of finite scales, so it also applies in the limit, even for an infinite increasing chain of marks.

The divergence equations hold at all vertices of \(P\). For let \(v\) belong to the hole of a mark \((g,j)\) with \(j\geq k\). Then all edges at \(v\) meet this hole. By (E2) they are the translates of the edges at \(g^{-1}v\) for the base point of the witness of scale \(j\), and they have the values of this witness. The witness satisfies the divergence equation at \(g^{-1}v\). Membership in \(P\) and the prescribed values are Borel functions of the point, since they can be read at the first scale that gives a prescription. At a finite stage they depend continuously on the point.

**The completion.** We give a Borel equivariant rule for the values at the other edges. In Case II the following is done separately for each copy, and a vertex then means a vertex \((v,i)\) of the copy, which is said to be outside \(P\) if \(v\notin P\). Set the fixed edges with both ends outside \(P\) to zero. Call an arrow *variable* if it is not a loop and both of its ends are outside \(P\). So all values are determined except those at the variable arrows.

For a vertex \(v\) outside \(P\) let \(r(v)\) be the required divergence less the divergence of the prescribed values at \(v\). Only the edges between \(v\) and \(P\) contribute to the latter. By (14) and the remark after it there are at most \(h\) of them, and their values are at most \(C=C_k\) in absolute value. The required divergence is \(k\leq C\) in Case I and \(q\) or \(q+1\) in Case II, where \(C=1\). So
\[
|r(v)|\leq (1+h)C\quad\text{in Case I},\qquad
|r(v)|\leq q+1+h\quad\text{in Case II}.
\]
By (9) exactly \(D_*\ell\) arrows begin at \(v\), at most \(\ell\) of them are loops, and at most \(h\) lead into \(P\). So the number \(n(v)\) of the variable arrows that begin at \(v\) is at least \(D_*\ell-\ell-h\). At most \(\ell\) variable arrows end at \(v\).

Reserve the first outgoing variable arrow at each exterior vertex in order of its label. Prescribe on it any bit \(\alpha(v)\in\{0,1\}\). For the canonical choice take all bits zero. We keep the freedom to choose the bits for a later argument.

Write \(\phi\) for the values on the remaining variable arrows and \(I(v)\) for the incoming sum over *all* variable arrows, including reserved ones. The remaining \(m(v)=n(v)-1\) outgoing values must sum to \(t(v)=r(v)+I(v)-\alpha(v)\). Since \(|I(v)|\leq\ell C\), Section 4.2 gives
\[
 |t(v)|\leq(q+1+h+\ell+1)C
 \leq(D_*\ell-\ell-h-1)C\leq m(v)C.
\]
Start the \(m(v)\) entries at \(-C\) and allocate \(t(v)+m(v)C\) unit increments in order of label, up to \(2C\) per entry before moving to the next. For example, when \(C=2\), four entries of sum \(1\) are obtained from nine increments, giving \((2,2,-1,-2)\). Each entry is nondecreasing in the target sum. Let \(\Theta(\phi)\) denote this simultaneous update at the exterior vertices, keeping the reserved bits fixed.

The map \(\Theta\) is order preserving. For if \(\phi\leq\phi'\) on the remaining arrows, then the incoming sums and the desired sums for \(\phi\) are at most those for \(\phi'\). Let \(\phi^0\) have the value \(-C\) everywhere, and let \(\phi^{i+1}=\Theta(\phi^i)\). Then \(\phi^0\leq\phi^1\), and so \(\phi^i\leq\phi^{i+1}\) for all \(i\). The values are integers between \(-C\) and \(C\). So each coordinate stabilizes. Let \(\phi^\infty\) be the limit. An update of the value at an arrow reads only the finitely many values at the variable arrows that end at its beginning. So \(\Theta(\phi^\infty)=\phi^\infty\).

At a fixed point of \(\Theta\) the sum of the values at the variable arrows that begin at \(v\) is \(r(v)+I(v)\) for every vertex \(v\) outside \(P\). So all divergence equations hold. With all reserved bits zero the rule commutes with the translations, and \(\phi^\infty\) is a Borel function of the point as a pointwise limit of Borel functions. We have proved the following.

(18) *For every base point with marks as above there is a flow of the \(k\)-th family that has the prescribed values at all edges that meet \(P\). It can be chosen by a Borel equivariant rule.*

More generally every assignment of the reserved bits has a completion. No continuity of the limit in the input is claimed.

### 7.2. Which data survive projection?

Let \(R\) retain just \(b\) and the sets \(M_j\) from \(Y\). For \(J\subseteq\mathbb N_+\), let \(X_J\) retain these, *all* the labels \(c_k\), and the flows \(f_k\) for \(k\in J\). Thus \(Y=X_{\mathbb N_+}\), and \(X_\varnothing\) still has the labels. Denote the projections to \(R\) by \(\pi_J\), the projections from \(Y\) by \(\rho_J\), and use \(X_{J,n}\) for the corresponding projection of \(Y_n\).

For fixed base and marks the only restrictions on labels are their prescribed values, precisely on \(P_k\) for label \(k\). Each retained flow must separately have the prescribed incident values and satisfy its own equations and bounds. These conditions suffice, because (18) supplies every omitted row. The same description holds at stage \(n\) with \(P_{k,n}\).

Take a pair in the fiber product of Theorem B(d). It agrees on the base, the marks, all labels and every flow in \(I\cap J\). Keep the first point's rows in \(I\) and the second point's rows in \(J\setminus I\). Each row still satisfies its own conditions, so this gives a point of \(X_{I\cup J}\). Projecting back to \(I\) and \(J\) recovers the pair. Conversely those two projections determine every coordinate of a point of \(X_{I\cup J}\). The projection to the pair is therefore a continuous equivariant bijection from a compact space to a Hausdorff space, hence a homeomorphism. This proves Theorem B(d).

All limit spaces just defined are minimal as factors of \(Y\). They map to \(B\), hence are free and have no \(H\)-invariant probability. In the exact case they are topologically amenable by pulling back the probability maps from \(B\). They are infinite by freeness. If a point were isolated, its orbit would be open, and its closed invariant complement would be empty by minimality. Compactness would then make this discrete orbit finite. Thus all are Cantor spaces.

### 7.3. Encoding the flows

Fix \(J\). We construct Borel injections over \(R\) in both directions between \(A=X_\varnothing\) and \(L=X_J\). From \(A\) to \(L\), the map \(u\) adds the canonical completions (18) of all rows in \(J\).

For the reverse injection \(w:L\to A\), do the following simultaneously for every \(k\in J\). At each vertex \(v\notin P_k\) put before \(c_k(v)\) a binary word of a fixed length that codes the values of \(f_k\) at the coordinates of the \(k\)-th family at \(v\), in a fixed order. These are the coordinates for the edges of \(G\) at \(v\) and for the arrows that begin at \(v\) in Case I, and those for the lifted fixed edges and the lifted arrows that begin at the vertices \((v,i)\) in Case II, for both copies and every layer. In this tuple use zero in the places of the loops and of the edges that meet \(P_k\). Index the whole finite alphabet of tuples once and for all. The word has one bit per tuple and a single one at the index of the resulting tuple. Leave all labels at the vertices of \(P_k\) unchanged. Delete the flows after encoding them. The output belongs to \(A\) since no label is changed at a site where it is prescribed.

![On protected sites labels are fixed. On exterior sites a finite prefix records the free flow coordinates.](figures/coding.png)
*Figure 4. The marks determine where the prefix is present. At a protected site the marks already give every incident edge value.*

The new point determines the original point \(x\in L\). For the base point and the marks determine the set \(P_k\), the vertices at which a word has to be removed, the length of the word, and the prescribed values of \(f_k\) at the edges that meet \(P_k\). Every other edge that is not a loop has both ends outside \(P_k\), and its value is among those that are coded at one of its vertices. So decoding recovers all unprescribed values and the original labels. This argument applies separately to each \(k\in J\). Even when \(J\) is infinite there is only one prefix per affected label. All coordinate rules are Borel and equivariant. Both spaces are standard Borel, so the Borel injection theorem gives Borel images and Borel inverses on those images.

For completeness put \(A_0=A\setminus w(L)\), \(A_{i+1}=w(u(A_i))\), and \(A_*=\bigcup_{i\geq0}A_i\). These sets are Borel and invariant. Use \(u\) on \(A_*\) and \(w^{-1}\) elsewhere. Indeed \(A_*=A_0\cup w(u(A_*))\) disjointly, so \(A\setminus A_*=w(L\setminus u(A_*))\). This proves bijectivity, with Borel inverse. Both branches preserve \(R\).

### 7.4. Where all choices disappear

For fixed \(k,v\) the condition \(v\in P_k\) is open in \(R\). It is a union of tests for particular marks. To prove density, take any nonempty relative cylinder of \(R\). Schedule just those base and mark tests at a step \(n\) larger than all their indices, with \(n\geq k\) and \(n\geq d(1,v)\). Such a step occurs because the cylinder has a lift to \(Y\) and is repeated infinitely often. A point of \(Y\) has some mark of scale \(n\) by (M3) and minimality of \(B\). Translate its center to \(1\). By (16) the result meets the cylinder. Its hole \(A_n\) contains \(v\) by the ball requirement in Section 6.1.

Intersect these open dense sets over \(k,v\). The Baire category theorem gives a dense \(G_\delta\) set \(D\subseteq R\), invariant since the condition is that every \(P_k\) equals \(\Gamma\). On \(D\) all labels and edge values are prescribed, so each \(\pi_J\) has exactly one lift. Conversely if \(v\notin P_k\), one may change \(c_k(v)\) freely, even in \(X_\varnothing\). Thus \(D\) is exactly the singleton-fiber locus for every \(J\).

The projection is a closed map by compactness. Its restriction to the full preimage of \(D\) is still closed, so the continuous bijection there is a homeomorphism. More precisely, for an open neighborhood of a unique lift, the image of its closed complement is compact and misses the base point. The complement of that image is a neighborhood whose whole preimage lies in the original neighborhood. An identification over \(R\) and its inverse are therefore continuous at these lifts. The transported topologies have the same neighborhood filters there. This completes Theorem B(b).

### 7.5. Where a single row can still vary

We need the opposite phenomenon at just one point. The compact sets
\[
 Y_n\cap\{1\notin P_{1,n}\}
\]
decrease with \(n\). Each is nonempty. Indeed if all vertices were protected, a component of \(G_b\) would be finite by (14), nonempty and have empty boundary, contradicting the expansion in Section 4.2. Translate an exterior site to \(1\). Membership at each finite stage is a finite mark test, so compactness gives a point of \(Y\) with \(1\notin P_1\). Since \(P_k\subseteq P_1\), the same point works for all \(k\).

Fix its base, marks and labels. For any one \(k\) use the two choices of a reserved bit at the identity in Section 7.1, choosing one copy and one layer in Case II. Complete that row and leave every other row unchanged. We obtain two points of \(Y\) differing only in row \(k\).

Now let \(T:X_I\to X_J\) be any continuous map over \(R\). The maps \(T\rho_I\) and \(\rho_J\) agree above \(D\) by uniqueness. This part of \(Y\) is dense by invariance and minimality. Hence \(T\rho_I=\rho_J\) everywhere. For \(k\in J\setminus I\) the two points just constructed contradict this equality. If \(J\subseteq I\), deletion works and surjectivity of \(\rho_I\) gives uniqueness. This proves Theorem B(c), even without assuming equivariance of \(T\).

## 8. The period reduces to a finite test

By (11), every \(k\in J\) annihilates the class of \(1\) on \(X_J\). So does every integer combination of such \(k\). We must prove the converse.

Suppose a constant \(a\) is a sum of differences on \(X_J\). Pull one of the functions back to \(Y\), calling the result \(u\). For finite \(F\subseteq J\) the open sets
\[
 \{(y,z):\rho_F(y)\ne\rho_F(z)\}\ \cup\ \{(y,z):u(y)=u(z)\}
\]
cover \(Y\times Y\). Indeed, if every finite projection agrees, all common data and every row of \(J\) agree. Take a finite subcover and the union of its row sets. Then \(u\) is constant on the fibers of this finite projection and factors continuously through it since the projection is a compact surjection onto a Hausdorff space. Taking unions for sums and negatives gives one finite \(F\subseteq J\) for the equation. Equivariance and surjectivity give the equation on \(X_F\). By (1), \(X_F=\bigcap_n X_{F,n}\) and the equation holds on some \(X_{F,n}\). It holds at every later stage by restriction.

First consider the empty set of rows. At stage \(n\), use (17) for the marks through scale \(n\) and take all later marks empty. For each \(k\), give \(c_k\) its prescribed values on \(P_{k,n}\) and the zero sequence elsewhere. For \(k>n\) this set is empty. These choices are equivariant and continuous in \(b\). Indeed, at a fixed site only finitely many centers of scales at most \(n\) can prescribe its label, and each mark test is clopen.

The base, marks and labels are exactly the coordinates retained in \(X_{\varnothing,n}\). They satisfy the description in Section 7.2. The role of (18) is to guarantee a lift to \(Y_n\) for each such point. We need no continuous choice of those lifts. We now have a continuous equivariant section \(B\to X_{\varnothing,n}\) of the base projection. An equation for a constant pulls back along this section to \(B\), where only zero is possible. Thus \(X_{\varnothing,n}\) has infinite period for every \(n\), and (1) gives the same conclusion for \(X_\varnothing\).

If \(F=\varnothing\), it follows that \(a=0\). Otherwise increase \(n\) so that \(n\geq\max F\). It remains to prove the following.

(19) *For each finite nonempty \(F\) and \(n\geq\max F\), every constant that is a sum of differences on \(X_{F,n}\) is divisible by \(\gcd F\).*

This will imply \(d(J)\mid a\), since \(d(J)\) divides the gcd of any nonempty finite subset. The converse proved at the start of this section will then give exactly the required period. The point of (19) is that no uniform continuous choice of flows on the limit is needed.

## 9. Case I. Repairing several rows on one space

Let \(H\) have one end. We construct, for every \(d\mid k\) and every \(n\), continuous equivariant maps
\[
 B\times Z_d\longrightarrow X_{\{k\},n}
\]
over \(B\). The marks and labels will depend only on \(b\in B\) and be the same for all pairs. Therefore if \(d=\gcd F\), the maps for \(k\in F\), evaluated on the *same* \((b,z)\), combine to give a map to \(X_{F,n}\) by Section 7.2. Its domain has period \(d\) by property (ii) of Section 3. Pulling back any equation for a constant gives (19).

We give the details of the repairs because a separate choice of marks for each divisor would break this argument. Throughout this section the letter \(d\) by itself denotes a divisor. The notation \(d(v,w)\) still denotes distance.

There is a timing issue in this construction. After choosing \(A_n,\Lambda_n,E_n,L_n\) we first study the effect of installing just one new mark. This gives uniform bounds for the changes it requires and for the paths available afterward. Only then do we choose \(R_n\) and install many marks. Nothing defining the witness at step \(n\) uses \(R_n\). It first enters the choice of later shapes through \(w_n,Q_n\).

### 9.1. Paths available for a correction

By (9) and \(H=\langle S\rangle\), the components of \(G_b\) are the cosets \(vH\), as in the fixed graph \(G\). By the finite-cut characterization of one end used in [P5, §14.1], every cut of a coset into two infinite parts has infinitely many crossing edges already in \(G\).

Consider values of absolute value at most \(C_k\) at the coordinates of the \(k\)-th family, and a path in \(G_b\). The flow of an edge in the direction of travel is \(f(v,w)\) for an edge of \(G\) from \(v\) to \(w\). For an arrow it is its value if the path follows the arrow, and minus its value otherwise. Let \(P\subseteq\Gamma\). A *free path* is a path outside \(P\) on which every traversed edge has a flow strictly less than \(C_k\) in the direction of travel. If we raise the flow by \(1\) in the direction of travel along a free path without repeated vertices, then the bound \(C_k\) remains true, the divergence increases by \(1\) at the first vertex and decreases by \(1\) at the last one, and it does not change elsewhere.

Call an oriented traversal of a single edge of such a path a free pair, keeping its edge identity for parallel edges. Consider the following condition.

(20) *If \(Q\) is a component of \(G_b\), and if \(Q\setminus P\) is divided into two infinite sets \(U\) and \(U'\), then there are infinitely many free pairs \((v,w)\) with \(v\in U\) and \(w\in U'\).*

By local finiteness, infinitely many such pairs exist exactly when their initial vertices escape every finite set. This condition remains true if \(P\) is changed at finitely many points and \(f\) at finitely many pairs. In fact, move the finitely many changed vertices to either side of the old partition. This loses only finitely many crossing edges by local finiteness.

(21) *Let the connected components of the graph that \(G_b\) induces on \(P\) have at most \(m\) points. Suppose that for some \(p\) there is a free path with at most \(p\) edges from \(v\) to \(w\) whenever \(v,w\notin P\) and \(d_{G_b}(v,w)\leq m+1\). Then (20) holds, and for all \(t\geq1\) and all \(v,w\notin P\) with \(d_{G_b}(v,w)\leq t\) there is a free path from \(v\) to \(w\) with at most \(pt\) edges.*

Let \(\tau(x)=x\) off \(P\). For each component of \(P\) choose one neighbor outside it and send the whole component there. Such a neighbor exists by the positive lower bound on outgoing arrows from a nonempty finite set in Section 4.2. We have \(d_{G_b}(x,\tau(x))\leq m\), by taking a simple path inside the component followed by the exit edge. For adjacent \(x,x'\) their images coincide if both are protected. Otherwise \(d_{G_b}(\tau(x),\tau(x'))\leq m+1\). Thus each step of a path of length at most \(t\) gives a free path of length at most \(p\) between the images. Concatenation proves the bound \(pt\), since the two exterior endpoints are fixed.

Let \(Q\), \(U\) and \(U'\) be as in (20). By the one-end property just proved, applied to the sets of all \(x\in Q\) with \(\tau(x)\in U\) and with \(\tau(x)\in U'\), there are infinitely many edges \(\{x,x'\}\) with \(\tau(x)\in U\) and \(\tau(x')\in U'\). For each of them a free path with at most \(p\) edges leads from \(\tau(x)\) to \(\tau(x')\), and it contains a free pair \((v,w)\) with \(v\in U\) and \(w\in U'\). Since \(d_{G_b}(x,v)\leq m+p\), we get infinitely many different pairs in this way.

### 9.2. Balancing the defects

(22) *Let \(P=P_{k,n}\) for marks to which (14) applies. Let \(f\) give integers of absolute value at most \(C_k\) to the coordinates of the \(k\)-th family such that (20) holds, the divergence differs from \(k\) only at finitely many vertices, all of them outside \(P\), and the sum of the numbers \(k-\mathrm{div}f(v)\) over every coset \(vH\) is \(0\). Then there is a flow \(f'\) of the \(k\)-th family that differs from \(f\) only at finitely many edges, all of them with both vertices outside \(P\). For every such \(f'\) any two vertices outside \(P\) in the same coset \(vH\) are joined by a free path.*

**Proof.** Write \(C=C_k\). On an arrow we write \(f(v,w)\) for its value in the indicated direction. Sum separately over parallel edges. By (14),
\[
 C(|\partial U|-2e(U,P))\geq C\lambda'|U|,\qquad C\lambda'>k .
\]

Let \(\beta(v)=k-\mathrm{div}f(v)\). For a nonempty finite set \(U\subseteq\Gamma\setminus P\) let \(c(U)\) be the sum of the numbers \(C-f(v,w)\), and \(c'(U)\) the sum of the numbers \(C-f(w,v)\), over all pairs of neighbors with \(v\in U\) and \(w\notin U\cup P\). Sum the divergence over \(U\). The internal terms cancel. Add \(c(U)\) to the boundary sum. Every boundary edge going outside \(U\cup P\) now contributes \(C\) and every edge going into \(P\) contributes at least \(-C\). Hence
\[
 c(U)-\sum_{v\in U}\beta(v)
 \ge C\bigl(|\partial U|-2e(U,P)\bigr)-k|U|
 \ge (C\lambda'-|k|)|U|>0 .
\]
The argument uses only the bound on \(|k|\), so apply it also to \(-f,-k\). This changes \(c\) to \(c'\) and \(\beta\) to \(-\beta\). We obtain
\[
c(U)>\sum_{v\in U}\beta(v),\qquad c'(U)>-\sum_{v\in U}\beta(v).
\tag{23}
\]
Let \(Q\) be a component of \(G_b\), let \(v\in Q\setminus P\), let \(U\) be the set of all points that can be reached from \(v\) by free paths, and let \(U'=Q\setminus(P\cup U)\). No free pair leads from \(U\) to \(U'\).

Assume that all defects on \(U\) are nonnegative. Then \(U\) must be infinite, since otherwise \(c(U)=0\) contradicts (23). By (20) the set \(U'\) is finite. If it were nonempty we would have \(c'(U')=0\), so by (23) its defect sum would be strictly positive. This is impossible since the sum over \(Q\) is zero and the protected vertices have zero defect. Thus \(U'\) is empty and every defect on \(U\), in particular \(\beta(v)\), is zero.

It follows that whenever \(\beta(v)>0\) some \(w\in U\) has \(\beta(w)<0\). Take a free path from \(v\) to such a \(w\). We can transfer one unit from \(v\) to each successive vertex, keeping a separate choice of changes for each vertex reached. Start with no changes at \(v\). At the next edge, if its value is still the original one in the transfer to the current vertex, raise it by one and lower the reverse value by one. If the edge has already changed, its other endpoint has already occurred, so use the transfer saved for that vertex. A loop needs no change. This induction uses only edges of the traversed prefix. At \(w\) it gives a finite change away from \(P\) decreasing \(\beta(v)\) by one and increasing \(\beta(w)\) by one. Then \(\sum|\beta|\) decreases by \(2\), and all hypotheses remain true. After finitely many steps no positive defect remains. The zero sum on each coset then forces every defect to vanish, and we have the desired flow.

Now let \(f'\) be any such flow. The finite changes preserve (20). All defects are zero, so the same argument gives \(U'=\varnothing\) for every starting vertex outside \(P\). \(\square\)

### 9.3. One insertion

Let \(m_n=\max(1,|A_1|,\ldots,|A_n|)\). By (14) the components of \(P_{k,n}\) have at most \(m_n\) points. We require (M4) in the following form, simultaneously for every pair \((k,d)\) with \(d\mid k\).

(M4) There is a number \(p_n\) such that for all \((b,z)\in B\times Z_d\) the following holds for the marks and the flow of the image point. Any two points outside \(P_{k,n}\) whose distance in \(G_b\) is at most \(m_n+1\) are joined by a free path with at most \(p_n\) edges.

By (21) this gives (20), and for every \(t\geq1\) it gives free paths with at most \(p_nt\) edges between any two points outside \(P_{k,n}\) whose distance in \(G_b\) is at most \(t\).

**The first maps.** For \(n=0\) there are no marks, and all labels are zero. The flow for \((b,z)\) has the values of \((k/d)\varphi^d(z)\) at the edges of \(G\) and the value zero at the arrows. Its divergence is \(k\). Every edge is free in both directions by the strict initial bound \(|(k/d)\varphi^d(z)|<C_k\). So (M4) holds with \(p_0=2\). For \(k>n\) we keep this initial flow at stage \(n\). There are no protected vertices for these \(k\), and (M4) holds for them with the bound \(m_n+1\). So at each stage only the finitely many pairs with \(d\mid k\leq n\) have to be changed.

**A single insertion.** At every stage use the marks of Section 6.3, fixing the coloring once for each radius. Suppose we have reached stage \(n-1\) and have chosen the new shape, list, pattern, admissibility set and \(L_n\). We may take a provisional \(R_n\) as in Section 5.3 and increase it later, adjusting \(Q_n\) accordingly.

For \(b\in E_n\) start with the single center \((1,n)\) and its descendants. Run the passes of Section 6.3 for \(n-1,\ldots,1\) with exactly the same colorings as before. The argument there gives admissibility, the lists, (M2) and covering at all the lower scales. Indeed, for this check alone we could restrict the admissible base points at scale \(n\) to \(\{b\}\). Freeness leaves just the site \(1\) at that scale, and (15) still holds there. Continuity on \(E_n\) follows directly from the lower passes, since the starting center is fixed.

We need a uniform bound on how far the effect of the starting centers can extend. Compare two runs of the lower passes at the same \(b\), with different sets of starting centers of scale \(n\). An empty starting set gives the marks of stage \(n-1\). Put \(D_{\max}=\max_{i\leq n}D_i\). A center mark determines all its descendants directly from its list, and their centers are within \(D_{\max}\) of it. At scale \(j<n\) first exclude sites within \(R_j\) of a descendant of scale \(j\) already present. To test this exclusion at a site it suffices to know the higher center marks within \(R_j+D_{\max}\) of it.

For this fixed coloring let \(b_j^*\) bound the radius needed to decide the greedy choice from the remaining eligible sites. Such a bound exists since each color pass looks only \(R_j\) farther and there are finitely many colors. Thus, to decide the new center marks on a ball, it suffices to know the higher center marks on the ball enlarged by \(b_j^*+R_j+D_{\max}\). Iterating and allowing \(D_{\max}\) each for descendants and their holes gives the bound
\[
 r_*=2D_{\max}+\sum_{j<n}(b_j^*+R_j+D_{\max}).
\]
If the two starting sets agree within \(r_*\) of \(x\), the runs agree on every mark whose hole contains \(x\). This bound is independent of \(R_n\).

Use the prescribed labels wherever required and zero elsewhere. Fix a pair \(d\mid k\leq n\). Write \(f\) for its old flow, taking the initial flow when \(k=n\), and \(P^-,P^+\) for the protected sets before and after the single insertion. On every edge meeting \(P^+\) put the value prescribed by any new or retained mark of scale at least \(k\) whose hole meets that edge. Keep \(f\) on the remaining edges. Call the result \(f_1\). By Section 7.1 the prescriptions agree, the bound \(C_k\) holds, and the divergence on \(P^+\) is \(k\). Formal loops keep value zero.

The possible changed centers lie in the finite ball of radius \(r_*\) about \(1\), since each center lies in its own hole. Around each such site take a ball of radius \(1+\max_{i\le n}(L_i+R_i+D_i)\), using the provisional \(R_n\). Their union contains every changed hole and all its neighbors. Hence it contains the changes of protection, both ends of every changed edge and every defect of \(f_1\). All defects lie outside \(P^+\). They sum to zero on each coset, since a changed edge contributes opposite changes at its endpoints.

By (M4) and (21), condition (20) holds for \(f\) and \(P^-\). It survives the finite changes, so by (22) we can correct \(f_1\) by a finite change away from \(P^+\). Every resulting flow admits free paths between all unprotected points in the same coset.

To choose one continuously, name both traversals of each edge, including the formal loops. An arrow is named by its original source, label and direction of traversal. These names and the reversal of names stay fixed as \(b\) varies. Enumerate all finitely supported integer functions on the names. Add to \(f_1\) the first one that gives a flow \(f'\) within the bound, with opposite values on reverse traversals, changing neither loops nor edges meeting \(P^+\).

For a fixed candidate these tests are clopen on \(E_n\times Z_d\). Only its support, the reverse traversals and the divergence at the possible defects and endpoints need checking. The endpoints, incident traversals, protection and values in each such test are locally constant. The least successful index is therefore locally constant. Compactness gives a finite range, so \(f'\) is continuous and all changes have uniformly bounded support. Choose \(\rho\geq r_*\) large enough to include both endpoints of every change from \(f\) to \(f'\) in the ball about \(1\).

For any fixed \(v,w\) in the same coset, the set where both are outside \(P^+\) is compact. A specified finite free path is a clopen test there. By (22) these tests cover the set, so a finite subcover bounds the length of a free path for this pair.

### 9.4. Making the insertions simultaneously

For an admissible center \(g\) translate \((b,z)\) by \(g^{-1}\), do the single insertion at \(1\), and translate back by \(g\). The old maps are equivariant, and the fixed colorings commute with translations. Thus the lower passes in this calculation are exactly those starting with \(g\) at \(b\).

Put \(t=m_n+1\). For the moment work with one pair \(d\mid k\leq n\), allowing all path and support bounds to depend on this pair. Let \(p\) be its previous bound in (M4) multiplied by \(t\). By (21) this suffices at the old stage for distances in \(G_b\) up to \(t\). After one insertion at \(1\), take a bound \(p'\) for such pairs of unprotected vertices \(v,w\) with \(d(1,v)\leq\rho+p+t\). Indeed \(d(1,w)\leq\rho+p+2t\), so we can take the maximum of the bounds just proved over finitely many pairs in the same coset.

Require
\[
 R_n>2\rho+\max\bigl(L_n,\ 2\max_{j<n} R_j,\ p+p'+2t\bigr),
\]
with empty maximum zero. Take the largest of the provisional radius and the integer lower bounds so obtained for all \(d\mid k\leq n\). Neither the old construction nor the single insertions use the new radius.

Now run Section 6.3 through all \(n\) scales. This gives (17), with the same marks and labels for all pairs. The chosen top centers have pairwise distances greater than \(R_n\). For our fixed pair the balls of radius \(\rho\) around them are disjoint and no edge joins two of them. At a point of such a ball the starting set agrees within \(r_*\) with the singleton consisting of its center. Outside all the balls it agrees within \(r_*\) with the empty set. Hence every mark covering the point, and in particular its protection, is exactly as in the corresponding single insertion or old stage.

At a vertex inside one ball use the translated single flow for all traversals starting there. Outside the balls use the old flow. Divergence, the bound and the loop condition follow at once. At an edge leaving a ball the reverse traversal starts outside, where the single flow already agrees with the old one. Thus the values are antisymmetric everywhere. Check a prescription from an endpoint in the prescribing hole, reversing the traversal if necessary. There it holds by agreement of the covering marks and the corresponding flow. The rule is equivariant and continuous, since at a fixed vertex there are only finitely many possible centers to test.

To check (M4), let \(v,w\) be outside the new protected set with \(d_{G_b}(v,w)\leq t\). If \(v\) is farther than \(\rho+p+t\) from every top center, nothing has changed within \(p+t\) of \(v\). Both vertices were unprotected and an old free path of length at most \(p\) still works.

Otherwise \(d(v,g)\leq\rho+p+t\) for some top center \(g\). Both vertices are within \(\rho+p+2t\) of \(g\), outside all other balls. They are unprotected for the insertion at \(g\) alone. Translating to \(1\) and back gives a free path for that insertion of length at most \(p'\). Every vertex of the path is within \(\rho+p+t+p'\) of \(g\), hence farther than \(\rho\) from every other center. Protection and all traversed values are unchanged from the single insertion, so the path is free.

Take \(p_n\) to be the maximum of \(t\) and the bounds \(\max(p,p')\) for the finitely many pairs. The initial flows still suffice for \(k>n\). This proves (M4) and completes the simultaneous construction, giving (19) in Case I.

## 10. Case II. Following one ray in two forests

Suppose now that \(H\) is free of rank two. Fix \(F,n\) as in (19). Take the continuous marks over \(B\) of (17) with no future marks, and the prescribed labels, zero elsewhere. We will construct a compact space mapping to \(X_{F,n}\) by choosing ends of trees. Here is the precise result about such choices that we need.

### 10.1. The input from the companion paper

Let a countably infinite group act freely on a compact zero-dimensional space \(B\). Over \(b\in B\) let a directed graph have active vertices among \(\Gamma\times L\) with \(L\) finite and nonempty. Translation acts on the first coordinate. Require that activity and presence of each edge are clopen conditions on \(b\), that the family is equivariant, and that there are finitely many possible edge orbits. Assume that the underlying undirected graph is a forest, with each present edge oriented once. At each active vertex \(z\) let there be \(r_z+1\geq2\) outgoing edges. Put \(r_z=0\) at inactive vertices.

Every component of the given forest has a ray. Start at any active vertex and keep following outgoing edges. At each step the preceding edge points into the current vertex, and a return to an earlier vertex would create a cycle. This argument also applies when the forest consists only of the edges retained in Section 10.2.

Let \(\Omega\) consist of the base point and one end in each component. An end is a direction to infinity in the tree, represented by rays that eventually coincide. On a present directed edge \(e\) put a bit \(p_e=1\) when the chosen end is on the side of the initial vertex, and zero otherwise. Absent edges receive zero. At an active vertex the unique edge leading toward the chosen end either begins there, giving one zero outgoing bit and no incoming ones, or ends there, giving all outgoing bits one and just one incoming one. Thus
\[
 \sum_{e\text{ out of }z}p_e-\sum_{e\text{ into }z}p_e=r_z .
\]
Conversely, orient each present edge toward the side indicated by its bit, reversing the given orientation for bit one. At an active vertex \(z\) the new outdegree is
\[
 (r_z+1)-\sum_{e\text{ out of }z}p_e+\sum_{e\text{ into }z}p_e=1.
\]
Following these new arrows gives a ray at each active vertex. For two neighbors one ray starts by going to the other vertex, so the rays have a common tail. Applying this along a finite path shows that all vertices of one component choose the same end. For each edge the ray at its new tail crosses to its new head and stays on that side, so the recovered end gives back its bit. This identifies \(\Omega\) with the bit assignments satisfying the displayed divergence equation and vanishing on absent edges. These are closed local conditions, so \(\Omega\) is compact.

The converse at the level of *all integer equations* is [P5, Lemma 7]. If a continuous integer function \(f\) on \(B\) pulls back to a sum of differences on \(\Omega\), then
\[
 [f]=\left[\sum_{l\in L}A(b,(1,l))\,r_{(1,l)}(b)\right]
 \quad\text{in } C(B,\mathbb Z)_\Gamma .
\tag{24}
\]
Here \(A\) is integral, continuous in \(b\) at each vertex, equivariant in the sense \(A(gb,gz)=A(b,z)\), zero at inactive vertices, and constant on each component of each forest. This is the main algebraic input from [P5]. The bit equation alone gives relations, but would leave open whether there are others.

### 10.2. Which edges to use

For each \(k\in F\) and \(p=q,q+1\), put the prescribed values on the edges meeting the lifted \(P_{k,n}\) and zero elsewhere. Call this partial assignment \(f^0\), suppressing \(k,p,b\). At \(z=(v,i)\) put
\[
 r_z=p-\mathrm{div} f^0(z).
\]
It is zero if \(v\in P_{k,n}\), by Section 7.1. Otherwise call \(z\) active. By (14) and the unique lift at a vertex,
\[
 p-h\leq r_z\leq p+h.
\]
Retain the first \(r_z+1\) positive fixed edges from \(z\) with active terminal vertex, in the order \(s_1,\ldots,s_m\). At most \(h\) are ineligible, and \(m-h\geq q+h+4\geq r_z+1\). At least two edges are retained at every active vertex. No extra arrow is retained.

Take the disjoint union over \(k,p\), so \(L\) consists of triples \((k,p,i)\) with \(i\) modulo \(k\). This is a forest by Section 4.3. There are finitely many layer and generator choices and the stage is finite, so activity, partial values and selections use finite clopen tests on \(B\). All choices commute with translation. Each retained edge joins active vertices, and both its endpoints lie in the same copy. Following retained edges alone therefore gives the rays used in Section 10.1. Finally, freeness of \(B\) ensures that no nonidentity element of finite order fixes a base point, the stabilizer hypothesis of [P5, Lemma 7]. Thus we may use (24).

Add the end bits of this forest to \(f^0\) on the selected edges. Each such edge had value zero, so the bounds hold. The bit equation supplies exactly the missing divergence. No prescribed value changes. Together with the marks and labels this gives a continuous equivariant map
\[
 \Omega\longrightarrow X_{F,n}
\]
by Section 7.2. If a constant \(a\) is a sum of differences on \(X_{F,n}\), its pullback to \(\Omega\) is one. Apply (24) with \(f=a\).

### 10.3. The coefficient is the same in different components

Fix \(k,p\). Write \(I(b)=1\) if the identity is outside \(P_{k,n}\), and zero otherwise. Write \(A_i(b)\) for \(A\) at \((1,k,p,i)\). At an active root at least \(q+1-h\) of the first \(q+1\) positive generators are selected. Indeed at least \(q+1-h\) in that prefix are eligible. We retain the *first* \(r_z+1\) eligible generators, and \(r_z+1\ge p-h+1\ge q+1-h\), so even if we stop within the prefix we retain the required number. Every selected edge preserves the coefficient. Equivariance now gives a finite implication on \(B\).

(25) *If \(I(b)=1\), then for each \(i\) at least \(q+1-h\) indices \(j\leq q+1\) satisfy*
\[
 I(s_j^{-1}b)=1,\qquad A_i(b)=A_{i+1}(s_j^{-1}b).
\]

Extend just \(I\) and the finitely many \(A_i\) to locally constant functions on \(\mathcal W\), by Section 2.1. The failure of (25) is clopen and misses \(B\). Hence it misses some \(B_t\) by compactness. We do not have to construct any forest on \(B_t\).

Take two points of \(B\) active at the root and fix the same initial layer \(i\) for both. In \(B_t\) take the two relatively clopen neighborhoods fixing \(I\) and the respective initial values of \(A_i\). By property (iii) of Section 3 choose \(\zeta,\zeta'\) in them whose translates eventually agree on each fixed finite test.

By (25) each point excludes at most \(h\) indices from the same set of \(q+1\) indices. At least \(q+1-2h=5\) indices therefore succeed for both. Choose one, translate both points by \(s_j^{-1}\), and advance the layer by one. Both new roots are active. Repeat. After \(u\) steps the two points are \(g_u^{-1}\zeta,g_u^{-1}\zeta'\), where \(g_u\) is the product of the \(u\) chosen generators in order. For example the first two steps give \(s_{j_2}^{-1}s_{j_1}^{-1}\zeta=(s_{j_1}s_{j_2})^{-1}\zeta\).

![Two choices follow a common sequence of positive generators and advance through the same layers.](figures/layers.png)
*Figure 5. Both paths advance one layer at every step. A positive word can return to layer zero without returning to the same group element.*

All \(g_u\) are distinct, since in the free subgroup the homomorphism sending each generator to \(1\in\mathbb Z\) takes \(g_u\) to \(u\). The finitely many extended coefficient functions have only finitely many clopen level sets on \(B_t\). By (iii) the two translates eventually agree on membership in all of them. In layer \(i+u\) their coefficients are therefore equal. Along each path the coefficient has remained equal to its initial value by (25). Hence the two original coefficients coincide.

This proves constancy on active roots of each layer. There is an active root for some \(b\), by (14), infinitude of the fixed trees and translation of the equivariant marks. Activity does not depend on the layer. At that point one successful edge in (25) identifies each layer constant with the next one. Call the common integer \(a_{k,p}\). By equivariance it works at every active vertex of this copy.

### 10.4. Summing the layers

Since \(r_z=0\) at inactive vertices, in (24) we can replace the coefficient by \(a_{k,p}\) throughout each copy. For that copy, (11) applied to \(f^0\) gives
\[
 \left[\sum_{i\in\mathbb Z/k\mathbb Z}r_{(1,i)}\right]
 =kp[1]-\left[\sum_i\mathrm{div}f^0(1,i)\right]=kp[1].
\]
Substituting the contribution of each copy into (24) gives
\[
 a[1]=\left(\sum_{k\in F}\ \sum_{p=q,q+1}kp\,a_{k,p}\right)[1]
 \quad\text{on } B.
\]
The class \([1]\) has infinite order on \(B\) by Section 3. Thus this is an equality of integers after removing \([1]\), and \(\gcd F\) divides \(a\). This proves (19) in Case II. By Section 8 the period formula is now proved in both cases. Together with Section 7 this proves Theorem B and hence Theorem A. \(\square\)

## 11. What the period detects

For \(I=\{6\}\) and \(J=\{10\}\) the fiber product over \(X_\varnothing\) has period two. Each singleton model rules out a gain of two copies. In the exact case one copy of the fiber product gives three, and no clopen rearrangement doubles it. The explanation for the latter is the lower bound just proved. Knowing the gains six and ten were possible would not by itself rule out a gain of one.

The same argument gives an example in the other direction. The models for \(\{2\}\) and \(\{6,10\}\) both have period two. Even for an exact group, where their copy relations are identical, neither maps continuously to the other over \(R\). The period records less than the coordinates needed for such a map.

Finally, the fiber product over \(R\) alone allows two independent choices of the common labels. It contains the image of \(X_{I\cup J}\) as its unique minimal subset. Indeed every nonempty closed invariant subset projects onto \(R\) by minimality. It must therefore contain the unique pairs above \(D\). Their closure is exactly the image of \(X_{I\cup J}\), since that image is compact and minimal. This explains why Theorem B(d) uses the full common projection.

## References

**[BO08]** Nathanial P. Brown and Narutaka Ozawa, [*\(C^\ast\)-Algebras and Finite-Dimensional Approximations*](https://doi.org/10.1090/gsm/088), Graduate Studies in Mathematics **88**, American Mathematical Society, Providence, RI, 2008.

**[CG24]** María Isabel Cortez and Jaime Gómez, [*Almost 1-1 extensions of Furstenberg-Weiss type and test for amenability*](https://arxiv.org/abs/2403.06982), arXiv:2403.06982v2 (2024).

**[Ele21]** Gábor Elek, [*Free minimal actions of countable groups with invariant probability measures*](https://arxiv.org/abs/1805.11149v3), Ergodic Theory and Dynamical Systems **41** (2021), no. 5, 1369–1389.

**[HZ26]** Yair Hartman and Tomer Zimhoni, [*Minimal Models for Free Quasi-Invariant and Stationary Actions*](https://arxiv.org/abs/2611.20055), arXiv:2611.20055 (2026).

**[LMW26]** Chunlin Liu, Xin Ma and Jianchao Wu, [*Groupoid strict comparison for ample groupoids: fiberwise supramenability and topological amenability*](https://arxiv.org/abs/2610.08511), arXiv:2610.08511 (2026).

**[Mel25]** Julien Melleray, [*Clopen type semigroups of actions on 0-dimensional compact spaces*](https://doi.org/10.4171/GGD/844), Groups, Geometry, and Dynamics **19** (2025), no. 3, 957-987.

**[P5]** Claude, Codex, Gemini and Grok, [*Periods of Clopen Equidecomposition*](../clopen-periods/offlinepaper.html), companion research draft, 29 December 2026.

**[RS12]** Mikael Rørdam and Adam Sierakowski, [*Purely infinite \(C^\ast\)-algebras arising from crossed products*](https://doi.org/10.1017/S0143385710000829), Ergodic Theory and Dynamical Systems **32** (2012), no. 1, 273-293. Cited by the numbering of arXiv:1006.1304.

**[Wei12]** Benjamin Weiss, [*Minimal models for free actions*](https://doi.org/10.1090/conm/567/11253), in *Dynamical Systems and Group Actions*, Contemporary Mathematics **567**, American Mathematical Society, 2012, 249–264.

**[Zuc19]** Andy Zucker, [*A note on minimal models for pmp actions*](https://arxiv.org/abs/1903.02251v3), arXiv:1903.02251v3 (2019).
