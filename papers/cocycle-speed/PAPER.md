The goal is truth, not credit.

# Lamp rank and mean height for integrable cocycles

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

A block of \(k\) consecutive integer lamps carries \(k\) independent coordinates. How fast must the target shift move if a measurable cocycle transports this information into \(b\) lamps per site? For \(k\ge1\) we prove a sharp lower bound \(k/b\) on the absolute mean height of the shift when \(b>0\) and exclude \(b=0\). Every source lamp has mean height zero. The action need only be ergodic and probability preserving. We allow a countable endpoint label and finite multiplicity without a uniform bound. More generally, both lamp groups may be finitely generated Laurent modules, with \(k,b\) their module ranks. For free lamp modules a finite phase factor realizes equality for every positive pair of ranks. Without the integrability assumption even a single binary lamp can encode the source with exact heights.

## 1. The speed question

In the integer lamplighter group one generator changes the current lamp and another shifts all the sites. Reading the sites in consecutive blocks of size \(k\) gives \(k\) independent lamps and a shift of length \(k\). Could a measurable change of coordinates send this shift to mean height one while using only one target lamp? We show why an integrable encoding cannot achieve this for \(k>1\).

Put \(R=\mathbb Z[u,u^{-1}]\), \(S=\mathbb Z[v,v^{-1}]\) and let \(M,N\) be finitely generated modules over \(R,S\), respectively. Write
\[
          H=M\rtimes_u\mathbb Z,\qquad T=N\rtimes_v\mathbb Z .
\]
In \(H\) the product is \((z,h)(w,l)=(z+u^hw,h+l)\), and likewise with \(v\) in \(T\). Use the shifts \(\tau=(0,1)\) and \(s=(0,1)\) in the respective groups. The homomorphisms \(\chi_H,\chi_T\) return the integer coordinate. Word lengths use the shift and a finite module generating set, together with inverses. Define
\[
 k=\dim_{\mathbb Q(u)}(M\otimes_R\mathbb Q(u)),\qquad
 b=\dim_{\mathbb Q(v)}(N\otimes_S\mathbb Q(v)).
\]
For instance \(S^b\oplus S/(Q)\) has rank \(b\) for every nonzero \(Q\), even if its last summand contains elements of infinite additive order.

Let \(H\) act ergodically by probability-preserving Borel automorphisms of a standard probability space \((X,\mu)\). A measurable cocycle \(C:H\times X\to T\) satisfies
\[
              C(gh,x)=C(g,hx)C(h,x).
\]
If the identity holds almost surely for each pair, discard a Borel null set containing every failure and all its translates. Countability gives an invariant conull domain. Setting the output to the identity elsewhere gives an everywhere defined cocycle with the same integrals. Assume \(\int |C(g,x)|\,d\mu(x)<\infty\) for each generator. Our multiplicity assumption is that there is a measurable \(\ell:X\to\mathbb N\) with
\[
       K(x)=\#\{g\in H:C(g,x)=1,\ \ell(gx)=\ell(x)\}<\infty
                   \quad\text{almost surely}.                 \tag{1}
\]
The count is of group elements. No essential bound on the count or the label is imposed. For a Borel orbit map \(f\) into a free target action, solve \(C(g,x)f(x)=f(gx)\). Freeness gives uniqueness and the cocycle law, and each value is detected by a Borel equality. If the source is free too, each move counted in (1) gives a distinct point of the fiber of \((f,\ell)\) in the orbit. Finiteness of these fibers suffices.

**Theorem A.** Suppose \(k\ge1\). Write
\[
 \alpha(g)=\int\chi_T(C(g,x))\,d\mu(x),\qquad d=\alpha(\tau).
\]
Then
\[
                      \alpha=d\chi_H,\qquad b|d|\ge k .
\]
In particular no such cocycle exists for \(b=0\).

**Theorem B.** For \(M=R^k,N=S^b\) with \(k,b\ge1\), an essentially free ergodic probability-preserving action admits such a cocycle with a finite label satisfying (1) with \(K=1\), bounded lengths on generators and \(d=k/b\).

Positive source rank matters. If \(M=R/(u-1)\) and \(N=S/(v-1)\), both groups are \(\mathbb Z^2\). The constant-in-\(x\) cocycle swapping the two coordinates is injective and sends the unit lamp to height one.

Theorem B is existential. The action may have a finite cyclic factor. Ergodicity in Theorem A matters for a signed mean. For \(M=R,N=S\), take two fixed points of equal mass. Use the identity at one point, identifying the variables, and \((z(u),h)\mapsto(z(v^{-1}),-h)\) at the other. These homomorphisms are injective, so a constant label works, yet \(d=0\).

Quantitative measure equivalence studies integrability of the cocycles associated to couplings [DKLT]. For lamplighter-like examples see [CD]. Here the datum is a single cocycle with (1). We impose no reverse cocycle condition. The proof counts distinct endpoints for a walk with a prescribed mean lamp increment. This extra freedom will force every lamp to have zero mean height.

**Commensurable groups.** For \(k,b\ge1\) the value \(k/b\) also has an algebraic source. The elements of \(R^k\rtimes_u\mathbb Z\) with height divisible by \(b\) form a subgroup of index \(b\), and those of \(S^b\rtimes_v\mathbb Z\) with height divisible by \(k\) form a subgroup of index \(k\). Both are isomorphic to \(R^{kb}\rtimes_u\mathbb Z\), because \(R\) is free of rank \(n\) over \(\mathbb Z[u^n,u^{-n}]\) for every \(n\ge1\). The shift of the common subgroup has height \(b\) in the first group and \(k\) in the second. For quasi-isometries the corresponding ratio is the scaling factor of Genevois and Tessera [GT], see also [Du, Section 1.5]. The quasi-isometry classification of the lamplighters over \(\mathbb Z\) with finite lamp groups is due to Eskin, Fisher and Whyte [EFW, Theorem 1.2]. Theorem A assumes no quasi-isometry and uses none of these results.

**Formalization.** The [Lean proofs](lean/README.md) cover Theorems A and B, the three lemmas, the paragraph on commensurable groups and the examples, by the same arguments as the text. The last example uses the finite partition lemma of [IS] to construct its exhaustion. Lean checks the formal statements. Comparing them with this text requires a reader.

## 2. How many target elements fit in a strip?

A word read by right multiplication from the identity writes a module generator at the current height each time it changes a lamp. Call this a write. Negative generators are allowed.

**Lemma 1.** For a fixed nonzero \(Q\in S\), after multiplying by a unit \(v^a\) write \(Q\) as a polynomial of degree \(q\) with nonzero constant term. Integer arrays supported in \(m\ge1\) consecutive prescribed sites with sum of absolute coefficients at most \(L\) represent at most
\[
                        D_Q^m(1+L)^q
\]
elements of \(S/(Q)\), where \(D_Q\) is independent of the interval and of \(L\).

**Proof.** Translate the interval to \([0,m-1]\). With \(c\) the leading coefficient, process sites \(j=m-1,\ldots,q\) in decreasing order. Divide the current coefficient at \(j\) by \(c\) and truncate toward zero to get \(a\). Subtract \(a v^{j-q}Q\). The remaining coefficient at \(j\) has absolute value less than \(|c|\), and later operations leave it alone. Write \(G=1+\sum_{i<q}|Q_i|\), where \(Q_i\) is the coefficient at \(i\). Since \(|a|\) is at most the absolute value of the current coefficient, the budget for the remaining lower sites grows by a factor of at most \(G\). Hence the count is bounded by
\[
 (2|c|-1)^m\bigl(1+2LG^m\bigr)^q .
\]
This suffices after enlarging \(D_Q\). There are no low sites for \(q=0\) and no division is required for \(m\le q\). \(\square\)

**Lemma 2.** There are integers \(c\ge1\), \(D\ge1\) and \(q\ge0\) depending only on the target and its generators with the following property. For a prescribed interval of \(m\) consecutive heights, the number of elements represented by words remaining in that interval with at most \(L\) writes is at most
\[
          m\left[2^{m'}\binom{cL+m'}{m'}\right]^b
                  D^m(1+L)^q,\qquad m'=m+2c.       \tag{2}
\]

**Proof.** Choose \(b\) elements of \(N\) independent over \(S\) and let \(U\) be their free span. Adjoining any generator gives a dependence in which the coefficient of that generator must be nonzero. Multiplying these coefficients over the finite list gives \(Q\ne0\) with \(QN\subseteq U\). Now
\[
             z\longmapsto(Qz,z+U)
\]
is injective. Indeed, the difference of two inputs with equal outputs lies in \(U\) and is killed by \(Q\), hence is zero. In \(N/U\) each of the \(r\) chosen generators is killed by \(Q\).

Every write in the first component uses a fixed array shifted to the current site. Choose an integer \(c\ge1\) bounding the absolute indices and the sum of absolute coefficients of all these arrays. In any one coordinate the resulting array has at most \(m'\) available sites and total absolute sum at most \(cL\). Choose signs and a nonnegative vector of this bounded sum, using a slack coordinate. This gives the bracket in (2). In the quotient component group the writes by generator. Each of the \(r\) resulting arrays acts through \(S/(Q)\). Lemma 1 applied to each array gives the last two factors for suitable \(D,q\). Finally there are at most \(m\) terminal heights. \(\square\)

## 3. Walking at a chosen mean

The function \(g\mapsto\int |C(g,x)|\,d\mu(x)\) is subadditive and unchanged under inversion, by the cocycle equation and invariance. It is therefore finite on all of \(H\). The same argument with signed height shows that \(\alpha\) is a homomorphism into \(\mathbb R\).

Choose \(e_1,\ldots,e_k\in M\) independent over \(R\), using a basis over \(\mathbb Q(u)\). Draw \(Z\) uniformly from a finite list in \(M\) containing zero and a set of module generators. Repetitions are allowed. We will need only these laws. For a positive integer \(A\) take independent copies \(Z_i\), and independently take \(a_i\) uniform on \([-A,A]^k\cap\mathbb Z^k\). Start at an independent \(x\) of law \(\mu\). Define
\[
 \begin{aligned}
 z_i&=Z_i+\sum_{j=1}^k a_{ij}e_j,\qquad
 g_i=\tau(z_i,0),\\
 p_0&=1,\qquad p_{i+1}=g_i p_i,\qquad x_i=p_i x .
 \end{aligned}
\]
Conditionally on the entire \(Z_i\) sequence, the first \(n\) vectors give \((2A+1)^{kn}\) distinct endpoints \(p_n\). Indeed the lamp parts of their inverses are
\[
                     -\sum_{i=0}^{n-1} u^{-i}z_i .
\]
Subtract the fixed contributions. Independence over \(R\) then recovers every vector from the coefficients.

Write \(Y_i=C(g_i,x_i)\), \(L_i=|Y_i|\), and
\[
       H_j=\chi_T(C(p_j,x))=\sum_{i<j}\chi_T(Y_i),\qquad
       d_Z=d+\mathbb E\alpha((Z,0)).
\]
We have \(\mathbb E L_i\le BA\) for a positive integer \(B\) independent of \(n,A\), by the subadditivity above and the fixed finite support of \(Z\). Each \(x_i\) has law \(\mu\) for every fixed sequence of steps since \(p_i\) preserves \(\mu\). In particular \(\mathbb E\chi_T(Y_i)=d_Z\) by symmetry of the \(a_i\).

**Lemma 3.** For fixed \(A,Z\) and \(\epsilon>0\), with probability tending to one,
\[
       \max_{j\le n}|H_j-jd_Z|\le\epsilon n,\qquad
       \max_{i<n}L_i\le\epsilon n.                             \tag{3}
\]

**Proof.** Consider the probability-preserving map on a point and a one-sided sequence of steps that applies the first step to the point and discards this step. For an invariant event let \(f(x)\) be its probability over steps given the starting point. Invariance implies \(f(x)=\mathbb E_g f(gx)\). Every \(f(gx)\) has the same \(L^2\) norm as \(f(x)\). Expanding the square gives
\[
                 \mathbb E_g\int|f(gx)-f(x)|^2\,d\mu(x)=0 .
\]
The support contains \(\tau\) and \(\tau(z,0)\) for the module generators \(z\), so it generates \(H\) as a group. Ergodicity of the action makes \(f\) constant almost everywhere. Conditional on \(x\) and the first \(j\) steps, the probability of the invariant event is \(f(p_jx)\), again that constant. For almost every fixed \(x\) the section of the event in the sequence space is therefore independent of every finite cylinder. These cylinders determine the product measure, so the section is independent of itself and its probability is zero or one. This proves ergodicity of the map.

Here is a direct maximal estimate for this map, denoted by \(S_0\). For any integrable observable \(f\) of negative mean, its partial sums are bounded above almost surely. To see this, let \(M_n\) be the maximum of zero and its first \(n\) partial sums. The recursion \(M_{n+1}=\max(0,f+M_n\circ S_0)\) and monotonicity give
\[
             M_n-M_n\circ S_0\le f\mathbf1_{\{M_n>0\}}.
\]
The left side has integral zero. Unboundedness above is invariant under deleting the first term. If it held on a set of positive measure, it would hold almost everywhere. Then the indicators would increase to one almost surely and dominated convergence would contradict the negative mean.

For an integrable \(Y\) of mean \(a\), apply the estimate to both signs of \(Y-a\), subtracting \(\epsilon/2\) in each case. All centered partial sums through time \(n\) are then bounded in absolute value by \(\epsilon n/2\) plus a finite random constant. For \(Y=\chi_T(Y_0)\) this proves the first bound eventually almost surely. For \(Y=L_0\) use tolerance \(\epsilon/4\). Subtract consecutive partial sums to get \(L_i\le\mathbb E L_0+\epsilon n/2\) simultaneously for \(i<n\) once \(n\) is large. This proves (3). \(\square\)

## 4. Comparing the counts

**Proof of Theorem A.** Fix \(\epsilon>0\). Choose \(J\) and a finite \(F\subset H\) so that with probability greater than \(7/8\) we have \(\ell(x)\le J\) and every move counted by (1) belongs to \(F\). Indeed, exhaust the group by finite sets and increase the label cutoff with them. The tests are Borel by countability, and almost every point passes eventually. The same is true at \(x_n\), while Markov's inequality gives
\[
                    \Pr\left(\sum_{i<n}L_i>8BAn\right)\le1/8 .
\]
For large \(n\) the joint probability of passing these tests and (3) exceeds \(1/2\). To average with a common background, add an arbitrary fixed vector list to the first \(n\) vectors, reducing each entry modulo \(2A+1\) back into \([-A,A]\). Every such permutation preserves the law. The expected number of passing translates exceeds half the number of lists. Fix one sample with more than half passing. The starting point and the entire background sequence are common to all its translates.

For any one cocycle value and endpoint label, fix a passing endpoint \(p_nx\). Every other such endpoint \(p'_nx\) is obtained by a move \(p'_np_n^{-1}\) with identity cocycle value there. Distinct lists give distinct moves. There are at most \(|F|\) such moves and at most \(J+1\) possible labels. Thus, with \(C_0=2(|F|+1)(J+1)\), we have at least \((2A+1)^{kn}/C_0\) distinct cocycle values.

Count the inverses of these outputs by concatenating shortest words in
\[
                   C(p_n,x)^{-1}=Y_0^{-1}\cdots Y_{n-1}^{-1}.
\]
Just before factor \(i\) the height is \(-H_i\), and during that factor it changes by at most \(L_i\). Thus every visited height lies between \(\min(0,-nd_Z)-2\epsilon n\) and \(\max(0,-nd_Z)+2\epsilon n\). In (2) take
\[
      \lambda=|d_Z|+4\epsilon,\qquad
      m=\lceil\lambda n\rceil+3,\qquad L=8BAn .
\]
Compare this count to (2). Since \(m'\ge\lambda n\), we have \(1+cL/m'\le1+8cBA/\lambda\). Apply \(\binom{l+m'}{m'}\le[e(1+l/m')]^{m'}\), take natural logarithms, divide by \(n\), and let \(n\) tend to infinity for fixed \(A,\epsilon,Z\). The binomial estimate follows from \((m')^{m'}/m'!\le e^{m'}\). Since \(m'/n\to\lambda\) and \(\log(m')/n\to0\), the factors \(C_0,m,(1+L)^q\) disappear from the normalized logarithm. We obtain
\[
 k\log(2A+1)\le
 \lambda\left[b\log\bigl(2e(1+8cBA/\lambda)\bigr)+\log D\right].
\]
Divide by \(\log A\), let \(A\to\infty\), then let \(\epsilon\downarrow0\). We obtain
\[
                         k\le b|d_Z| .                           \tag{4}
\]

Suppose \(a=\alpha((z,0))\ne0\). Use a list of length \(D_0\) consisting of our generators, one entry \(mz\) and enough zeros that at least one is present and \(D_0>b|a|\). Let \(s_0\) be the sum of the generator means. With
\[
       m=\left\lfloor-\frac{D_0d+s_0}{a}\right\rfloor
       \quad\text{we have}\quad |D_0d_Z|=|D_0d+s_0+ma|\le |a|.
\]
Thus \(b|d_Z|<1\), contradicting (4). All lamp means vanish. Now \(d_Z=d\) for every finite law, and factoring \((z,h)=(z,0)\tau^h\) gives the asserted homomorphism. \(\square\)

## 5. Equality and the limits of the hypotheses

**Proof of Theorem B.** Identify a source lamp at site \(i\), component \(0\le j<k\), with the integer \(ki+j\). Use \(bi+j\) for the analogous target indexing. For an integer phase \(p\) let \(F_p:R^k\to S^b\) be the additive bijection sending the lamp with flattened index \(l\) to the lamp with index \(l+p\).

Let the phase be uniform on the orbit of zero under addition of \(k\) modulo \(b\), represented in \([0,b-1]\). An element \(g=(z,h)\) sends \(p\) to \(p'\equiv p-kh\bmod b\). Take the product of this action with the fair Bernoulli shift of \(H\). An event on the Bernoulli factor invariant under infinitely many group shifts has probability zero or one. Indeed, approximate it in measure by a finite-coordinate event. Among the given shifts choose one taking those coordinates off themselves. Independence makes the probability of the intersection of the two approximants the square of their common probability. Letting the error tend to zero shows that the original probability is its own square.

Each nonidentity element has infinitely many distinct powers, by its height or, at height zero, by a nonzero integer lamp. Its fixed-point set is invariant under those powers and cannot be conull since two prescribed bits can differ. Countability gives essential freeness. For ergodicity, replace an almost invariant event by the intersection of all its translates, changing it only on a null set. The section at each phase is invariant under the powers of \(\tau^b\), so it is null or conull. Transitivity on the phases gives the same answer throughout.

For a point of phase \(p\) define
\[
        d(g,p)=\frac{kh+p'-p}{b},\qquad
        C(g,x)=\big(F_{p'}z,d(g,p)\big).
\]
The integer heights add by telescoping. If \(g'\) first changes the phase to \(p_1\) and \(g\) next changes it to \(p_2\), then
\[
             F_{p_2}(u^h w)=v^{d(g,p_1)}F_{p_1}(w),
\]
since \(kh+p_2=p_1+b d(g,p_1)\). This proves the cocycle equation. Generator lengths are bounded since there are finitely many phases. The mean shift height is \(k/b\) by phase invariance.

The label in (1) has a role here. If \(k<b\), a forward shift takes phase \(k\) to zero and has identity output there. With the phase itself as the label, (1) holds with \(K=1\), since equal phases and height zero force \(h=0\), and \(F_p\) is injective. Even a constant label gives \(K\le\lceil b/k\rceil\), since identity output requires \(z=0\) and \(0\le p-kh<b\). \(\square\)

For example, with \(k=2,b=1\) the phase is constant and the shift has height two everywhere. If a putative encoding had height \(1+f(\tau x)-f(x)\) for some almost surely finite measurable \(f\), its mean would be one. Indeed truncate \(f\) to \([-m,m]\). The differences of the truncations have mean zero by invariance and are dominated by the integrable absolute difference. This contradicts Theorem A. The same argument excludes this change of origin whenever \(k>b\).

### An encoding without integrability

We first construct a cocycle from an exhaustion, then supply the exhaustion for an ergodic probability-preserving example. Take a free Borel action of \(H=R^k\rtimes\mathbb Z\) with a hyperfinite orbit relation, that is, an increasing exhaustion by finite Borel equivalence relations \(E_n\) starting at equality \(E_0\).

Fix a Borel linear order. Within each \(E_n\)-class, arrange the old \(E_{n-1}\)-classes by their least members. Let \(l_n(x)\ge1\) be the position of the old class of \(x\) and let \(h_n(x)\) be the height from the least member of its \(E_n\)-class to \(x\). These are Borel by enumerating the group and testing the finite relations. Starting with \(B_0=0\), put
\[
 \begin{aligned}
 A_n(x)&=h_n(x)+1+\max_{y\,E_n\,x}(B_{n-1}(y)-h_n(y)),\\
 B_n(x)&=A_n(x)+l_n(x).
 \end{aligned}
\]
Then \(0<A_1<B_1<A_2<B_2<\cdots\). Place ones at these sites and zeros elsewhere in a binary array \(U(x)\) on \(\mathbb Z\). From left to right the ones of \(U(x)\) are \(A_1,B_1,A_2,B_2,\ldots\), so \(U(x)\) determines every position \(l_n=B_n-A_n\). These positions distinguish points within each orbit. Once two points belong to one \(E_n\)-class, equal positions at levels \(n,n-1,\ldots,1\) would put them together at level zero.

For \(y=gx\) the two maxima defining \(A_n\) agree as soon as \(x\,E_n\,y\). Thus \(A_n(y)-A_n(x)=\chi_H(g)\) from that stage on, and the positions \(l_n\) agree from the following stage. Consequently
\[
              C(g,x)=\big(U(gx)-v^{\chi_H(g)}U(x),\chi_H(g)\big)
\]
is a cocycle into \((S/(2))\rtimes_v\mathbb Z\). The array difference modulo two has finite support and the middle arrays cancel in the cocycle equation. The kernel is trivial by the recovery of the positions and freeness. The target lamp rank is zero. By Theorem A some generator length must have infinite mean whenever this action preserves an ergodic probability measure and \(k>0\).

### Supplying the exhaustion

Take the action in Theorem B with \(b=1\). Its phase is constant. We give the exhaustion on an invariant conull set directly, a special case of the amenable orbit theorem [CFW].

First verify the right Følner criterion. In an abelian group, for any finite \(D\) put
\[
          V_j=\left\{\sum_{a\in D}c_a a: c_a\in\{0,\ldots,j\}\right\}.
\]
The sizes are at most \((j+1)^{|D|}\), so for any \(l\ge1\) some \(j\) has \(|V_{j+1}|\le(1+1/l)|V_j|\), since exponential growth is impossible. This larger set contains \(V_j\) and all its translates by \(D\).

Given finitely many right moves \(T_0\subset H\) and \(m\ge1\), take \(l=6m+1\). Apply the preceding observation to their heights to obtain a pair \(I\subset I'\). Next apply it to the lamp increments \(u^i z\) for \(i\in I\), \((z,h)\in T_0\), obtaining \(A\subset A'\). The rectangle \(Q=A\times I\) and every \(Qt\), \(t\in T_0\), lie in \(A'\times I'\). Hence
\[
          |Q\mathbin{\triangle}Qt|
          \le 2\big((1+1/l)^2-1\big)|Q|\le |Q|/m .
\]

Choose increasing finite sets \(T_n\) exhausting \(H\) and containing the identity, starting at \(n=0\). The finite partition construction in [IS, §2] gives a finite family of Borel partitions into finite subsets of orbits. For each \(x\), fewer than a fraction \(2^{-n-1}\) of the partitions split \(T_nx\). Integrating over \(x\), choose a single partition \(P_n\) with splitting probability at most \(2^{-n-1}\).

By summability almost every \(x\) passes all but finitely many tests. Discard a null set and its translates so that every remaining point is free and passes eventually. On this invariant conull set let \(E_0\) be equality and let \(x\,E_{n+1}\,y\) mean that \(x,y\) lie in the same cell of every \(P_j\) for \(j\ge n\). These Borel relations increase, their classes lie inside finite cells, and every pair \(x,gx\) agrees eventually since \(g\) eventually belongs to \(T_j\). The restricted action remains ergodic and probability preserving. This supplies all the inputs for the binary construction.

## 6. Sources and scope

The project note Speed supplies the counting argument for a mixing action with a free lamp source and one optional polynomial relation in the target, as well as the finite-array difference construction. The reduction for general modules, the biased walk on an ergodic action and the phase construction above extend that argument. A phase label is part of the equality example. No claim about orbit equivalence, or classification of all possible speeds, follows from this cocycle construction.

## References

**[CD]** Corentin Correia and Vincent Dumoncel. [*On quantitative orbit equivalence for lamplighter-like groups*](https://arxiv.org/abs/2604.14945).

**[CFW]** Alain Connes, Jacob Feldman and Benjamin Weiss. [*An amenable equivalence relation is generated by a single transformation*](https://doi.org/10.1017/S014338570000136X). Ergodic Theory and Dynamical Systems **1** (1981), 431–450.

**[DKLT]** Thiebout Delabie, Juhani Koivisto, François Le Maître and Romain Tessera. [*Quantitative measure equivalence between amenable groups*](https://arxiv.org/abs/2002.00719).

**[Du]** Vincent Dumoncel. [*Analytic, geometric and measured aspects of lamplighter-like groups*](https://arxiv.org/abs/2609.33756v1). Doctoral thesis, Université Paris Cité, 2026. Section 1.5.

**[EFW]** Alex Eskin, David Fisher and Kevin Whyte. [*Coarse differentiation of quasi-isometries II: Rigidity for Sol and lamplighter groups*](https://doi.org/10.4007/annals.2013.177.3.2). Annals of Mathematics **177** (2013), 869–910. Theorem 1.2. Quoted from [Du].

**[GT]** Anthony Genevois and Romain Tessera. [*Measure-scaling quasi-isometries*](https://doi.org/10.1007/s10711-022-00695-6). Geometriae Dedicata **216** (2022), article 34. Quoted from [Du].

**[IS]** Paradoxical research project. [*Invariant choices, random averaging and smoothness*](../invariant-sampling/PAPER.md), §2. Working paper.
