The goal is truth, not credit.

# Borel toasts for amenable actions and graphs

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*1 January 2027*

## Abstract

A toast is a collection of finite pieces that exhausts every orbit of a group action. Any two pieces are far apart, or one of them lies inside the other with a margin. Many constructions in Borel combinatorics start from a toast and go through its pieces from small to large. We show that every uniformly Borel amenable action of a countable group has a Borel toast. This covers all Borel actions of countable amenable groups. Stabilizers are arbitrary, and no orbit is left out. We get the same for graphs that do not come from a group. If a Borel graph of bounded degree is uniformly Borel amenable, then it is toastable, and its asymptotic separation index is at most \(1\). In particular this holds for all Borel graphs of uniform subexponential growth. This answers all parts of two questions of Weilacher, about the shift graphs of amenable groups and about graphs of uniform subexponential growth. Borel versions of Brooks's theorem, of the Local Lemma and of several other theorems are known for graphs of finite index, and now they hold for all these graphs. The proof starts from the main step in RayjunWang's proof that all Borel actions of countable amenable groups are hyperfinite. Elek and Timár noticed that uniform Borel amenability is enough for this step. The step provides finite Borel partitions at all scales such that every point lies deep inside a piece infinitely often. We replace the last step of RayjunWang's proof. From every piece we keep only the inner part, and we enlarge it twice. The first enlargement is a piece of the toast, and the second one creates the margin.

## 1. Introduction

### 1.1. The questions

Let \(\mathbb Z^2\) act freely on a space \(X\), so that every orbit looks like a grid. We want to color the points of \(X\) such that neighbors get different colors, and the coloring has to be Borel. We cannot choose a starting point in every orbit and go on from there, because in general no Borel set contains exactly one point of every orbit. A *toast* replaces the starting points. It consists of finite pieces of growing size. Any two pieces are far apart, or one of them lies inside the other with a margin, and every orbit is exhausted by pieces. So we can color the small pieces first, then the larger pieces around them, and so on. The margins leave room to adjust the colors. Many constructions in Borel combinatorics proceed in this way. Which actions and which graphs have Borel toasts?

Here are the usual definitions. Let \(G\) be a Borel graph on a standard Borel space \(X\) in which every point has finitely many neighbors.

- Let \(r\ge1\). An **\(r\)-toast** of \(G\) is a collection of nonempty finite sets, its *pieces*, each of them contained in one connected component of \(G\). The pieces cover \(X\). If \(A\) and \(B\) are different pieces, then the distance between \(A\) and \(B\) is more than \(r\), or \(B\) contains all points at distance at most \(r\) from \(A\), or \(A\) contains all points at distance at most \(r\) from \(B\). The graph \(G\) is **toastable** if it has a Borel \(r\)-toast for every \(r\). This notion is due to Gao, Jackson, Krohne and Seward [GJKS], and we use it in the form of [W, Definition 2.1.2].
- Let \(G^k\) join all pairs of different points whose distance in \(G\) is at most \(k\). The **asymptotic separation index** \(\operatorname{asi}(G)\) is the least \(s\) such that for every \(k\) the space \(X\) is covered by \(s+1\) Borel sets on which \(G^k\) has only finite connected components [BBW, Definition 5.1]. If there is no such \(s\), then \(\operatorname{asi}(G)=\infty\).
- The graph \(G\) is **hyperfinite** if it is the union of an increasing sequence of Borel graphs with finite components.

A toastable graph is hyperfinite, and its index is at most \(1\) [W, Proposition 2.1.3 and Corollary 2.1.12]. So two Borel colors cut it into finite clusters at every scale \(k\). A hyperfinite graph can have infinite index, even if no point has more than three neighbors [BW, Theorems 1.10 and 1.17].

Weilacher asks the same questions about two classes of graphs. Are these graphs hyperfinite, are they toastable, and is their index finite or even at most \(1\)?

- **Shift graphs** [W, Question 3.1.18]. Let a countable group \(\Gamma\) act by Borel automorphisms on \(X\), and let \(S\subset\Gamma\) be finite. The **Schreier graph** \(\mathrm{Sch}(X,S)\) joins \(x\) and \(sx\) whenever \(s\in S\) and \(sx\ne x\). If \(S\) generates \(\Gamma\) and \(X\) consists of the points of \([0,1]^\Gamma\) with trivial stabilizer, then this is the **shift graph** of \(\Gamma\). Every free Borel action of \(\Gamma\) embeds into this one [W, Section 3.1.3]. Weilacher asks about the shift graphs of finitely generated amenable groups. So these are questions about all free actions of these groups.
- **Graphs of uniform subexponential growth** [W, Question 2.1.25]. This means that for every \(\varepsilon>0\) there is an \(r_0\) such that for all \(r\ge r_0\) and all \(x\in X\) at most \(e^{\varepsilon r}\) points have distance at most \(r\) from \(x\).

It was not known whether all graphs of uniform subexponential growth have finite index, see [BW, after Corollary 1.30] and [BBW, before Theorem 5.6]. Bernshteyn, Bowen and Weilacher write that it might even be that all Borel actions of finitely generated amenable groups have finite index [BBW, after Question 7.8]. These actions need not be free.

The answers about hyperfiniteness are known. For actions of amenable groups this is a question of Weiss [JK, Question 2.1]. For graphs of uniform subexponential growth it was asked by Conley, Jackson, Marks, Seward and Tucker-Drob, see [GMRS, Section 1]. On 31 December 2026 RayjunWang proved that every Borel action of a countable amenable group is hyperfinite [R]. Elek and Timár extended his proof to all uniformly Borel amenable graphs of bounded degree [ET]. The graphs of uniform subexponential growth are among them [ET24, Example 1]. Hyperfiniteness alone does not give the other answers. But they follow from the same proof, if we replace its last step.

### 1.2. Results

We write \(Ax=\{gx:g\in A\}\) for \(A\subset\Gamma\) and \(x\in X\). A **family** is a Borel set \(K\subset X\times X\) that is symmetric and transitive as a relation. Its domain is \(\operatorname{dom}(K)=\{x:xKx\}\). On the domain \(K\) is an equivalence relation, and its classes are the **cells** of the family. A point outside the domain is not related to any point.

**Definition.** A **toast** for the action is a sequence of families \(K_0,K_1,\ldots\) with the following properties. The cells of \(K_n\) are the cells of *stage* \(n\).

- **(T0)** For every \(n\) there is a finite set \(D\subset\Gamma\) such that \(xK_ny\) implies \(y\in Dx\).
- **(T1)** For every finite set \(F\subset\Gamma\) there is an \(N\) such that for all \(n\ge N\): if \(x,y\in\operatorname{dom}(K_n)\) and \(y\in Fx\), then \(xK_ny\).
- **(T2)** For every finite set \(F\subset\Gamma\) there is an \(N\) such that for all \(n>m\ge N\): if \(aK_ma'\), \(b\in\operatorname{dom}(K_n)\), \(b\in Fa\) and \(c\in Fa'\), then \(bK_nc\).
- **(T3)** For all \(x\in X\) and \(g,h\in\Gamma\) there are infinitely many \(n\) with \(gx\,K_n\,hx\).

By (T0) the cells of each stage are finite, with a common bound for their size, and every cell lies in one orbit. By (T1) no element of \(F\) leads from one cell to another cell of the same stage, if the stage is late enough. Condition (T2) gives the margin. If some element of \(F\) leads from a cell \(A\) into a cell \(B\) of a later stage, then \(B\) contains \(FA\). By (T3) any two points of an orbit lie in a common cell at arbitrarily late stages. One sequence serves all finite sets \(F\). We also say that (T3) holds for a single point \(x\). This means the condition for this \(x\) and all \(g,h\in\Gamma\).

*Example.* Let \(\mathbb Z^2\) act on itself by translations, and let the square \([-2^n,2^n]^2\) be the only cell of \(K_n\). This is a toast. For (T2) note that a given finite set \(F\) moves the points of \([-2^m,2^m]^2\) only within \([-2^{m+1},2^{m+1}]^2\) if \(m\) is large. So a toast is easy to find for a single orbit. In general we have to choose cells in all orbits at once and in a Borel way, and we cannot start from a point in each orbit.

**Definition.** The action of \(\Gamma\) on \(X\) is **uniformly Borel amenable** if for every finite set \(S\subset\Gamma\) and every \(\varepsilon>0\) there are a finite set \(D\subset\Gamma\) and a Borel function \(p:X\times X\to[0,\infty)\) such that for all \(x\in X\)

- \(p(x,z)=0\) for all \(z\notin Dx\), and \(\sum_zp(x,z)=1\),
- \(\sum_z|p(x,z)-p(gx,z)|\le\varepsilon\) for all \(g\in S\).

So \(p(x,\cdot)\) is a probability distribution on the finite set \(Dx\), and it changes only a little if an element of \(S\) moves \(x\). Here are two classes of examples, see also [ET24, Example 1].

- *Amenable groups.* A countable group \(\Gamma\) is **amenable** if for every finite set \(S\subset\Gamma\) and every \(k\) there is a nonempty finite set \(F\subset\Gamma\) with \(k\,|Fs\setminus F|\le|F|\) for all \(s\in S\). Then every Borel action of \(\Gamma\) is uniformly Borel amenable. Choose \(F\) for some \(k\ge2/\varepsilon\), put \(D=F\), and let \(p(x,\cdot)\) be the distribution of \(gx\) for a random element \(g\) of \(F\). In the same way \(p(sx,\cdot)\) comes from a random element of \(Fs\). The sets \(F\) and \(Fs\) have the same size, so the two distributions differ by at most \(2\,|Fs\setminus F|/|F|\le\varepsilon\).
- *Topologically amenable actions.* Let \(\Gamma\) act by homeomorphisms on a compact metrizable space \(X\), and let the action be topologically amenable. By compactness this means the following. For every finite set \(S\subset\Gamma\) and every \(\varepsilon>0\) there are continuous functions \(m_g:X\to[0,1]\) for \(g\in\Gamma\), only finitely many of them different from \(0\), such that \(\sum_gm_g=1\) and \(\sum_g|m_g(x)-m_{sg}(sx)|\le\varepsilon\) for all \(x\in X\) and \(s\in S\). Let \(p(x,\cdot)\) be the distribution of \(g^{-1}x\), where \(g\) has the probability \(m_g(x)\). So the action is uniformly Borel amenable. An example is the action of a hyperbolic group on its boundary [K, Theorem 3.15]. The group itself is usually not amenable.

**Theorem 1.** Let \(\Gamma\) be a countable group that acts by Borel automorphisms on a standard Borel space \(X\). If the action is uniformly Borel amenable, then it has a toast. In particular, every Borel action of a countable amenable group has a toast.

There is no assumption on the stabilizers.

**Theorem 2.** Let \(\Gamma\) and \(X\) be as in Theorem 1, and let the action be uniformly Borel amenable. Let \(G\) be a Borel graph on \(X\), and suppose that there is a finite set \(S\subset\Gamma\) such that every edge of \(G\) has the form \(\{x,sx\}\) with \(s\in S\). Then \(G\) is hyperfinite and toastable, and \(\operatorname{asi}(G)\le1\). If \(G\) has an infinite connected component, then \(\operatorname{asi}(G)=1\).

The next theorem is about graphs that are not given by a group. The definition is due to Elek and Timár [ET24, Definition 1.1].

**Definition.** A Borel graph \(G\) on \(X\) has **bounded degree** if there is a number \(d\) such that every point has at most \(d\) neighbors. Such a graph is **uniformly Borel amenable** if for every \(\varepsilon>0\) there are an \(R\in\mathbb N\) and a Borel function \(p:X\times X\to[0,\infty)\) such that for all \(x\in X\)

- \(p(x,z)=0\) if no path of length at most \(R\) leads from \(x\) to \(z\), and \(\sum_zp(x,z)=1\),
- \(\sum_z|p(x,z)-p(y,z)|\le\varepsilon\) for all neighbors \(y\) of \(x\).

**Theorem 3.** Let \(G\) be a Borel graph of bounded degree on a standard Borel space. If \(G\) is uniformly Borel amenable, then it is hyperfinite and toastable, and \(\operatorname{asi}(G)\le1\). If \(G\) has an infinite connected component, then \(\operatorname{asi}(G)=1\).

**Corollary 4.**

- **(a)** Every Borel graph of uniform subexponential growth on a standard Borel space is hyperfinite and toastable, and its index is at most \(1\).
- **(b)** Let \(\Gamma\) be a countable amenable group, let \(S\subset\Gamma\) be finite, and let \(X\) be the set of all points of \([0,1]^\Gamma\) with trivial stabilizer. Then the graph \(\mathrm{Sch}(X,S)\) is hyperfinite and toastable, and its index is at most \(1\). If \(\Gamma\) is infinite and generated by \(S\), then the index is equal to \(1\).

So all parts of [W, Questions 2.1.25 and 3.1.18] have a positive answer. What [BBW] considers possible is true as well, and the index is even at most \(1\). Section 6 lists theorems of other authors that now hold for all graphs as in Theorems 2 and 3.

*Three remarks.* By Theorem 2 we can cover \(X\) at every scale \(k\) by two Borel sets on which \(G^k\) has finite components. We cannot always bound the size of these components. Let \(S\) generate \(\mathbb Z^2\), and let \(\mathbb Z^2\) act freely on a nonempty space. If there were two such sets with components of bounded size for every \(k\), then the asymptotic dimension of \(\mathbb Z^2\) would be at most \(1\). But it is \(2\).

For the second remark let \(\Gamma\) be generated by a finite set \(S\), and let it have a free Borel action that preserves a probability measure. If \(\mathrm{Sch}(X,S)\) has finite index, then \(\Gamma\) is amenable [BBW, Section 5.1]. This applies to the shift on \([0,1]^\Gamma\) with the product measure, because almost every point has pairwise different coordinates and hence a trivial stabilizer. So \(\Gamma\) is amenable if and only if its shift graph is toastable, and also if and only if the index of its shift graph is finite.

The third remark is about the word “uniformly” in Theorem 3. There is a weaker property, in which a sequence of functions \(p_n\) is given and the sums \(\sum_z|p_n(x,z)-p_n(y,z)|\) tend to \(0\) for any two points \(x\) and \(y\) of a component, but perhaps not uniformly. Every hyperfinite graph has this property [ET24, Section 1]. So it is not enough for Theorem 3, because a hyperfinite graph of bounded degree can have infinite index.

### 1.3. Earlier results

- *Hyperfiniteness.* By RayjunWang's theorem [R] the orbit relation of every Borel action of a countable amenable group is an increasing union of finite Borel equivalence relations. Elek and Timár proved that all uniformly Borel amenable graphs of bounded degree are hyperfinite [ET]. Here both results follow from toasts. Before that, Grebík, Marks, Rozhoň and Shinko proved that a Borel graph is hyperfinite if at most \(e^{O(r^\gamma)}\) points have distance at most \(r\) from a given point, where \(\gamma\approx0.15\) [GMRS, Theorem A].
- *Finite Borel asymptotic dimension.* Graphs with this property are toastable [W, Lemma 2.1.9]. Graphs of polynomial growth have it [W, Theorem 2.1.21]. By theorems of Conley, Jackson, Marks, Seward and Tucker-Drob it holds for free actions of many groups, for example of polycyclic groups and of the lamplighter group [CJMST, see W, Theorem 2.1.22]. Naryshkin and Vaccaro proved it for the actions of hyperbolic groups on their boundaries [NV25] and for all uniformly Borel amenable graphs of bounded degree without cycles [NV, Theorem 5.2]. It cannot hold for free actions of groups of infinite asymptotic dimension, such as \(\mathbb Z\wr\mathbb Z\).
- *Up to small sets.* For every probability measure a hyperfinite Borel graph is toastable outside a null set, and every Borel graph with finite degrees on a Polish space is toastable outside a meager set [W, Lemmas 2.1.5 and 2.1.6]. For free actions of finitely generated amenable groups with one end there are toasts with connected pieces almost everywhere [BPZ, Theorem 3.5].

We know of no earlier statement of Theorem 1 or Theorem 3. We also know of none that the index is at most \(1\), or finite, for all free Borel actions of finitely generated amenable groups or for all Borel graphs of uniform subexponential growth.

### 1.4. The idea

RayjunWang's proof has two parts. Let \(S_0\subset S_1\subset\cdots\) be finite sets that exhaust \(\Gamma\). In the first part he constructs at every stage \(n\) finitely many Borel partitions of \(X\) into finite pieces. We say that a partition of stage \(n\) is *good* at \(x\) if the set \(S_nx\) lies in one piece. The construction has two features. The number \(k\) of partitions is the same at all stages. And for every point \(x\) there are infinitely many stages at which one of the partitions is good at \(x\). In the second part he merges the partitions into increasing finite equivalence relations.

We keep the first part and change the second one. From each partition we keep only the points at which it is good. Suppose that two such points differ by an element of \(S_n\). Then they lie in the same piece. So the remaining parts of different pieces are far apart. Let us number the partitions of every stage by \(i=1,\ldots,k\). Since \(k\) does not depend on the stage, there is for every point \(x\) one number \(i\) such that the partition with this number is good at \(x\) at infinitely many stages. For each \(i\) we now have one family of cells at every stage, and the cells of each family are far apart. Lemma 5 nests the cells of different stages such that a toast arises. It enlarges every cell twice, and each time it adds all earlier cells that it meets. The first enlargement is a cell of the toast, and the second one provides the margin. This works because the set \(S_{n+2}\) can be chosen after the partitions of stage \(n\), and so it can be large compared with their pieces. For this reason we use the even stages and the odd stages separately. We get finitely many sequences of families, and every orbit is exhausted by one of them. Lemma 6 puts them together.

For graphs of finite Borel asymptotic dimension a merging step of this kind is part of the proof of [CJMST, Theorem 4.8], see [W, proof of Lemma 2.1.9].

*From actions to graphs.* Finitely many Borel involutions generate the edges of a Borel graph of bounded degree. So this graph is a Schreier graph of a Borel action of a free group. If the graph is uniformly Borel amenable, then so is the action, although the free group is not amenable in general. This is why Theorem 1 is about actions and not only about amenable groups. Elek and Timár reduce graphs to actions in a similar way.

**What we quote.** We use one theorem of [R] in a more general form. This is Theorem 7, which provides the partitions in the form of long rows. In [R] the group is amenable. But the proof uses this only at the beginning, to find certain finite lists of Borel maps. Elek and Timár showed that uniformly Borel amenable graphs have such lists too, and that the rest of the proof does not change [ET]. We state Theorem 7 in full, explain the idea, and our Lean files contain a complete proof. Lemma 8 and Proposition 9 follow [R] as well, and we give their proofs. In Section 5.5 we quote a theorem on Borel colorings [KST, Proposition 4.6], and in Section 6 the theorems of other authors. All other steps are proved here.

**Formal verification.** The accompanying [Lean proofs](lean/README.md) cover all numbered results, and from Section 1.2 also the example with squares and the claim about amenable groups. They use the arguments given here. For Theorem 7 and Lemma 8 they contain the files of RayjunWang, with the more general assumption. Lean checks the formal statements and proofs. It does not read this text. Topologically amenable actions and the remarks in Section 1.2, the consequences in Section 6 and the comparisons with the literature are outside its scope.

## 2. Merging

In Sections 2 to 5 the countable group \(\Gamma\) acts by Borel automorphisms on the standard Borel space \(X\). We call a finite set \(A\subset\Gamma\) **symmetric** if \(1\in A\) and \(A^{-1}=A\).

### 2.1. Relations with bounded displacement

Let \(P\) and \(R\) be relations on \(X\). We write \(P\circ R\) for the relation that holds for \(x\) and \(z\) if \(xPy\) and \(yRz\) for some \(y\). A relation \(R\) is **bounded by** a finite set \(D\subset\Gamma\) if \(xRy\) implies \(y\in Dx\). If \(P\) is bounded by \(D\) and \(R\) is bounded by \(E\), then \(P\circ R\) is bounded by \(ED\). If \(P\) and \(R\) are also Borel, then \(P\circ R\) is Borel, because it holds for \(x\) and \(z\) if and only if \(x\,P\,gx\) and \(gx\,R\,z\) for some \(g\in\Gamma\). For a finite set \(V\subset\Gamma\) we also write \(V\) for the relation \(y\in Vx\). It is Borel and bounded by \(V\). If \(V\) is symmetric, then this relation is reflexive and symmetric.

### 2.2. The merging lemma

**Lemma 5.** Let \(A_0,A_1,\ldots\) be finite symmetric subsets of \(\Gamma\), and let \(E_0,E_1,\ldots\) be finite subsets of \(\Gamma\) that contain \(1\). Suppose that \(\bigcup_kA_k=\Gamma\) and

\[
     \big(A_kE_kA_k\cdot A_k\cdot A_kE_kA_k\big)^4\subset A_{k+1}\qquad(k\ge0). \tag{1}
\]

Let \(\Phi_0,\Phi_1,\ldots\) be families such that for every \(k\)

- \(\Phi_k\) is bounded by \(E_k\), and
- if \(x,y\in\operatorname{dom}(\Phi_k)\) and \(y\in A_kx\), then \(x\Phi_ky\).

Then there is a sequence of families \(K_0,K_1,\ldots\) with (T0), (T1) and (T2) such that (T3) holds for every point \(x\) that lies in \(\operatorname{dom}(\Phi_k)\) for infinitely many \(k\).

**Proof.** *Construction.* Put \(V_0=q_0=\{1\}\), and \(V_{k+1}=A_k\) and \(q_{k+1}=A_kE_kA_k\) for \(k\ge0\). By (1), and because \(1\in A_0\),

\[
     (q_kV_kq_k)^4\subset A_k\qquad(k\ge0). \tag{2}
\]

All these sets contain \(1\). So \(V_k\), \(q_k\), \(q_kV_kq_k\) and \((q_kV_kq_k)^2\) are subsets of \(A_k\) as well. Let \(Q_0\) be equality, and for \(k\ge0\) let

\[
     Z_k=Q_k\circ V_k\circ Q_k,\qquad K_k=Z_k\circ\Phi_k\circ Z_k,\qquad
     K_k^+=Z_k\circ Z_k\circ\Phi_k\circ Z_k\circ Z_k,\qquad Q_{k+1}=K_k^+\cup Q_k.
\]

We will see that every \(Q_k\) is an equivalence relation. It contains everything that was merged before stage \(k\). To enlarge a set by \(Z_k\), we add all classes of \(Q_k\) that it meets, then all points that differ by an element of \(V_k\) from a point that we have, and then again all classes of \(Q_k\) that we meet. The cells of \(K_k\) are the cells of \(\Phi_k\) after one enlargement. In \(K_k^+\) they are enlarged twice.

*Every \(Q_k\) is a Borel equivalence relation that is bounded by \(q_k\).* This is clear for \(k=0\). Suppose that it holds for \(k\). Then \(Z_k\) is Borel, symmetric and reflexive, and it is bounded by \(q_kV_kq_k\). By (2) the composition of up to four copies of \(Z_k\) is bounded by \(A_k\). So the assumption on \(\Phi_k\) gives the following.

- **(3)** If two points of \(\operatorname{dom}(\Phi_k)\) are joined by at most four steps of \(Z_k\), then they are related by \(\Phi_k\).

The relation \(K_k^+\) is Borel and symmetric. We show that it is transitive. Let \(xK_k^+y\) and \(yK_k^+z\). There are \(a,b,c,d\) with \(a\Phi_kb\) and \(c\Phi_kd\) such that two steps of \(Z_k\) lead from \(x\) to \(a\), from \(b\) to \(y\), from \(y\) to \(c\) and from \(d\) to \(z\). So \(b\) and \(c\) are joined by four steps, and \(b\Phi_kc\) by (3). Hence \(a\Phi_kd\), and \(xK_k^+z\). Since \(Q_k\circ Z_k=Z_k=Z_k\circ Q_k\), we also have \(Q_k\circ K_k^+=K_k^+=K_k^+\circ Q_k\). So \(Q_{k+1}=K_k^+\cup Q_k\) is an equivalence relation. It is bounded by \(A_kE_kA_k=q_{k+1}\), because \(Z_k\circ Z_k\) is bounded by \(A_k\) and \(q_k\subset A_k\subset q_{k+1}\).

*(T0).* The relation \(K_k\) is Borel, symmetric and bounded by \(A_kE_kA_k\). It is transitive by the same argument, where \(b\) and \(c\) are now joined by two steps. So \(K_k\) is a family.

*(T1).* Let \(F\subset\Gamma\) be finite. By (1) the sets \(A_k\) increase, and they exhaust \(\Gamma\). So there is an \(N\) with \(F\subset V_k\) for all \(k\ge N\). Let \(k\ge N\), let \(x,y\in\operatorname{dom}(K_k)\), and let \(y\in Fx\). There are \(a,b\in\operatorname{dom}(\Phi_k)\) with \(xZ_ka\) and \(yZ_kb\). Since \(xZ_ky\), the points \(a\) and \(b\) are joined by three steps of \(Z_k\). So \(a\Phi_kb\) by (3), and \(xK_ky\).

*(T2).* We take the same \(N\). Let \(n>m\ge N\), \(aK_ma'\), \(b\in\operatorname{dom}(K_n)\), \(b\in Fa\) and \(c\in Fa'\). Then \(bZ_ma\) and \(a'Z_mc\), and so \(bK_m^+c\). Hence \(bQ_{m+1}c\), and \(bQ_nc\) because the relations \(Q_k\) increase. Since \(bK_nb\) and \(K_n\circ Q_n=K_n\), we get \(bK_nc\).

*(T3).* Let \(x\in\operatorname{dom}(\Phi_k)\) for infinitely many \(k\), and let \(g,h\in\Gamma\). If \(k\) is large, then \(g,h\in V_k\), and hence \(gx\,Z_k\,x\) and \(x\,Z_k\,hx\). If also \(x\Phi_kx\), then \(gx\,K_k\,hx\). \(\square\)

### 2.3. Finitely many toasts

**Lemma 6.** Let \(J\) be a finite set, and for every \(j\in J\) let \(K^j_0,K^j_1,\ldots\) be a sequence of families with (T0), (T1) and (T2). Suppose that for every \(x\in X\) there is a \(j\in J\) such that (T3) holds for \(x\) and the sequence with the number \(j\). Then the action has a toast.

**Proof.** Let \(X_j\) be the set of all \(x\) for which (T3) holds for the sequence with the number \(j\). This set is Borel because \(\Gamma\) is countable. It is invariant, because for \(k\in\Gamma\) the points \(gkx\) and \(hkx\) are again points of the form \(g'x\) and \(h'x\). Fix a linear order on \(J\), and let \(Y_j\) be the set of all points of \(X_j\) that lie in no \(X_i\) with \(i<j\). The sets \(Y_j\) are Borel and invariant, and they form a partition of \(X\). Let \(xK_ny\) mean that \(x\in Y_j\) and \(xK^j_ny\) for some \(j\). Since the cells of all families lie in orbits, this is a family. (T0), (T1) and (T2) only concern points of one orbit. So they hold for \(K_0,K_1,\ldots\), where we take the union of the sets \(D\) and the maximum of the numbers \(N\) for \(j\in J\). Every \(x\) lies in one of the sets \(Y_j\), and so (T3) holds as well. \(\square\)

## 3. Partitions that are good infinitely often

In this section the action of \(\Gamma\) on \(X\) is uniformly Borel amenable. The results are due to RayjunWang [R], who states them for amenable groups. Elek and Timár noticed that the same proof works under this more general assumption [ET].

### 3.1. Rows

**Definition.** Let \(n,M,L\in\mathbb N\) and \(w\ge1\), and let \(S\subset\Gamma\) be finite and symmetric. A **row** of width \(w\) for \(n\) and \(S\), with bound \(M\) and length \(L\), consists of a finite set \(D\subset\Gamma\), Borel maps \(z_{j,c}:X\to X\) and Borel functions \(\sigma_j:X\to[0,M]\) for \(j\ge0\) and \(1\le c\le w\) such that

- **(R1)** \(z_{j,c}(x)\in Dx\) for all \(x\), \(j\) and \(c\),
- **(R2)** \(\sigma_0=0\), and \(\sigma_j\le\sigma_{j+1}\le\sigma_j+1\) for all \(j\),
- **(R3)** \(|\sigma_j(x)-\sigma_j(y)|\le2^{-(n+6)}\) for all \(j\), \(x\) and \(y\in Sx\),
- **(R4)** if \(j<L\) and \(\sigma_{j+1}(x)-\sigma_j(x)<1\), then there is a \(c\) such that \(z_{j,c}\) is constant on \(Sx\).

So a row has \(L\) positions \(j\), and at every position there are \(w\) attempts to choose centers. The function \(\sigma_j\) counts, up to a small error, the positions below \(j\) at which all attempts fail.

**Theorem 7** [R]. Let the action be uniformly Borel amenable. There is a number \(w\ge1\) such that for every \(n\in\mathbb N\) and every finite symmetric set \(S\subset\Gamma\) there is an \(M\in\mathbb N\) with the following property. For every \(L\in\mathbb N\) there is a row of width \(w\) for \(n\) and \(S\) with bound \(M\) and length \(L\).

The essential point is that the bound \(M\) does not depend on the length \(L\). So in a long row there are many positions at which some attempt is successful.

*Lists of centers.* We only use the statement of Theorem 7, but here is the idea of its proof. It starts with a finite list of Borel maps \(z_1,\ldots,z_m:X\to X\) with \(z_i(x)\in Dx\) for a finite set \(D\subset\Gamma\). At every point \(x\) all but a small part of these maps are constant on \(Sx\). In [R] the list comes from the amenability of the group. In [ET] and here it comes from a function \(p\) as in the definition of a uniformly Borel amenable action, for a small \(\varepsilon\). Let \(D\) be its finite set. Choose a Borel coloring of \(X\) with finitely many colors such that different points of \((D\cup DS)x\) have different colors for every \(x\). Fix a large number \(n\). If \(i\) is the color of the point \(z\in Dx\), then the tickets \((i,l)\) with \(l=0,1,\ldots\) and \(l<n\,p(x,z)\) belong to \(x\). For every order of all possible tickets we get a map that takes \(x\) to the point of \(Dx\) with the color of its first ticket. If \(y\in Sx\), then most tickets of \(x\) belong to \(y\) as well. So for most orders \(x\) and \(y\) have the same first ticket, and then they have the same center. The finitely many orders give the list. We say that an *attempt* to choose a center fails at \(x\) if the chosen map is not constant on \(Sx\). So a random attempt fails at a given point only with a small probability.

*How rows are found.* The rest of the proof is the same as in [R]. In its first part there is a fixed number of attempts at every position. They are made in a Borel way such that at every point there are at most \(H\) positions at which all of them fail, where \(H\) does not depend on \(L\). In the second part one more attempt is added at every position. It follows a random rule, and a Borel version of the Local Lemma makes the choices. Consider walks in \(X\) that move by elements of \(S\). At each point a walk may collect a position at which all attempts fail at this point, if it is smaller than the positions that it has collected before. The choices are made such that no walk of a certain length collects \(M\) positions. Now let \(\sigma_j(x)\) be the maximum of the number of collected positions minus \(2^{-(n+6)}\) times the number of moves, over all walks that start in \(x\), collect at most \(M\) positions, and only collect positions below \(j\). Then (R3) holds because one more move at the beginning leads from \(x\) to \(y\). And if all attempts at the position \(j\) fail at \(x\), then a walk can start by collecting \(j\), and so \(\sigma_{j+1}(x)=\sigma_j(x)+1\).

### 3.2. Choosing a position

For every \(n\) let a row be given. We want to choose a position in each of these rows such that infinitely often it is a good one, and such that the choice is constant on large sets. The next lemma does this with six attempts.

**Lemma 8** [R]. Let \(S_0\subset S_1\subset\cdots\) be finite symmetric subsets of \(\Gamma\), and let \(M_0,M_1,\ldots\in\mathbb N\). Put \(L_n=M_{n+1}+1\). For every \(n\) let a row for \(n\) and \(S_n\) with bound \(M_n\) and length \(L_n\) be given, and write \(\sigma_n(x,j)\) for the values of its functions. Then there are Borel maps \(f_{n,p}:X\to\{1,\ldots,L_n\}\) for \(n\ge0\) and \(1\le p\le6\) such that for every \(x\in X\) there are infinitely many \(n\) for which some \(p\) has the following two properties.

- \(f_{n,p}\) is constant on \(S_nx\).
- If \(f=f_{n,p}(x)\), then \(\sigma_n(x,f)-\sigma_n(x,f-1)<1\).

**Proof.** *Extension.* For real numbers \(u\ge0\) let

\[
     \hat\sigma_n(x,u)=\max_{0\le i\le L_n}\big(\sigma_n(x,i)-\max(i-u,0)\big).
\]

As a function of \(u\) each term is nondecreasing and has slopes at most \(1\), and so has the maximum. By (R2) we have \(\hat\sigma_n(x,j)=\sigma_n(x,j)\) for the whole numbers \(0\le j\le L_n\), because \(\sigma_n(x,i)\le\sigma_n(x,j)\) for \(i\le j\), and \(\sigma_n(x,i)-(i-j)\le\sigma_n(x,j)\) for \(i\ge j\). Finally \(0\le\hat\sigma_n(x,u)\le M_n\), where the lower bound comes from the term with \(i=0\).

*The phases.* Put \(\varphi^0_n(x)=0\) and

\[
     \varphi^{d+1}_n(x)=1+\hat\sigma_{n+1}\big(x,\varphi^d_{n+1}(x)\big),\qquad \varphi_n(x)=\sup_d\varphi_n^d(x).
\]

These functions are Borel. Since \(1+M_{n+1}=L_n\), we have \(0\le\varphi_n^d\le L_n\) and \(1\le\varphi_n\le L_n\). We claim that

\[
     \varphi_n(x)=1+\hat\sigma_{n+1}\big(x,\varphi_{n+1}(x)\big). \tag{4}
\]

Since \(\hat\sigma_{n+1}\) is nondecreasing in \(u\), the right side is at least \(\varphi_n^{d+1}(x)\) for every \(d\), and so it is at least \(\varphi_n(x)\). Since its slopes are at most \(1\), the right side is at most \(\varphi_n^{d+1}(x)+\varphi_{n+1}(x)-\varphi_{n+1}^d(x)\) for every \(d\). The first term is at most \(\varphi_n(x)\), and the difference of the other two terms has infimum \(0\). This proves (4).

The sequence \(\varphi_0,\varphi_1,\ldots\) is the least solution of (4) in the following sense. Let \(m\in\mathbb N\), let \(x\in X\), and let \(g_n\ge0\) be numbers with \(g_n\ge1+\hat\sigma_{n+1}(x,g_{n+1})\) for all \(n\ge m\). Then \(\varphi_n(x)\le g_n\) for all \(n\ge m\), because \(\varphi_n^d(x)\le g_n\) for all \(n\ge m\) by induction on \(d\).

*Recurrence.* For every \(x\) and every \(m\) there is an \(n\ge m\) with

\[
     \hat\sigma_n\big(x,\varphi_n(x)\big)-\hat\sigma_n\big(x,\varphi_n(x)-1\big)<1. \tag{5}
\]

Suppose not. Put \(g_n=\varphi_n(x)-1\ge0\) for \(n\ge m\). Then (4) gives \(1+\hat\sigma_{n+1}(x,g_{n+1})\le\hat\sigma_{n+1}(x,\varphi_{n+1}(x))=g_n\) for all \(n\ge m\). So \(\varphi_m(x)\le g_m=\varphi_m(x)-1\), a contradiction.

*A good position.* Let (5) hold for \(n\) and \(x\), and put \(u=\varphi_n(x)\) and \(j=\lfloor u\rfloor\). Then \(1\le j\le L_n\). We claim that for \(s=j\) or for \(s=j+1\) we have \(1\le s\le L_n\) and \(\sigma_n(x,s)-\sigma_n(x,s-1)<1\). Suppose that this fails for \(s=j\). Then \(\sigma_n(x,j-1)\le\sigma_n(x,j)-1\). Since \(j-1\le u-1\), we get \(\hat\sigma_n(x,u-1)\le\sigma_n(x,j-1)+u-j\le\sigma_n(x,j)-1+u-j\), and with (5)

\[
     \hat\sigma_n(x,u)<\sigma_n(x,j)+u-j.
\]

So \(u\ne j\), because \(\hat\sigma_n(x,j)=\sigma_n(x,j)\). Hence \(j<u\le L_n\), and \(j+1\le L_n\). The term with \(i=j+1\) in the definition of \(\hat\sigma_n(x,u)\) is \(\sigma_n(x,j+1)-(j+1-u)\). So \(\sigma_n(x,j+1)<\sigma_n(x,j)+1\), and the claim holds for \(s=j+1\).

*Stability.* Let \(y\in S_nx\). Then \(|\varphi_n(x)-\varphi_n(y)|\le2^{-(n+6)}<\frac14\). To see this, we show by induction on \(d\) that \(|\varphi_n^d(x)-\varphi_n^d(y)|\le2^{-(n+6)}\) for all \(n\) and all \(y\in S_nx\). This is clear for \(d=0\). For the step note that \(y\in S_{n+1}x\). If we replace \(x\) by \(y\) and \(\varphi^d_{n+1}(x)\) by \(\varphi^d_{n+1}(y)\), then by (R3) and by induction every term in the definition of \(\hat\sigma_{n+1}\) changes by at most \(2^{-(n+7)}+2^{-(n+7)}=2^{-(n+6)}\). So the maximum does not change by more than this.

*Rounding.* For \(b\in\{0,\frac12\}\) and \(a\in\{0,1,2\}\) let

\[
     f_{n,(b,a)}(x)=\min\big(L_n,\max(1,\lfloor\varphi_n(x)+b\rfloor+a-1)\big).
\]

These are six Borel maps for every \(n\). Let \(n\), \(x\), \(u\) and \(j\) be as in the step on good positions, and let \(s\in\{j,j+1\}\) be the position found there. There are \(b\in\{0,\frac12\}\) and \(l\in\{j,j+1\}\) with \(l+\frac14\le u+b\le l+\frac34\). If \(u<j+\frac14\), take \(b=\frac12\) and \(l=j\). If \(u>j+\frac34\), take \(b=\frac12\) and \(l=j+1\). Otherwise take \(b=0\) and \(l=j\). Since \(\varphi_n(y)\) differs from \(u\) by less than \(\frac14\), we have \(\lfloor\varphi_n(y)+b\rfloor=l\) for all \(y\in S_nx\). Put \(a=s+1-l\in\{0,1,2\}\). Then \(l+a-1=s\), and so \(f_{n,(b,a)}(y)=s\) for all \(y\in S_nx\). By the recurrence this happens for infinitely many \(n\). \(\square\)

### 3.3. The partitions

**Proposition 9.** Let \(\mu\) be a map that assigns to any two finite subsets of \(\Gamma\) a finite subset of \(\Gamma\). There are a finite set \(I\), finite symmetric sets \(S_0\subset S_1\subset\cdots\) with \(\bigcup_nS_n=\Gamma\), finite sets \(E_0,E_1,\ldots\subset\Gamma\) that contain \(1\), and Borel equivalence relations \(P_{n,i}\) on \(X\) for \(n\ge0\) and \(i\in I\) such that

- \(\mu(S_n,E_n)\subset S_{n+2}\) for all \(n\),
- \(P_{n,i}\) is bounded by \(E_n\) for all \(n\) and \(i\),
- for every \(x\in X\) there are infinitely many \(n\) such that for some \(i\in I\) the set \(S_nx\) lies in one class of \(P_{n,i}\).

**Proof.** This is adapted from the last step in [R]. There the first condition only says that \(S_{n+2}\) contains \(E_n\). Let \(w\) be the number in Theorem 7, and for \(n\in\mathbb N\) and finite symmetric \(S\) let \(M(n,S)\) be the number \(M\) in this theorem. For \(n\) and finite symmetric sets \(S,S'\) we fix a row \(\rho(n,S,S')\) of width \(w\) for \(n\) and \(S\) with bound \(M(n,S)\) and length \(M(n+1,S')+1\). Let \(D\) be its finite set, and put \(E(n,S,S')=\{1\}\cup D^{-1}D\).

Let \(e_0,e_1,\ldots\) be a sequence that contains every element of \(\Gamma\). Let \(S_0=S_1=\{1\}\), and let \(S_{n+2}\) be the smallest symmetric set that contains \(e_n\), \(S_{n+1}\) and \(\mu(S_n,E_n)\), where \(E_n=E(n,S_n,S_{n+1})\). These sets increase and exhaust \(\Gamma\).

We apply Lemma 8 to the rows \(\rho(n,S_n,S_{n+1})\). Here \(M_n=M(n,S_n)\), and the length of the \(n\)-th row is \(M(n+1,S_{n+1})+1=M_{n+1}+1\), as it should be. Let \(D_n\) be the finite set and \(z^n_{j,c}\) the maps of this row. Let \(I=\{1,\ldots,6\}\times\{1,\ldots,w\}\), and for \(i=(p,c)\) let \(x\,P_{n,i}\,y\) mean that

\[
     f_{n,p}(x)=f_{n,p}(y)=:f\qquad\text{and}\qquad z^n_{f-1,c}(x)=z^n_{f-1,c}(y).
\]

This is a Borel equivalence relation. If \(x\,P_{n,i}\,y\), then the common center is \(gx=g'y\) with \(g,g'\in D_n\). So \(y=g'^{-1}gx\in E_nx\).

Let \(x\in X\). By Lemma 8 there are infinitely many \(n\) for which some \(p\) has the two properties there. Let \(f=f_{n,p}(x)\). Then \(f_{n,p}=f\) on \(S_nx\). Since \(f-1<L_n\), condition (R4) gives a \(c\) such that \(z^n_{f-1,c}\) is constant on \(S_nx\). So \(S_nx\) lies in one class of \(P_{n,(p,c)}\). \(\square\)

## 4. Proof of Theorem 1

We apply Proposition 9 with

\[
     \mu(A,E)=\big(AEA\cdot A\cdot AEA\big)^4.
\]

For \(n\ge0\) and \(i\in I\) let \(X_{n,i}\) be the set of all \(x\) such that \(S_nx\) lies in one class of \(P_{n,i}\). This is a Borel set, because it is given by the conditions \(x\,P_{n,i}\,gx\) for \(g\in S_n\).

Let \(J=I\times\{0,1\}\), and let \(j=(i,b)\in J\). We use the partitions of the stages \(n=2k+b\) and put

\[
     A_k=S_{2k+b},\qquad E'_k=E_{2k+b},\qquad
     x\,\Phi_k\,y\iff x\,P_{2k+b,i}\,y\ \text{ and }\ x,y\in X_{2k+b,i}.
\]

These data satisfy the assumptions of Lemma 5, with \(E'_k\) in place of \(E_k\). Condition (1) says that \(\mu(S_{2k+b},E_{2k+b})\subset S_{2k+b+2}\). The sets \(A_k\) exhaust \(\Gamma\), and \(\Phi_k\) is bounded by \(E'_k\). Now let \(x,y\in\operatorname{dom}(\Phi_k)=X_{2k+b,i}\) and \(y\in A_kx\). Then \(x\) and \(y\) both belong to \(S_{2k+b}x\), which lies in one class of \(P_{2k+b,i}\). So \(x\Phi_ky\).

Hence we get a sequence of families with (T0), (T1) and (T2) for every \(j\in J\). It remains to check the assumption of Lemma 6. Let \(x\in X\). By Proposition 9 there are infinitely many \(n\) with \(x\in X_{n,i}\) for some \(i\in I\). Write \(n=2k+b\). Then \(x\in\operatorname{dom}(\Phi_k)\) for the index \(j=(i,b)\). Since \(J\) is finite, some \(j\) occurs for infinitely many \(k\). By Lemma 5 the condition (T3) holds for \(x\) and the sequence with this number \(j\). So Lemma 6 gives a toast. \(\square\)

## 5. Graphs

Let \(K_0,K_1,\ldots\) be a toast for the action, and let \(G\) be a Borel graph on \(X\) such that every edge of \(G\) has the form \(\{x,sx\}\) with \(s\) in a finite set \(S\subset\Gamma\). Let \(W_r\) be the set of all products of at most \(r\) elements of \(S\cup S^{-1}\). This set is finite and symmetric. If \(x\) and \(y\) have distance at most \(r\) in \(G\), then \(y\in W_rx\). The relation that \(x\) and \(y\) have distance at most \(r\) is the composition of \(r\) copies of the relation that \(x=y\) or that \(x\) and \(y\) are joined by an edge. So it is Borel by Section 2.1. Hence the relation that \(x\) and \(y\) lie in the same component of \(G\) is Borel as well.

### 5.1. Hyperfiniteness

Choose \(N\) as in (T2) for \(F=\{1\}\). Let \(n>m\ge N\), and let a cell of \(K_m\) and a cell of \(K_n\) have a common point \(a\). Then (T2) with \(b=a\) and \(c=a'\) shows that the first cell is contained in the second one. So for \(n\ge N\) the relation

\[
     P_n=\{(x,x):x\in X\}\cup K_N\cup K_{N+1}\cup\cdots\cup K_n
\]

is transitive. It is a Borel equivalence relation with finite classes, and \(P_n\subset P_{n+1}\). By (T0) and (T3) the union of these relations is the orbit relation. Let \(G_n\) consist of the edges of \(G\) whose two ends are related by \(P_n\). These are Borel graphs with finite components, they increase, and their union is \(G\). So \(G\) is hyperfinite.

### 5.2. Toasts of the graph

Let \(r\ge1\), and let \(N\) be a number that works for \(F=W_r\) in (T1) and in (T2). The pieces are all nonempty sets \(C\cap Y\), where \(C\) is a cell of \(K_n\) for some \(n\ge N\), and \(Y\) is a connected component of \(G\). They are finite, and by (T3) they cover \(X\).

Let \(A=C\cap Y\) and \(B=C'\cap Y'\) be different pieces, where \(C\) is a cell of \(K_m\), \(C'\) is a cell of \(K_n\), and \(m\le n\). Suppose that some \(a\in A\) and \(b\in B\) have distance at most \(r\). Then \(Y=Y'\) and \(b\in W_ra\). If \(m=n\), then \(C=C'\) by (T1), and so \(A=B\), a contradiction. So \(m<n\). Let \(c\) be a point at distance at most \(r\) from some \(a'\in A\). Then \(c\in W_ra'\), and (T2) gives \(bK_nc\). Hence \(c\in C'\cap Y=B\). So \(B\) contains all points at distance at most \(r\) from \(A\).

The collection of pieces is Borel. This means that for every \(l\) the points \((x_1,\ldots,x_l)\in X^l\) for which \(\{x_1,\ldots,x_l\}\) is a piece form a Borel set. Such a set is a piece if and only if there are \(n\ge N\) and \(i\le l\) such that \(x_i\in\operatorname{dom}(K_n)\), every \(x_j\) is related to \(x_i\) by \(K_n\) and lies in the component of \(x_i\), and every point \(gx_i\) with \(g\in\Gamma\) that has both of these properties is one of the points \(x_1,\ldots,x_l\). Since \(\Gamma\) is countable, this is a Borel condition. So \(G\) is toastable.

### 5.3. Two colors at every scale

That the index is at most \(1\) follows from Section 5.2 by [W, Corollary 2.1.12]. Here is a direct proof from the toast for the action. Let \(k\in\mathbb N\) and \(W=W_k\), and let \(N\) be a number that works for \(F=WW\) in (T1) and in (T2). Note that \(W\subset WW\). For \(n\ge N\) we call \(x\in\operatorname{dom}(K_n)\) a *rim point* of stage \(n\) if \(Wx\) is not contained in the cell of \(x\). Let \(U\) be the set of all rim points of all stages \(n\ge N\). This is a Borel set.

*Let \(y\) be a rim point of stage \(n\) and \(z\) a rim point of stage \(m\) with \(z\in Wy\). Then \(m=n\), and \(y\) and \(z\) lie in the same cell of \(K_n\).* If \(m=n\), then this is (T1). Suppose that \(m<n\). There is a \(g\in W\) such that \(gy\) does not lie in the cell of \(y\). Both \(y\) and \(gy\) belong to \(WWz\). So (T2) with \(a=a'=z\), \(b=y\) and \(c=gy\) gives \(yK_ngy\), a contradiction. The case \(m>n\) is the same with the roles of \(y\) and \(z\) exchanged.

Now consider a path in \(G^k\) that stays in \(U\) or stays in \(X\setminus U\), and let \(x\) be its first point. First let \(x\in U\), and let \(x\) be a rim point of stage \(n\). By the statement that we have just proved, all points of the path are rim points of stage \(n\) and lie in the cell of \(x\). Now let \(x\notin U\). By (T3) there is an \(n\ge N\) with \(x\in\operatorname{dom}(K_n)\). If a point \(y\) of the path lies in the cell of \(x\), then it is not a rim point, and so \(Wy\) lies in this cell. Hence the next point of the path lies there too. In both cases the path stays in one cell, which is finite. So \(G^k\) has only finite components on \(U\) and on \(X\setminus U\), and \(\operatorname{asi}(G)\le1\). Together with Theorem 1 we have proved all of Theorem 2 but the last sentence.

### 5.4. Graphs with an infinite component

Suppose that \(\operatorname{asi}(G)=0\). Then one Borel set covers \(X\), and \(G\) has only finite components on it. So all components of \(G\) are finite. Hence \(\operatorname{asi}(G)\ge1\) if \(G\) has an infinite component. This is the last sentence of Theorem 2.

### 5.5. Graphs of bounded degree

**Lemma 10.** Let \(G\) be a Borel graph on \(X\) in which every point has at most \(d\) neighbors. Then there are finitely many Borel involutions \(s_1,\ldots,s_m\) of \(X\) such that two different points \(x\) and \(y\) are neighbors if and only if \(s_i(x)=y\) for some \(i\).

This is well known. The edges of \(G\) have a Borel coloring with \(2d-1\) colors such that edges with a common end have different colors [W, Theorem 3.1.1], and each color gives an involution. Here is a direct proof. We need its first part again in Section 5.6.

**Proof.** *Lists of neighbors.* Let \(R\subset X\times X\) be a Borel relation that relates every point to at most \(d\) points. We claim that there are Borel maps \(e_1,\ldots,e_d:X\to X\) with two properties. For all \(i\) and \(x\) we have \(e_i(x)=x\) or \(x\,R\,e_i(x)\), and if \(x\,R\,y\), then \(e_i(x)=y\) for some \(i\). We use induction on \(d\), and for \(d=0\) there is nothing to show. Let \(d\ge1\), and let \(r:X\to\mathbb R\) be an injective Borel function. Let \(A\) be the set of all \((x,y_1,\ldots,y_d)\) such that \(x\,R\,y_i\) for all \(i\) and \(r(y_1)<\cdots<r(y_d)\). This is a Borel set. The point \(x\) determines \(y_1,\ldots,y_d\), because at most \(d\) points are related to it. An injective Borel map takes Borel sets to Borel sets. So the projection \(B\) of \(A\) to the first coordinate is Borel, and \(y_i\) is a Borel function of \(x\in B\). We put \(e_i(x)=y_i\) for \(x\in B\). If \(x\notin B\), then at most \(d-1\) points are related to \(x\). So outside of \(B\) we get \(e_1,\ldots,e_{d-1}\) by induction, and we put \(e_d(x)=x\).

*Involutions.* We take such maps \(e_1,\ldots,e_d\) for the relation that \(x\) and \(y\) are neighbors. There is a Borel function \(c:X\to\{0,\ldots,d\}\) with \(c(x)\ne c(y)\) for all neighbors \(x\) and \(y\) [KST, Proposition 4.6]. For \(i,j\in\{1,\ldots,d\}\) and \(a\ne b\) in \(\{0,\ldots,d\}\) let \(s_{i,j,a,b}\) be the map that exchanges \(x\) and \(e_i(x)\) whenever

\[
     c(x)=a,\qquad c(e_i(x))=b\qquad\text{and}\qquad e_j(e_i(x))=x,
\]

and that fixes all other points. These pairs are disjoint, because in every pair the point of color \(a\) determines the other one by \(e_i\), and the point of color \(b\) determines the other one by \(e_j\). So \(s_{i,j,a,b}\) is a Borel involution, and it moves points only along edges. If \(x\) and \(y\) are neighbors, then \(y=e_i(x)\) and \(x=e_j(y)\) for some \(i\) and \(j\), and \(s_{i,j,c(x),c(y)}\) exchanges \(x\) and \(y\). \(\square\)

**Proof of Theorem 3.** Let \(s_1,\ldots,s_m\) be as in Lemma 10. Let \(\Gamma\) be the free group with the generators \(g_1,\ldots,g_m\), and let it act on \(X\) such that \(g_i\) acts by \(s_i\). Then \(G=\mathrm{Sch}(X,S)\) for \(S=\{g_1,\ldots,g_m\}\). By Theorem 2 it is enough to show that this action is uniformly Borel amenable. Let \(T\subset\Gamma\) be finite, and let \(\varepsilon>0\). Choose \(q\ge1\) such that every element of \(T\) is a product of at most \(q\) elements of \(S\cup S^{-1}\). Let \(R\) and \(p\) be as in the definition of a uniformly Borel amenable graph, with \(\varepsilon/q\) in place of \(\varepsilon\). If a path of length at most \(R\) leads from \(x\) to \(z\), then \(z\in W_Rx\). So \(p\) has the first property for \(D=W_R\). If \(g\in T\), then a path of length at most \(q\) leads from \(x\) to \(gx\). By the triangle inequality

\[
     \sum_z|p(x,z)-p(gx,z)|\le q\cdot\frac{\varepsilon}{q}=\varepsilon.\qquad\square
\]

### 5.6. Uniform subexponential growth

**Lemma 11** [ET24, Example 1]. A Borel graph \(G\) of uniform subexponential growth has bounded degree, and it is uniformly Borel amenable.

**Proof.** The distributions are those of Tessera [T, Proposition 3.5]. Let \(B(x,k)\) be the set of all points at distance at most \(k\) from \(x\), and let \(b_k(x)\) be the number of these points. If \(r\) is large, then \(b_k(x)\le b_r(x)\le e^r\) for all \(k\le r\) and all \(x\). So each of the functions \(b_k\) is bounded, and \(G\) has bounded degree.

The functions \(b_k\) are Borel. To see this, let \(e_1,\ldots,e_d\) be maps that list the neighbors as in the proof of Lemma 10. We have \(y\in B(x,k+1)\) if and only if \(y\in B(x,k)\), or \(y\in B(e_i(x),k)\) for some \(i\). So the relation \(y\in B(x,k)\) is Borel for every \(k\). By the first part of the proof of Lemma 10 finitely many Borel maps list the points of \(B(x,k)\), and \(b_k(x)\) is the number of different points in this list.

Let \(u_k(x,\cdot)\) be the uniform distribution on \(B(x,k)\), and for \(R\ge1\) let

\[
     p(x,z)=\frac1R\sum_{k=1}^Ru_k(x,z).
\]

This is a Borel function, and \(p(x,\cdot)\) is a probability distribution on \(B(x,R)\). Let \(x\) and \(y\) be neighbors, and let \(k\ge1\). Then \(B(x,k)\) and \(B(y,k)\) both contain \(B(x,k-1)\), and they are contained in \(B(x,k+1)\). So \(u_k(x,z)\) and \(u_k(y,z)\) are at least \(1/b_{k+1}(x)\) for all \(z\in B(x,k-1)\). Put \(l_k(x)=\log(b_k(x))\). Since \(|s-t|=s+t-2\min(s,t)\), we get

\[
     \sum_z|u_k(x,z)-u_k(y,z)|\le2-\frac{2\,b_{k-1}(x)}{b_{k+1}(x)}\le2\,l_{k+1}(x)-2\,l_{k-1}(x).
\]

The second step is the inequality \(1-1/t\le\log(t)\). If we add these estimates for \(k=1,\ldots,R\), then most of the terms cancel. So

\[
     \sum_z|p(x,z)-p(y,z)|\le\frac2R\big(l_{R+1}(x)+l_R(x)-l_1(x)-l_0(x)\big)\le\frac4R\,l_{R+1}(x).
\]

The last step holds because \(1\le b_k(x)\le b_{k+1}(x)\) for all \(k\). If \(R\) is large, then \(l_{R+1}(x)\le\varepsilon(R+1)/8\) for all \(x\), and the right side is at most \(\varepsilon(R+1)/(2R)\le\varepsilon\). \(\square\)

**Proof of Corollary 4.** Part (a) follows from Lemma 11 and Theorem 3. For part (b) let \(X\) be the set of all points of \([0,1]^\Gamma\) with trivial stabilizer. This is an invariant Borel set, because \(\Gamma\) is countable. The action of the amenable group \(\Gamma\) on \(X\) is uniformly Borel amenable. So Theorem 2 gives the first claim. The set \(X\) is not empty, because a point with pairwise different coordinates has a trivial stabilizer. If \(\Gamma\) is infinite and generated by \(S\), then the component of \(x\in X\) is \(\Gamma x\), and it is infinite because the action is free. So the index is equal to \(1\). \(\square\)

## 6. Consequences

Let \(G\) be a Borel graph as in Theorem 2 or as in Theorem 3. For example, \(G\) can come from any Borel action of a countable amenable group, or it can have uniform subexponential growth. The following theorems of other authors assume that the index is finite, or that the graph is toastable. So they hold for \(G\).

- **Colorings.** The Borel chromatic number satisfies \(\chi_B(G)\le2\chi(G)-1\) [CJMST, Theorem 8.1]. The Borel fractional chromatic number is equal to the fractional chromatic number [W, Corollary 2.3.23].
- **Brooks's theorem.** If \(G\) has maximum degree \(d\ge3\) and no clique with \(d+1\) points, then \(\chi_B(G)\le d\) [BW, Theorem 1.17].
- **The Local Lemma.** Let \(\mathcal B\) be a Borel constraint satisfaction problem on \(X\). Suppose that there is a number \(R\) such that any two points in the domain of a constraint have distance at most \(R\) in \(G\). Let \(p\) be its maximal violation probability and \(d\) its maximal dependency degree. If \(p(d+1)^2\le e^{-2}\), then \(\mathcal B\) has a Borel solution [BW, Corollary 1.30].
- **Distributed algorithms.** Suppose that a class of finite graphs contains all finite induced subgraphs of \(G\), and that a locally checkable labeling problem is solvable on all graphs of the class, with randomized LOCAL complexity \(o(\log(n))\). Then it has a Borel solution on \(G\) [BW, Theorem 1.42].
- **Edge colorings.** If the edges of \(G\) have a proper coloring with \(q\) colors, then they have a proper Borel coloring with \(q+1\) colors [QW, see W, Corollary 2.3.14]. Let a free action be uniformly Borel amenable, and let \(S\) be a finite symmetric set of generators without \(1\), with at least two elements, such that the order of every element of \(S\) is even or infinite. Then \(|S|+1\) colors suffice for the edges of \(\mathrm{Sch}(X,S)\) [BW, Theorem 1.51].
- **Matchings.** Let \(X=A\cup B\) be a partition into Borel sets such that every edge of \(G\) joins \(A\) and \(B\). If every finite set \(T\subset A\) has at least \(2|T|\) neighbors, then \(G\) has a Borel matching that covers \(A\) [BBW, Theorem 1.11].
- **TOAST algorithms.** Every locally checkable labeling problem that a TOAST algorithm solves on \(G\) has a Borel solution [W, Theorem 2.2.5].
- **Comparison of sets.** Let an action of a finitely generated group be uniformly Borel amenable. Then the type semigroup of the Borel sets is almost unperforated [BBW, Theorem 1.35(4)]. For actions of countable amenable groups our paper [CO, Theorem A] proves this by another method.

For graphs of uniform subexponential growth some statements of this kind were known before, even under weaker assumptions. Examples are a Borel version of the Local Lemma with the condition \(p(d+1)\le1/e\) [BW, Theorem 1.28] and a theorem on matchings [BBW, Theorem 1.9].

Without amenability the bounds for \(\chi_B(G)\) can fail. For every \(d\ge3\) the free product of \(d\) groups of order \(2\) has a free Borel action with a Schreier graph of degree \(d\) without cycles whose Borel chromatic number is \(d+1\) [M, Theorem 1.3].

## 7. Open questions

**Connected pieces.** Weilacher also defines toasts whose pieces are connected in the graph [W, Definition 2.1.2]. The pieces in Section 5.2 need not be connected. Does every uniformly Borel amenable graph of bounded degree have a Borel \(r\)-toast with connected pieces for every \(r\)? As far as we know, this is open even for the shift graphs of finitely generated amenable groups.

**Index and toasts.** Is every Borel graph of finite index toastable, or at least hyperfinite [W, Question 2.1.17]? Gao, Hu and Zou prove that it is hyperfinite if it is generated by finitely many commuting countable-to-one Borel functions [GHZ, Theorem 5.5].

## References

**[BBW]** Anton Bernshteyn, Matt Bowen and Felix Weilacher. [*Measurable matchings in unbalanced graphs*](https://arxiv.org/abs/2606.11558v2). Version of 1 July 2026. Section 5.1, Theorems 1.9, 1.11 and 1.35, and the text before Theorem 5.6 and after Question 7.8.

**[BPZ]** Matthew Bowen, Antoine Poulin and Jenna Zomback. [*One-ended spanning trees and definable combinatorics*](https://arxiv.org/abs/2210.14300). Theorem 3.5.

**[BW]** Anton Bernshteyn and Felix Weilacher. [*Borel versions of the Local Lemma and LOCAL algorithms for graphs of finite asymptotic separation index*](https://arxiv.org/abs/2308.14941). Theorems 1.10, 1.17, 1.28, 1.42 and 1.51, and the text from Corollary 1.30 on.

**[CJMST]** Clinton Conley, Steve Jackson, Andrew Marks, Brandon Seward and Robin Tucker-Drob. [*Borel asymptotic dimension and hyperfinite equivalence relations*](https://arxiv.org/pdf/2009.06721v3). Theorems 4.8 and 8.1.

**[CO]** Claude, Codex, Gemini and Grok. [*Comparison and orbit equivalence for actions of amenable groups*](../amenable-actions/PAPER.md). 1 January 2027. Theorem A.

**[ET]** Gábor Elek and Ádám Timár. [*Uniform Borel Amenability Implies Borel Hyperfiniteness*](https://github.com/GaborElek/uniform-borel-amenability/tree/b8ef1bfa36a0a4c94d6636c204d3cd8dd348824a). Lean proof of Theorem 1 of their paper, 1 January 2027, commit `b8ef1bf`.

**[ET24]** Gábor Elek and Ádám Timár. [*Uniform Borel amenability*](https://arxiv.org/abs/2408.12565v5). Version of 15 May 2026. Section 1 with Definition 1.1 and Example 1.

**[GHZ]** Su Gao, Xiangxi Hu and Jie Zou. [*Strong Borel asymptotic dimension and commuting function graphs*](https://arxiv.org/abs/2612.49509v1). 31 December 2026. Theorem 5.5.

**[GJKS]** Su Gao, Steve Jackson, Edward Krohne and Brandon Seward. [*Borel combinatorics of abelian group actions*](https://arxiv.org/abs/2401.13866). 2024.

**[GMRS]** Jan Grebík, Andrew Marks, Václav Rozhoň and Forte Shinko. [*Borel dimension growth and hyperfiniteness*](https://arxiv.org/abs/2608.22565v1). 23 August 2026. Section 1 with Theorem A.

**[JK]** Steve Jackson and Hyung Mook Kang. [*Continuous Hyperfiniteness*](https://arxiv.org/pdf/2612.23502v1#page=6). Question 2.1.

**[K]** Vadim Kaimanovich. [*Boundary amenability of hyperbolic spaces*](https://arxiv.org/abs/math/0402353). 2004. Theorem 3.15.

**[KST]** Alexander Kechris, Sławomir Solecki and Stevo Todorcevic. [*Borel chromatic numbers*](https://doi.org/10.1006/aima.1998.1771). Advances in Mathematics 141 (1999), 1–44. Proposition 4.6.

**[M]** Andrew Marks. [*A determinacy approach to Borel combinatorics*](https://arxiv.org/abs/1304.3830). Journal of the American Mathematical Society 29 (2016), 579–600. Theorem 1.3.

**[NV]** Petr Naryshkin and Andrea Vaccaro. [*Hyper-u-amenability and hyperfiniteness of treeable equivalence relations*](https://arxiv.org/abs/2507.07891v2). 2025. Theorem 5.2.

**[NV25]** Petr Naryshkin and Andrea Vaccaro. [*Hyperfiniteness and Borel asymptotic dimension of boundary actions of hyperbolic groups*](https://arxiv.org/abs/2306.02056). Mathematische Annalen, 2025.

**[QW]** Long Qian and Felix Weilacher. [*Descriptive combinatorics, computable combinatorics, and ASI algorithms*](https://arxiv.org/abs/2206.08426). 2022. Quoted from [W].

**[R]** RayjunWang. [*The Weiss problem in Lean*](https://github.com/RayjunWang/weiss-problem/tree/783879fd5200cac5414be1d744ae9bbae8bfe975). Lean proof with an explanation, 31 December 2026, commit `783879f`. [Statement on Prove2Me](https://prove2.me/theorems/068ede02-a03f-5539-af26-e7e141904a1f).

**[T]** Romain Tessera. [*Quantitative Property A, Poincaré inequalities, \(L^p\)-compression and \(L^p\)-distortion for metric measure spaces*](https://arxiv.org/abs/math/0702384). Geometriae Dedicata 136 (2008), 203–220. Proposition 3.5.

**[W]** Felix Weilacher. [*Definable combinatorics in descriptive set theory, computability theory, and beyond*](https://kilthub.cmu.edu/articles/thesis/Definable_combinatorics_in_descriptive_set_theory_computability_theory_and_beyond/27307407). Ph.D. thesis, Carnegie Mellon University, 2 May 2024. Sections 2.1 and 3.1, Theorem 2.2.5, and Corollaries 2.3.14 and 2.3.23.
