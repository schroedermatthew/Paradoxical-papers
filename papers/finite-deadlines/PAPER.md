The goal is truth, not credit.

# Finite deadlines and Borel asymptotic dimension

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

At time \(n\) sample an orbit of a countable amenable group using a finitely supported right Reiter probability. How much mass can one cell of a Borel partition capture if the cell sizes have a common finite bound at each time? The optimal lower limit guaranteed at every point is \(1/(D+1)\), where \(D\) is the least uniform bound on the Borel asymptotic dimensions of countably many Borel subspaces covering the action. We take the value to be zero for \(D=\infty\). Taking the best lower limit among countably many sequences at each point gives no gain over one increasing sequence. The collision probability of two independent samples has the same optimum.

For the free binary shift of the integer lamplighter, every countable list of fixed schedules gives lower limit zero on a comeager set. Yet for each probability measure one can schedule the same exhaustion to capture the entire sample eventually almost everywhere. If Borel schedules may depend on the point and must agree eventually on each orbit pair, a positive lower limit at every point characterizes hyperfiniteness.

## 1. Introduction

Consider the free part of the binary shift of \(\mathbb Z^2\). At time \(n\) look at the translates of a configuration by the square \([-n,n]^2\). Partition the space Borelly into finite cells in the orbits, with a common size bound that may grow as fast as we please with \(n\). Can we arrange that, for every configuration, at least half its sampled translates lie in one cell for all sufficiently large \(n\)?

On one orbit enumerate its points and choose an origin. At time \(n\) add the squares based at the first \(n\) points to the cell of the origin, leaving the other points as singletons. This cell is finite at each time and eventually holds the square based at any fixed point. On the full free shift the best guaranteed lower limit is **one third**, even if the winning cell can change at each time. To explain this difference we consider Borel subspaces with their inherited orbit distances.

### 1.1. Samples and partitions

Let a countable amenable group \(G\) act on the left by Borel automorphisms of a nonempty standard Borel space \(X\). Write \(E\) for orbit equivalence. Fix a symmetric nonnegative integer length \(|g|\) giving a proper right-invariant metric \(d(g,h)=|hg^{-1}|\) with finite balls. For example, let \(S_n\) consist of the identity, the first \(n\) terms of an enumeration and their inverses. The sets \(S_n^n\) exhaust \(G\), start at the identity and satisfy \(S_m^m S_n^n\subseteq S_{m+n}^{m+n}\). The first index at which an element occurs gives such a length. Put

\[
 K_r=\{g:|g|\le r\},\qquad
 \rho(x,y)=\min\{|g|:gx=y\},
\]

with minimum \(\infty\) on the empty set. The radius-\(r\) ball at \(x\) is \(K_r x\). This is a Borel extended metric since each test \(\rho(x,y)\le r\) compares finitely many translates.

Fix finitely supported probabilities \(\mu_n\) on \(G\), indexed by \(n\ge1\), with

\[
 \Delta_n(h)=\sup_{A\subseteq G}
       |\mu_n(Ah^{-1})-\mu_n(A)|\longrightarrow0
       \quad(h\in G).
 \tag{1}
\]

This is the right Reiter condition. Uniform probabilities on right Følner sets are examples. Let \(m_{n,x}\) be the image of \(\mu_n\) under \(g\mapsto gx\). Coincident images contribute their full combined weight.

An **admissible partition** \(P\) has Borel equivalence relation contained in \(E\), and some finite integer bounds all its cell sizes. We identify partitions with their relations. In a sequence the bound may vary with the index. Increasing sequences coarsen with time. A **fixed schedule** is a strictly increasing sequence of positive integers \(t(n)\), independent of \(x\). It specifies the stage \(P_{t(n)}\) used at sample time \(n\). We call this stage the deadline. With arbitrary sequences available, a fixed schedule can be absorbed into the sequence by reindexing.

For a partition \(P\) define

\[
 \begin{aligned}
 M_n(P,x)&=\max_{C\in P}m_{n,x}(C),\\
 Q_n(P,x)&=\sum_{C\in P}m_{n,x}(C)^2 .
 \end{aligned}
 \tag{2}
\]

The second score is the probability that two independent samples at \(x\) lie in the same cell. Only cells meeting the finite sample support contribute. Comparing the sampled points by \(P\) gives Borel scores. Both scores increase weakly under coarsening, and

\[
                    M_n(P,x)^2\le Q_n(P,x)\le M_n(P,x).
 \tag{3}
\]

### 1.2. The dimension and the optimum

For a Borel subspace \(Y\subseteq X\) write \(\operatorname{asdim}_B Y\le d\) if for every integer \(r\ge1\) there is a Borel partition of \(Y\) with a common finite diameter bound such that \(K_r x\cap Y\) meets at most \(d+1\) cells for each \(x\in Y\). This is the partition formulation of [CJMST, Lemma 3.1]. Distances are measured in \(X\), so a witnessing word may leave \(Y\). Equivalently we can test \(Sx\cap Y\) for arbitrary finite \(S\subseteq G\) containing the identity, since every such \(S\) lies in a ball. A uniform diameter bound is equivalent to having one finite set of possible moves between points in the same cell. Thus the definition is independent of the length chosen above. Omitting the Borel requirement gives ordinary asymptotic dimension, denoted by \(\operatorname{asdim}\).

Let \(D(X)\) be the least nonnegative integer \(d\) such that \(X\) is covered by countably many Borel subspaces \(Y_j\) with \(\operatorname{asdim}_B Y_j\le d\). The pieces need not be invariant. Set \(D(X)=\infty\) if there is no such \(d\). A single countable orbit, for example, is covered by its singletons, giving \(D(X)=0\) whatever its ordinary dimension.

**Theorem A.** For either score \(V=M\) or \(V=Q\),

\[
 \max_{(P_n^j)}
   \inf_{x\in X}\ \sup_{j\ge1}\ \liminf_{n\to\infty}
                  V_n(P_n^j,x)
      =\frac{1}{1+D(X)} .
 \tag{4}
\]

The maximum ranges over countable lists of sequences of admissible partitions. Its value at infinite dimension is zero. One increasing sequence attains the maximum for both scores. This sequence can be chosen to work simultaneously for any prescribed countable collection of sampling sequences satisfying (1).

There is a list for which every point has some strictly positive lower limit if and only if \(X\) is covered by countably many Borel subspaces each of finite Borel asymptotic dimension. Here the dimensions need have no common bound. One increasing sequence again suffices.

**Theorem B.** On the free part of the binary shift of a countably infinite amenable \(G\), every countable list in (4) has, on an invariant comeager Borel set, simultaneous upper bounds

\[
             \liminf_n V_n(P_n^j,x)
                  \le\frac{1}{1+\operatorname{asdim}G}
                  \qquad(j\ge1).
 \tag{5}
\]

The result holds also for free minimal actions by homeomorphisms on nonempty compact metrizable spaces. In both cases one increasing sequence attains equality on an invariant comeager set. The upper bound allows each entry its own Reiter sequence and its own Borel schedule constant along orbits.

An orbit relation is **hyperfinite** if it is an increasing union of Borel equivalence relations with finite classes. For an exhaustion of this kind and any given probability measure, one can choose fixed deadlines that capture every sampled point eventually almost everywhere. Section 3 gives examples where (5) nonetheless has right side zero.

**Theorem C.** The relation \(E\) is hyperfinite if and only if some sequence \(P_i\) of admissible partitions admits Borel schedules \(t_n(x)\) such that

\[
 \begin{aligned}
 t_n(x)&=t_n(y)\text{ eventually for each }xEy,\\
 \liminf_n M_n(P_{t_n(x)},x)&>0\quad(x\in X).
 \end{aligned}
 \tag{6}
\]

One may replace \(M\) by \(Q\). In the forward direction we can take increasing partitions and obtain mass one at every time. In the converse the partitions may change freely and the deadlines need not increase. The last disagreement of the schedules may depend on the pair.

The representative construction in [CJMST, proof of Theorem 7.1] builds increasing bounded partitions from a dimension bound on the entire space. For Theorem A we project the representatives back to a possibly noninvariant subspace and prove the reverse estimate from the sample masses. Theorem C replaces the fixed dimension cover with bounds computed separately on sets where the remaining schedules agree. This use of eventual equality is related to Borel boundedness [CS, Definition 3.3] and the common tails in [NV, Proposition 3.12]. Section 5 gives an example where almost all the mass sits in two changing cells while every fixed final cell has limiting mass zero.

**Formal verification.** Lean proofs accompany Theorems A–C, Lemmas 1–3 and 6, Corollary 7, the value calculations in Examples 4 and 5, and Example 8. They follow the same arguments as the text. In particular, they construct the Borel sets of Section 3, treat point-dependent samples in Section 4 and rule out finite selection in Section 5. The proofs take the right Reiter condition as input. For the hyperfiniteness assertions in Example 5 the project includes a port of the accepted proof of [P2M, Theorem 1.1]. Lean checks formal statements and proofs. It does not read the manuscript.

## 2. The exact value for fixed schedules

### 2.1. From mass to dimension

Right translation in (1) gives, for every set \(C\subseteq X\),

\[
 \begin{aligned}
 |m_{n,hx}(C)-m_{n,x}(C)|&\le\Delta_n(h),\\
 |M_n(P,hx)-M_n(P,x)|&\le\Delta_n(h).
 \end{aligned}
 \tag{7}
\]

Indeed the preimage of \(C\) for \(hx\) is the right translate by \(h^{-1}\) of its preimage for \(x\). Taking maxima preserves the bound. In particular the lower limit for any fixed sequence of partitions is constant along orbits.

**Lemma 1.** Suppose \(Y\) is Borel and for some integer \(d\ge0\), real \(\beta>1/(d+2)\) and integer \(N\),

\[
                  M_n(P_n,y)\ge\beta
                  \quad(y\in Y,\ n\ge N).
\]

Then \(\operatorname{asdim}_B Y\le d\).

**Proof.** Fix \(r\ge1\). Take \(n\ge N\) so large that \(\Delta_n(h)<\beta-1/(d+2)\) for every \(h\in K_r\). To each \(y\in X\) assign a cell \(C(y)\) of \(P_n\) of maximum mass at \(y\). Use the first maximizing sample address in a fixed ordering of the support. Equality of the assigned cells is a Borel test on sampled points. For \(x\in Y\) and \(y\in K_r x\cap Y\), (7) gives

\[
                        m_{n,x}(C(y))>1/(d+2).
\]

Consequently at most \(d+1\) different cells are assigned on this ball. The strict inequality rules out \(d+2\) equal shares.

If the size bound of \(P_n\) is \(b\), each fiber of the assignment has at most \(b|\operatorname{supp}\mu_n|\) points. Every member is the inverse translate of a point of the chosen cell by a support element. To control diameter, split each fiber into components using steps of \(\rho\)-length at most \(2r\). Connectivity is Borel by enumerating paths in the group moves. The new diameter bound is \(2rb|\operatorname{supp}\mu_n|\), since a simple path uses fewer steps than the size of its fiber. Two members of \(K_r x\cap Y\) with the same assigned cell are still together, by a single step. Restrict this partition of \(X\) to \(Y\). The splitting preserves the overlap bound. \(\square\)

For a countable list, the set of points where some lower limit of \(M\) exceeds \(1/(d+2)\) is a countable union of Borel sets as in Lemma 1. Take all entries, starting times and rational \(\beta>1/(d+2)\). If \(0<D(X)<\infty\), use \(d=D(X)-1\). These sets cannot cover \(X\), proving the upper bound in (4). For \(D(X)=\infty\) use every \(d\), and for \(D(X)=0\) use the bound one. Equation (3) proves the same upper bound for \(Q\). Taking the union over \(d\) also proves the necessary condition for pointwise positivity.

### 2.2. From dimension to an increasing sequence

**Lemma 2.** Suppose \(Y\) is Borel with \(\operatorname{asdim}_B Y\le d\), and \(H\) is a Borel partition of \(X\) of uniformly bounded diameter. Given finite \(T\subseteq G\), there is a Borel coarsening \(H'\) of uniformly bounded diameter such that \(Tx\) meets at most \(d+1\) of its cells whenever \(x\in Y\).

**Proof.** Let \(w\) bound the old diameters and take \(k\) with \(T\subseteq K_k\). Put \(L=K_w\), so \(H[x]\subseteq Lx\). Choose the least point \(r(z)\) of each \(H\)-cell in a fixed Borel linear order on \(X\), obtained for example from a Borel injection into binary sequences. The choice is Borel by finite search. Put \(A=K_{k+w+1}\), which contains \(LT\). For \(u\in AY\) let \(p(u)\) be the first \(a^{-1}u\in Y\) in a fixed enumeration of \(a\in A\). For \(x\in Y\) and \(g\in T\),

\[
        r(gx)\in Ax,\qquad p(r(gx))\in A^{-1}Ax\cap Y .
\]

Take a partition of \(Y\) of uniformly bounded diameter with overlap at most \(d+1\) at radius \(2(k+w+1)\), covering these \(A^{-1}A\)-neighborhoods. Group the old cells whose representatives belong to \(AY\) by the partition cell of the projected representative. Leave each remaining old cell alone. The result is Borel and has the required overlap on \(Tx\).

If \(B\) is a finite set of displacements for the partition of \(Y\), points grouped together differ by a move in \(LABA^{-1}L\). Indeed one passes to the old representative, projects to \(Y\), crosses a cell there and reverses the first two steps. Keeping \(L\) as well covers the unchanged cells. This gives a uniform diameter bound. \(\square\)

**Proof of the lower bounds in Theorem A.** Write \(X=\bigcup_j Y_j\) with \(\operatorname{asdim}_B Y_j\le d_j<\infty\). The sets \(Y_j\) may overlap. The point of coarsening is that once a test set meets at most \(d_j+1\) cells, every later coarsening preserves that bound.

Index the prescribed sampling sequences by \(a\ge1\), repeating a single sequence if necessary. At time \(n\) put

\[
 T_n=K_n\cup\bigcup_{a\le n}\operatorname{supp}\mu_n^a .
\]

Start with equality. At time \(n\), starting from the previous partition, apply Lemma 2 successively to \(Y_1,\ldots,Y_n\) with this same \(T_n\). Each application gives a Borel partition of \(X\) of uniformly bounded diameter. After these finitely many steps the resulting partition \(P_n\) therefore has a uniform size bound, since the group balls are finite. The partitions increase, and for every \(j\le n\) and \(x\in Y_j\), the set \(T_nx\) meets at most \(d_j+1\) cells of \(P_n\).

Fix \(x\in Y_j\) and a sampling sequence \(a\). For every \(n\ge\max\{j,a\}\), at most \(d_j+1\) cells carry the full mass of the sample at \(x\). Cauchy–Schwarz gives \(Q_n(P_n,x)\ge1/(d_j+1)\), and (3) gives the same bound for \(M_n(P_n,x)\).

This proves sufficiency for pointwise positivity. Taking all \(d_j=D(X)<\infty\) proves attainment of (4). When \(D(X)=\infty\) the upper bound zero gives attainment by any sequence, including equality throughout. \(\square\)

There is a further conclusion for every orbit meeting \(Y_j\). Fix \(x\) in the intersection. Any \(d_j+2\) points of the orbit eventually lie in \(K_nx\subseteq T_nx\), so two must merge. Thus the union relation has at most \(d_j+1\) classes on that orbit. Section 4 gives a direct proof that such a finite index suffices for hyperfiniteness.

## 3. Category and probability measures

### 3.1. A dimension lower bound on nonmeager sets

For countably infinite \(G\), let \(G\) act on \(2^G\) by \((gx)(a)=x(g^{-1}a)\) with the product topology. Its free part \(X\) is a dense \(G_\delta\), hence Polish. Indeed each nonidentity element has a closed fixed set of empty interior. In any cylinder one can prescribe different bits at a fresh pair of coordinates related by that element. The Baire category theorem applies to the countably many complements.

**Lemma 3.** On this free shift, and on any free minimal action by homeomorphisms on a nonempty compact metrizable space, every nonmeager Borel subspace \(Y\) satisfies

\[
                       \operatorname{asdim}Y\ge\operatorname{asdim}G .
\]

**Proof.** In both cases we find an \(R<\infty\) and a set \(A\subseteq G\) such that every group element lies within \(R\) of \(A\) and every finite subset of \(A\) embeds isometrically into \(Y\).

In the shift, the Baire property gives a nonempty basic open set \(V\) on which \(Y\) is comeager. Let \(D\) be the finite set of prescribed coordinates. Take \(R\) bounding the lengths in \(DD^{-1}\) and choose a maximal subset \(A\) of group elements pairwise more than \(R\) apart, by greedy enumeration. Maximality gives the distance bound to \(A\).

For finite \(A_0\subseteq A\) the prescriptions \(a^{-1}V\), \(a\in A_0\), involve disjoint coordinate sets \(a^{-1}D\). An intersection of \(a^{-1}D\) and \(b^{-1}D\) would give \(ba^{-1}\in DD^{-1}\). The prescriptions therefore have a nonempty open intersection in the free part, by density. On that intersection every \(a^{-1}Y\) is comeager, so some \(x\) satisfies \(ax\in Y\) for all \(a\in A_0\). Freeness makes \(a\mapsto ax\) isometric.

For the minimal action take a nonempty open \(V\) on which \(Y\) is comeager. Choose \(x\) outside all translates of the meager set \(V\setminus Y\). Then \(A=\{a:ax\in V\}\) itself embeds into \(Y\). By minimality the translates of \(V\) cover, and by compactness finitely many suffice. If \(gx\in fV\) for one of these translates then \(f^{-1}g\in A\) and its distance from \(g\) is \(|f|\). Take the largest of these finitely many lengths as \(R\).

Now assume \(\operatorname{asdim}Y\le d<\infty\). Send each group element to a point of \(A\) within \(R\). For fixed \(r\) use the partition of \(Y\) at radius \(r+2R\), with diameter bound \(W\). On each finite ball in \(G\), compose the chosen map with an isometric embedding of its finite image into \(Y\). Pull back the partition by this composition. Diameters are at most \(W+2R\), and each radius-\(r\) test meets at most \(d+1\) cells since its image lies in the radius-\((r+2R)\) ball about the image of its center.

Exhaust \(G\) by these balls and extend each partition arbitrarily to the rest of \(G\). By a diagonal subsequence make each pair's equivalence indicator eventually constant. The limit is an equivalence relation with the required diameter and overlap, since any failure has a finite witness. This proves \(\operatorname{asdim}G\le d\). \(\square\)

### 3.2. The optimal lower limit on a comeager set

**Proof of Theorem B.** First use fixed schedules. Whenever \(\operatorname{asdim}G\ge m\ge1\), the points with lower limit of \(M\) above \(1/(m+1)\) for any listed entry are covered by countably many Borel sets of dimension at most \(m-1\), by Lemma 1. This uses (1) separately for each entry. Each set is meager by Lemma 3. Remove all these sets for all such \(m\), together with their countably many translates, which remain meager under homeomorphisms. This gives the invariant comeager set for (5), using (3) for \(Q\). Dimension zero needs only the bound one.

For orbit-invariant Borel schedules it suffices to show that every invariant Borel set is meager or comeager. A nonmeager invariant set is comeager on some nonempty open set and hence on the union of its translates. That union is the whole space in the minimal case. In the shift it is dense open, since two finite prescriptions can be made compatible by translating one off the other. Thus each integer coordinate of each schedule has a comeager level set, by countability and the Baire category theorem. On the intersection of all these level sets the schedules are fixed. The intersection is invariant, so the first argument applies.

For attainment write \(d=\operatorname{asdim}G\). When \(d=\infty\), equality follows from (5) and nonnegativity, even with singleton partitions. For finite \(d\) we give the case of [CJMST, Theorems 4.8(b) and 4.2] that we need. We work on the given Polish space with its free continuous action.

**Two colors at a fixed radius.** Fix \(R\). We construct two disjoint Borel sets whose union is comeager. In each set the components for steps of length at most \(R\) are finite. We will have a Borel choice of origin, constant on each such component and in its orbit.

Build increasing Borel sets \(U_n\), starting with \(U_0=\varnothing\). At each stage there is a Borel map \(f_n:X\to X\) with \(\rho(x,f_n(x))\le m_n<\infty\), constant on pairs at distance at most \(R\) in \(U_n\). Start with the identity and \(m_0=0\). In passing from \(U_n\) to \(U_{n+1}\), choose a nonempty open patch \(A_n\) inside a prescribed nonempty basic open set. Use each basic open set once at each parity of \(n\), with repetitions if needed.

Here are the choices at one step. Put \(m=m_n\), \(L=2m+R\), \(N=m+R+L\) and \(C=m+N\). Take \(A_n\) so small that distinct points in it are at distance greater than \(2C+R\). This is possible by freeness and continuity, separating a point from its finitely many nontrivial translates in that ball. Set
\[
                    U_{n+1}=U_n\cup K_L A_n .
\]
Move \(f_n(x)\) to a point of \(A_n\) within distance \(N\) if there is one, using the first qualifying translate, and leave it fixed otherwise. This gives \(f_{n+1}(x)\) with \(m_{n+1}=C\). Old pairs keep equal images. If one endpoint of a pair at distance at most \(R\) lies in \(K_L A_n\), both new images lie in \(A_n\), and their distance is at most \(2C+R\). Hence they coincide.

Color \(U_{n+1}\setminus U_n\) by \(n\bmod 2\). For a point \(x\) of color \(i\), look for the first \(n\) of opposite parity with
\[
              x\in U_n,\qquad K_{m_n+R} f_n(x)\subseteq U_{n+1}.
\]
Keep only the colored points passing such a test. They form a comeager set. Indeed the union of the patches of each parity is dense open. A point in both unions is colored, and its visit to an opposite patch works since \(K_{m_n+R}f_n(x)\subseteq K_L A_n\). A neighbor of the same color at distance at most \(R\) then lies in \(U_{n+1}\), hence already in \(U_n\). It has the same \(f_n\)-image and passes the same test. By symmetry the first successful indices agree. Taking this image as origin gives the required Borel map. Each component is finite since its points lie within the same finite radius of that origin.

**Using both colors.** At radius \(s\le R\), a group partition of diameter \(b\) with overlap at most \(d+1\) gives such a partition on either color. In one color group together only points with the same origin, according to the group partition on their coordinates from that origin. The coordinate is unique by freeness and Borel by countable search. The right-invariant metric is exactly the orbit metric in these coordinates. Each radius-\(s\) test in that color uses a single origin.

Fix a target radius \(r\). In Lemma 2 with \(T=K_r\) and old diameter \(w\), we can take \(A=K_{r+w+1}\). Thus a partition of the tested subspace at radius \(2(r+w+1)\) with diameter \(b\) suffices. The new diameter is at most \(2w+2(r+w+1)+b\). Starting with \(w=0\), choose a group partition for this first test. Its diameter fixes the bound needed for the next old diameter, so choose a second group partition for the resulting test. Now take \(R\) at least as large as both test radii. Apply Lemma 2 first to one color and then to the other using the respective group partitions. The second coarsening preserves the first overlap bound. This gives a bounded Borel partition of \(X\) with the required overlap at radius \(r\) on a comeager set.

Intersect these sets over the radii and take an invariant comeager Borel subset by intersecting all translates of a dense \(G_\delta\) inside it. Restricting the partitions gives Borel asymptotic dimension at most \(d\) there. Apply Section 2.2 to this subspace. That construction already gives partitions of the whole space. Both scores have lower limit at least \(1/(d+1)\) on the subspace for all the prescribed sequences. Applying the upper bound to this increasing sequence gives equality on an invariant comeager Borel set. \(\square\)

### 3.3. Examples

**Example 4.** On the free binary shift of \(\mathbb Z^m\), \(m\ge1\), the optimal uniform guarantee in (4) is \(1/(m+1)\). In particular the answer to the opening question is negative.

**Proof for the group.** Use the sup norm and number the coordinates from \(1\) to \(m\). Put \(k=m+1\). At radius \(r\) take an integer \(s>2r\). At \(x\in\mathbb Z^m\) choose the first \(i\in\{0,\ldots,k-1\}\) missed by all \(m\) residues \(\lfloor x_j/s\rfloor\bmod k\). Assign \(x\) the label
\[
             \left(i,\left(\left\lfloor
                   \frac{\lfloor x_j/s\rfloor-i}{k}
                   \right\rfloor\right)_{1\le j\le m}\right).
\]
Its fibers have diameter at most \(ks\). Two points in one test ball differ by at most one in each integer quotient \(\lfloor x_j/s\rfloor\). If they chose the same \(i\), no quotient crosses a division at residue \(i\), since that would require the larger quotient to have this residue. Thus each test meets at most \(k\) fibers.

For the reverse inequality, use the cubical form of Sperner's lemma. Color the vertices of the integral grid \([0,H]^m\) by \(0,\ldots,m\), forbidding \(0\) on every lower face and \(j\) on the upper face in coordinate \(j\). Some unit cube then contains every color. For completeness, triangulate by coordinate order. The number of fully colored top simplices is odd, by induction from the single vertex in dimension zero. One can count full colorings by nested flags of faces with successive color sets \(\{0\},\{0,1\},\ldots,\{0,\ldots,m\}\). A full coloring gives exactly one such flag, and a missing color gives none. Count incidences with facets displaying all colors \(0,\ldots,m-1\). A fully colored simplex contributes once. Any other simplex contributes twice or zero times. Interior facets cancel in pairs. The only contributing boundary is the upper face in coordinate \(m\), where the induction hypothesis applies.

Suppose a bounded partition has diameter at most \(W\) and every unit ball meets at most \(m\) cells. Take an integer \(H>W\). Give each cell meeting a lower face the index of one such face, and use color zero otherwise. No cell can meet two opposite faces. The resulting coloring satisfies both boundary rules. All the vertices of the unit cube given by the lemma lie in a single unit ball, a contradiction. This argument also works for a lattice embedded in any countable group with a proper length. One group ball about the identity contains all unit displacements of the lattice. A uniform group diameter bound permits only finitely many lattice displacements and hence bounds their sup norms.

**Proof for the shift.** We give the lattice case of the dimension transfer in [CJMST, Theorem 4.2]. For every radius \(R\) we will cover the free shift by \(9^m\) Borel sets, each with a Borel origin constant on pairs at distance at most \(R\). Choose an integer \(s>R\) and a maximal Borel set \(D\) with distinct points more than \(4s\) apart. To construct it, enumerate the basic open sets having that separation internally. They cover by freeness and continuity. At each step add all points of the next open set more than \(4s\) from the points previously chosen. These are Borel tests over finitely many translates. The union has the required separation and every point is within \(4s\) of it.

Group the displacements \(g\) of sup norm at most \(4s\) by the vector of quotients \((\lfloor g_j/s\rfloor)_j\), whose entries lie between \(-4\) and \(4\). For each vector use the set of points \(x\) for which some such \(g\) takes \(x\) into \(D\). Choose the first such \(g\) and use \(gx\) as origin. For \(x,y\) in this set at distance at most \(R\), the chosen displacements differ by less than \(s\) in each coordinate. Their origins are within \(R+s\) and must coincide.

Now use the last coarsening argument of Section 3.2, with \(9^m\) rounds in place of two. The number of sets is independent of \(R\). Thus all test radii can be chosen in advance, each using the preceding diameter bound, and then \(R\) can be taken to dominate them all. The final partition has the required overlap on the entire shift. Lemma 3 and the Baire category theorem prevent a countable cover by subspaces of smaller dimension. This proves \(D(X)=m\) and Theorem A gives the stated optimum. For the opening question, (5) gives a point with lower limit at most \(1/3\) for the square samples and hence infinitely many scores strictly below \(1/2\). \(\square\)

**Example 5.** Both groups

\[
         \bigoplus_{j\ge1}\mathbb Z,\qquad
         W=\left(\bigoplus_{j\in\mathbb Z}\mathbb Z\right)
                   \rtimes\mathbb Z
\]

have free shifts with value zero in (4) and (5). In \(W\) the last factor shifts the lamp indices. Both groups are amenable and contain \(\mathbb Z^m\) for every \(m\). The embedded lattice argument of Example 4 gives infinite ordinary dimension for both groups, since each ambient diameter bound allows only finitely many displacements in each embedded lattice. Lemma 3 now rules out even a countable cover by subspaces of individually finite Borel asymptotic dimension.

Both orbit relations are nevertheless hyperfinite by the metabelian theorem [P2M, Theorem 1.1]. The direct sum is abelian. For \(W\) the height homomorphism takes values in \(\mathbb Z\), so the commutator subgroup lies in its kernel, which consists of the commuting lamps. This proves the needed metabelian hypothesis. Only the assertions of hyperfiniteness use [P2M].

### 3.4. One exhaustion and different schedules

Suppose \(E\) is hyperfinite. We can always take an increasing exhaustion \(H_i\) by admissible partitions. Indeed start with any increasing finite-class Borel exhaustion \(R_i\) and include equality as \(R_0\). At \(x\) use the largest \(j\le i\) with \(|R_j[x]|\le i\), for \(i\ge1\). If \(y\in R_j[x]\), then \(R_l[y]=R_l[x]\) for all \(l\ge j\). Thus \(y\) chooses the same \(j\). Sizes are Borel by enumerating the group translates and testing for distinct elements. The choices increase with \(i\), and any given finite \(R_j[x]\) eventually fits. This proves the assertion.

Fix any such exhaustion. Write \(T_n(x)\) for the first index \(i\ge1\) with

\[
            \{x\}\cup(\operatorname{supp}\mu_n)x
                               \subseteq H_i[x].
 \tag{8}
\]

This time is Borel and finite by the finite support and exhaustion. For any Borel probability \(\nu\) on \(X\) take strictly increasing integers \(t(n)\) large enough that

\[
                     \nu\{x:T_n(x)>t(n)\}\le 2^{-n}.
\]

The sum of these probabilities is finite. Almost every point therefore has both scores equal to one for all sufficiently large \(n\). No invariance of \(\nu\) enters the proof. One can even accommodate countably many prescribed probabilities by applying the argument to a positive weighted average of them.

On either shift of Example 5 this very schedule has both lower limits zero on a comeager set. Moreover no countable collection of fixed schedules can supply even one positive lower limit at each point. For any advance choice of such a list, Theorem B produces one common comeager set of failure.

## 4. Schedules that agree eventually

The converse in Theorem C allows extra freedom. At each time \(n\) and point \(x\) one may replace \(\mu_n\) by a finitely supported probability \(\mu_{n,x}\) with Borel coordinate weights, provided

- for each fixed \(x\) it satisfies (1), written with \(\Delta_{n,x}\), and
- for each \(xEy\) the probabilities \(\mu_{n,x}\) and \(\mu_{n,y}\) agree for all sufficiently large \(n\).

In this section \(M_n\) and \(Q_n\) use the indicated samples. The extra freedom includes looking along subsequences whose indices agree eventually on each pair. We first record why a bounded number of surviving classes suffices.

**Lemma 6.** Suppose \(H=\bigcup_i H_i\subseteq E\) with \(H_i\) increasing finite-class Borel equivalence relations. If each orbit contains only finitely many \(H\)-classes, then \(E\) is hyperfinite.

**Proof.** From \(x\) enumerate the orbit by enumerating \(G\) starting with the identity. Retain the first point of each \(H\)-class. This gives a finite set \(R(x)\) including \(x\), with membership determined by Borel tests. Set

\[
                     V_i(x)=\bigcup_{z\in R(x)}H_i[z].
\]

Equality of \(V_i\)'s is a Borel equivalence relation. For points in the same orbit test membership along its enumeration. Points in different orbits have disjoint nonempty sets. The classes are finite since \(x\in V_i(x)\). The relations increase since \(V_{i+1}(x)\) is the \(H_{i+1}\)-saturation of \(V_i(x)\). For \(xEy\) the two sets \(R(x),R(y)\) pair up inside \(H\). At some common stage all the finitely many matched pairs belong to \(H_i\), giving \(V_i(x)=V_i(y)\). \(\square\)

### 4.1. Constructing the schedules

**Proof of Theorem C, forward direction.** Use \(H_i\) and \(T_n\) from Section 3.4 for the fixed samples. Set

\[
           t_n(x)=n+\max\{T_i(y):i\le n,\ y\in H_n[x]\}.
 \tag{9}
\]

The maximum over this nonempty finite set is Borel by orbit enumeration. It cannot decrease, so the deadlines increase strictly. Once \(x,y\) meet in the exhaustion, their later schedules agree. Since \(t_n(x)\ge T_n(x)\), both scores are one at every time. \(\square\)

### 4.2. Controlling the sizes of earlier mergers

For the converse the partitions \(P_i\) may have cells of unbounded diameter even at one stage. We will use the size estimate in Lemma 1 and split into short-step components after each merger. There is a further issue. Points that start agreeing only at the present stage can bring earlier mergers of different sizes. We need a common radius covering all those mergers. Recomputing the bounds from a shorter common tail will only increase them.

Assume (6), allowing the varying probabilities above. Write \(a(x)\) for the lower limit in (6). This is Borel since one can enumerate the finite supports by testing positive weights and use (2). If \(y=hx\), eventually both points use the same partition and probability on \(G\), so their scores \(M\) differ by at most \(\Delta_{n,x}(h)\). Hence \(a\) is invariant.

At \(x\) choose the least integer \(d\ge0\) for which every point of its orbit eventually has score at least

\[
                      \beta=\frac{2}{d+2}.
\]

The starting time may depend on the point. Such a \(d\) exists since \(a(x)>0\) and we can take \(2/(d+2)<a(x)\). The choice is invariant and Borel by countable orbit enumeration. Work on one piece of constant \(d\). The resulting exhaustions can be combined stage by stage.

Choose positive integer size bounds \(b_i\) for \(P_i\). Set

\[
 \begin{aligned}
 c_n(x)&= b_{t_n(x)}\,|\operatorname{supp}\mu_{n,x}|,\\
 q_n(x)&=\max\{n,c_1(x),\ldots,c_n(x)\}.
 \end{aligned}
 \tag{10}
\]

The sequences \(q_n\) are nondecreasing and agree eventually at each pair in \(E\). Indeed the \(c_n\)'s agree eventually and the term \(n\) eventually dominates the finitely many initial discrepancies.

Let \(Y_m\) consist of points in the piece where the score is at least \(\beta\) at all times \(n\ge m\). On \(Y_m\) let \(E_m\) mean orbit equivalence together with equality of the tails

\[
                   (t_n,\mu_{n,\cdot},q_n)_{n\ge m}.
\]

Off \(Y_m\) use singletons. The \(E_m\) are Borel and increase to the orbit relation on the piece. An \(E_m\)-class need not be finite.

For every \(x\) on the piece define integers \(R_{k,m}(x)\) for \(k\ge0\) and \(m\ge1\). Start with \(R_{0,m}(x)=m\). Given \(R=R_{k,m}(x)\), choose the least \(N\ge m\) satisfying

\[
       \Delta_{i,x}(h)<\beta-1/(d+2)
          \quad(i\ge N,\ h\in K_{2R}).
 \tag{11}
\]

Existence follows from (1) at \(x\) and finiteness of the ball. To test the strict bound in (1), it suffices to test all finite subsets of \(G\). Indeed only their intersections with the support and its right translate matter, so the supremum is a maximum over finitely many traces. Each test is Borel by the coordinate hypothesis and there are countably many finite sets. Set

\[
                    R_{k+1,m}(x)=2R\,q_N(x)\,|K_R|.
 \tag{12}
\]

These choices depend only on the indicated tail, hence are constant on \(E_m\)-classes. They satisfy

\[
                    R_{k,m}(x)\le R_{k,m+1}(x).
 \tag{13}
\]

Indeed this holds at \(k=0\). Increasing \(m\) and \(R\) in (11) only imposes more conditions on a candidate \(N\), so the least \(N\) cannot decrease. Now use monotonicity of \(q_N(x)\) in (12). This proves (13) by induction.

### 4.3. Merging representatives

Starting with equality \(H_0\), construct increasing finite-class Borel relations \(H_m\subseteq E_m\) such that

\[
                     H_m[x]\subseteq K_{R_{m,m}(x)}x .
 \tag{14}
\]

Fix \(m\ge1\). In an \(E_m\)-class in \(Y_m\) take \(R=R_{m-1,m}\) and its index \(N\) in (11). These numbers are common to the class. Each old \(H_{m-1}\)-class lies within radius \(R\) of every one of its members by (13) and (14), with the initial case given by equality. Thus it has at most \(|K_R|\) members.

At the least point \(z\) of each old class choose a maximizing cell of \(P_{t_N(z)}\) for \(\mu_{N,z}\), as in Lemma 1. Give the entire old class that label. Within the \(E_m\)-class, merge equal labels and split each resulting fiber into components for steps of length at most \(2R\). Off \(Y_m\) use singletons. Old mergers survive because each old class has one label and diameter at most \(R\), and \(E_{m-1}\subseteq E_m\) for \(m>1\).

Inside this \(E_m\)-class all representatives use the same support and stage. For a common label there are at most \(c_N\) possible representatives by the inverse-translate count of Lemma 1. The fiber therefore has at most \(q_N|K_R|\) points. The components have diameter at most \(2R q_N|K_R|\), exactly the next bound (12). This proves finiteness and (14). All choices are Borel. Representatives are found in finite balls, equality of labels is tested by the common partition on sampled points, and connectivity by enumeration of finite paths. No choice of a representative of an infinite \(E_m\)-class is required.

For \(x\in Y_m\) consider the points of \(K_m x\cap E_m[x]\). Their old representatives belong to \(K_{2R}x\) since \(R\ge m\). Each named cell has mass at least \(\beta\) from its representative at time \(N\). By (7) and (11) it has mass strictly above \(1/(d+2)\) from \(x\), using equality of the sample probabilities. Thus there are at most \(d+1\) names. Equal names in the test set stay together after splitting, since its diameter is at most \(2m\le2R\).

Any \(d+2\) points in one orbit eventually belong to \(K_m x\cap E_m[x]\) for their first point \(x\in Y_m\), because \(E_m\) exhausts the orbit relation and the balls increase to the orbit. Two must then merge. Consequently \(\bigcup_m H_m\) has index at most \(d+1\) there. Lemma 6 proves hyperfiniteness of the piece. This proves the converse, and (3) gives the version for \(Q\). \(\square\)

### 4.4. A single waiting time to bound

The converse of Theorem C also holds for a countable list. Each entry may have its own sequence of partitions, schedule and point-dependent samples as above. For either score suppose that every point has a positive lower limit for some entry.

By (3) we can use \(M\). For each entry the lower limit is Borel and invariant by Section 4.2. Indeed, freeze the sample and partition sequences at one endpoint of an orbit pair. At the other endpoint this changes only finitely many terms, and (7) makes the difference tend to zero. Choose the first successful entry at each point. Its index is Borel and constant on orbits. Pair this index with the stage number to enumerate the available partitions. Each pair retains its own size bound. Use the selected samples and the paired deadlines. They still agree eventually on every orbit pair, so the single-entry converse applies.

Here is another consequence, this time for samples taken with the fixed \(\mu_n\). Suppose we are given countably many hyperfinite Borel subrelations \(L_j\subseteq E\) such that for every \(x\), some \(j\) satisfies

\[
                     \liminf_n M_n(L_j,x)>0 .
 \tag{15}
\]

The score is defined by (2) even for infinite classes. By (7) choose invariantly and Borelly the first pair \((j,\beta)\) from an enumeration with rational \(\beta>0\) strictly below that lower limit. On its invariant piece take an admissible increasing exhaustion \(P_i\) of \(L_j\) as in Section 3.4. Use this exhaustion to define \(f_n(x)\) as the first \(i\) with \(M_n(P_i,x)\ge\beta\), defaulting to one if none exists. This is Borel. The default occurs only finitely often at each point, since on a finite sample all pairs in the same \(L_j\)-class have met by some finite stage.

**Corollary 7.** Under (15), \(E\) is hyperfinite if and only if this single function \(f\) has a Borel bound \(b:X\to\mathbb N^{\mathbb N}\) satisfying

\[
 \begin{aligned}
        f_n(x)&\le b_n(x) \text{ eventually for every }x,\\
        b_n(x)&= b_n(y) \text{ eventually for each }xEy.
 \end{aligned}
\]

**Proof.** An exhaustion \(H_n\) of \(E\) gives the bound \(\max_{y\in H_n[x]} f_n(y)\). Conversely take deadlines \(n+\max\{n,b_1(x),\ldots,b_n(x)\}\). These increase strictly and agree eventually by the argument of (10). At each point they eventually attain at least the chosen share by monotonicity of the stage partitions. Apply Theorem C on each piece. \(\square\)

Requiring such a bound for every Borel function is Boykin–Jackson Borel boundedness [CS, Definition 3.3]. The corollary assumes (15) and identifies a particular function whose bound suffices. It leaves the existence of those subrelations and of the bound as separate questions.

## 5. Two changing cells can carry almost everything

There is a distinction between a large stage cell and a fixed class of the union relation. We illustrate it at the half threshold on a nonsmooth action of \(\mathbb Z\).

**Example 8.** Prescribe any countable collection of finitely supported right Reiter sequences on \(\mathbb Z\). There are a free Borel \(\mathbb Z\)-action and one increasing sequence \(P_n\) of admissible partitions with the following properties.

1. For every point and each prescribed sequence the lower limits of both scores are at least \(1/2\). For uniform samples on \(\{0,\ldots,n-1\}\) they are exactly \(1/2\).
2. Every class of \(P=\bigcup_n P_n\) is finite and has limiting sample mass zero at every point.
3. No Borel set meets a nonempty finite number of \(P\)-classes in every orbit.

**Proof.** Add the uniform samples to the collection and enumerate it as \((\mu_n^j)_{n\ge0}\) for \(j\ge0\), using repetitions if necessary. Use the uniforms on \(\{0,\ldots,n\}\) as entry zero, reindexing by one. In each sequence the largest atom tends to zero. Otherwise atoms of size at least \(\delta>0\) occur along a subsequence. Translating each such atom by a fixed list of more than \(2/\delta\) distinct integers gives masses at least \(\delta/2\) for all sufficiently late terms, by (1). This is impossible.

**An odometer adapted to the samples.** Start with \(q_0=1\) and \(t_0=0\). Given \(q_k,t_k\), choose a multiple \(q_{k+1}\ge8q_k\) so large that
\[
       2|g|\le q_{k+1}\qquad
       (g\in\operatorname{supp}\mu_n^j,\ j\le k,\ n<t_k).
\]
There are only finitely many requirements. For \(i=k+1\) put \(a_i=4(2q_i+1)\) and choose \(t_i>t_k\) so late that each atom of \(\mu_n^j\) has mass at most \(1/((i+1)(a_i+1))\) whenever \(j\le i\) and \(n\ge t_i\).

Use centered residues \(x_i\in[-q_i,q_i)\cap\mathbb Z\) with \(x_{i+1}\equiv x_i\pmod{2q_i}\). Call the increment \(x_{i+1}-x_i\) good if it is \(0\) or \(2q_i\). Let \(X\) consist of the sequences with all sufficiently late increments good. This is a Borel space. Add integers to each residue modulo \(2q_i\), always taking the centered representative. A good increment gives \(2|x_{i+1}|<q_{i+1}\), so for each fixed integer \(g\) we have \((g+x)_i=x_i+g\) for all sufficiently large \(i\). This proves invariance and the action is Borel. If an integer fixes a point, comparison at a sufficiently late coordinate gives \(x_i+g=x_i\), hence \(g=0\). Conversely, if \(y_i-x_i\) is eventually constant, adding that constant takes \(x\) to \(y\), since the later residues determine all earlier ones.

Write \(l(x)\) for the least \(l\) for which every increment indexed by \(i\ge l\) is good. At level \(L\) group points with a common \(1\le l\le L\) if their increments agree at every index \(i\ge l+1\). Use singletons elsewhere. These Borel partitions increase. Points grouped together differ by a translation of size at most \(2q_{L+1}\), by taking their difference at index \(l+1\). At times \(t_k\le n<t_{k+1}\) use level \(k+2\) as \(P_n\). Each union class is finite since the rule for a fixed \(l\) stabilizes. Freeness and the atom estimate imply that every fixed class has limiting mass zero at every point, even for a right Reiter sequence outside the list.

**Counting the two cells.** Fix \(x,j\) and take \(k\ge\max(1,j,l(x))\). At the specified times, \(z=g+x\) for a sampled \(g\) has \(z_i=x_i+g\) for all \(i\ge k+2\), by the support bound and the margin of the good increments. If the increments of \(z\) at \(k,k+1\) are both good then
\[
       g=z_k+2e q_k+2e' q_{k+1}-x_{k+2},
       \qquad e,e'\in\{0,1\}.
\]
There are at most \(a_k\) such integers. Their total mass is at most \(1/(k+1)\). Every other sample has \(l(z)=k+1\) or \(k+2\). Within each of these two groups all increments from \(k+2\) onward agree, so each group lies in one cell. Allowing the extra increment at index \(l\) keeps the first group together even when the increment at \(k+1\) varies. The two cells carry mass tending to one. Cauchy–Schwarz gives the lower limit for \(Q\), and \(M\ge Q\) gives the other.

For the uniform samples, every set's mass changes by at most \(1/(n+2)\) between successive times. If the maximum over final classes were eventually at least \(1/2+\delta\) for some \(\delta>0\), then the winning class would still have mass above \(1/2\) at the next time for all large \(n\). The winner would stabilize, contradicting the zero limit for that class. Since the stage scores are bounded by the final maximum, both lower limits equal \(1/2\).

**Failure of finite selection.** In fact no Borel set \(S\) meeting every orbit can meet each in only finitely many points. Embed binary sequences \(u\) by taking \(x_0=0\) and \(x_{i+1}-x_i=2q_i u_i\). This gives an injective Borel map \(c\) into \(X\). Finite bit changes give eventually constant differences, hence stay in one orbit. The sets \(A_g=\{u:g+c(u)\in S\}\) cover the binary space. By the Baire category theorem, some \(A_g\) is nonmeager, hence comeager on a nonempty open cylinder. Every single-bit flip outside its finitely many prescribed coordinates preserves this cylinder and is a homeomorphism. Choose \(u\) in the cylinder whose images under all these flips lie in \(A_g\), using countable intersection. Their images under \(g+c\) are infinitely many distinct points of \(S\) in one orbit. Since each union class is finite, this proves 3. \(\square\)

This example also explains why the finite-index conclusion of Section 2.2 was a property of the particular construction there. A positive lower limit by itself need not give the winning sequence that property.

## 6. Sources and scope

The paper develops the Paradoxical research note *How much can a class capture by a fixed stage?*, especially Theorems 1, 4 and 6. The finite-index proof comes from the direct argument, Section 5.1. The note also treats a specified rule for merging classes. Here the objects being optimized are the partitions themselves. Section 4 adapts the proof to arbitrary sequences by splitting the merged fibers at each step. This requires only a cardinality bound at each stage. We use no assertion that every amenable action admits schedules satisfying (6).

## References

**[CJMST]** Clinton Conley, Steve Jackson, Andrew Marks, Brandon Seward and Robin Tucker-Drob, [*Borel asymptotic dimension and hyperfinite equivalence relations*](https://arxiv.org/abs/2009.06721v3), arXiv:2009.06721v3 (2022), Lemma 3.1, Theorems 4.2 and 4.8, Corollary 5.5 and Theorems 7.1 and 7.3.

**[CS]** Samuel Coskey and Scott Schneider, [*Cardinal characteristics and countable Borel equivalence relations*](https://arxiv.org/abs/1103.2312v4), arXiv:1103.2312v4 (2016), Definition 3.3 and the proof of Theorem 1.3.

**[NV]** Petr Naryshkin and Andrea Vaccaro, [*Hyper-u-amenability and hyperfiniteness of treeable equivalence relations*](https://doi.org/10.1017/fms.2026.10171), Forum of Mathematics, Sigma **14** (2026), e29, Proposition 3.12.

**[P2M]** Prove2Me, [*Countable metabelian group actions and hyperfinite equivalence relations*](https://prove2.me/missions/Countable_Metabelian_group_actions_and_hyperfinite_equivalence_relations), Theorem 1.1, [accepted Lean solution](https://raw.githubusercontent.com/prove2me/formalpedia/main/envs/0df444a/Solutions/hex_c7/hex_8c/Sol_MetabelianHyperfinite_metabelianOrbit_hyperfinite.lean), 11 December 2026.
