The goal is truth, not credit.

# Hyperfinite subrelations with sparse errors in amenable actions

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*1 January 2027*

## Abstract

Fix a Borel action of a countable amenable group and countably many Borel sets, which may be sparse in every orbit. We construct one hyperfinite Borel subrelation of the orbit relation with a relative estimate on all these sets at once. In each listed set, points missing a given move can each distribute one unit of mass within that set, using finitely many group elements, with an arbitrarily small bound on the mass received at any point. The transfers are Borel, rational and available already at finite stages. They imply simultaneous agreement with the full orbit relation almost everywhere for every invariant probability on each listed restriction. For the whole space they show that the missed moves have upper Banach density zero uniformly over all starting points. This last statement also follows from a theorem of Elek and Timár. Stabilizers are arbitrary. RayjunWang proved on 31 December 2026 that the whole orbit relation is hyperfinite, so it has all these properties as well. Our construction adds bounds for the finite stages that depend only on the group and on the prescribed moves. It fixes finitely many colors of random variables in succession and tracks the conditional probabilities of failure in reverse order.

## 1. The question and the results

Partition the integers into intervals of length \(N\). The move by one stays inside an interval except at its last point. In a long sample the fraction of errors is close to \(1/N\), uniformly in the starting point. On the set of last points alone, the fraction is one. Which estimates can we arrange if we know the sets of interest before we choose the partitions?

Let a countable amenable group \(G\) act on a nonempty standard Borel space \(X\) by Borel automorphisms. Use a left action and denote its orbit relation by \(E\). For \(D\subseteq G\) put \(Dx=\{gx:g\in D\}\) and \(DY=\bigcup_{x\in Y}Dx\). All subrelations below are equivalence relations on the whole space unless a restriction is specified. A finite relation has finite classes. A hyperfinite Borel relation is an increasing union of finite Borel relations.

For \(H\subseteq E\) and finite \(T\subseteq G\) define

\[
        U_H(T)=\{x\in X:Tx\not\subseteq H[x]\}.
\]

These are the points at which \(H\) misses at least one move from \(T\). We will keep enlarging \(H\), so a success at a point persists.

**Theorem A.** Given Borel sets \(A_0=X,A_1,A_2,\ldots\), there is a hyperfinite Borel subrelation \(F\subseteq E\) with the following property. For each \(i\), finite \(T\subseteq G\) and integer \(h\ge1\), there is a finite \(L\subseteq G\) such that

\[
             |LY\cap A_i|\ge h|Y|
             \qquad (Y\subseteq A_i\cap U_F(T)\text{ finite}).       \tag{1}
\]

In fact every point of \(A_i\cap U_F(T)\) can distribute one unit of mass to points of \(A_i\) using moves in \(L\), with at most \(1/h\) received at any point. A single Borel rule with finitely many rational values does this for all the sources at once.

Here and throughout, a **transfer** from \(C\subseteq A\) into \(A\) with bound \(1/h\) and moves in \(L\) means a nonnegative Borel function \(m\) on \(X\times X\), zero unless \(x\in C\) and \(y\in Lx\cap A\), satisfying

\[
       \sum_y m(x,y)=\mathbf 1_C(x),\qquad
       \sum_x m(x,y)\le \frac{\mathbf 1_A(y)}h.                      \tag{2}
\]

The sums are finite since \(L\) is finite. Counting the mass from \(Y\) proves (1). The estimate applies even when \(A_i\) is sparse within each orbit. The recipient of mass from \(x\) need not lie in \(F[x]\).

We give two consequences up front. A left Følner sequence consists of finite nonempty sets \(B_j\subseteq G\) such that \(|gB_j\triangle B_j|/|B_j|\to0\) for every \(g\in G\). For countable groups we take the existence of such a sequence as the definition of amenability. A probability on \(A\) is invariant for \(E|A\) if it is preserved by Borel bijections between Borel subsets of \(A\) whose graphs lie in \(E\).

**Theorem B.** The same \(F\) has both of the following properties.

**(a)** For each finite \(T\) and every left Følner sequence,

\[
       \lim_{j\to\infty}\sup_{x\in X}
       \frac{|\{g\in B_j:gx\in U_F(T)\}|}{|B_j|}=0.                 \tag{3}
\]

**(b)** The invariant Borel set \(Z=\{x:F[x]=E[x]\}\) meets each \(A_i\) in a set of measure one for every \(E|A_i\)-invariant Borel probability on \(A_i\). In particular \(E|Z\) is hyperfinite.

In (3) we count group elements, including those with coincident images. We call this uniform zero upper Banach density. In the second assertion the equality at a point of \(A_i\) covers its entire ambient orbit, including points outside \(A_i\). There is no requirement that a probability on \(A_i\) extend to an invariant probability on \(X\).

### 1.1. Relation to earlier results

Weiss asked whether \(E\) is always hyperfinite [JK, Question 2.1]. RayjunWang proved on 31 December 2026 that it is [W]. So one can take \(F=E\) in Theorems A and B, and then no move is missed. His theorem concerns the limit of the finite relations. Our proof gives the finite stages in Section 1.2. Their classes and transfers have bounds that depend only on \(G\) and on the prescribed moves, for all actions and all sets \(A_i\) at once. We do not see how to obtain such bounds from his theorem. A sparse set of errors can meet every orbit. Section 5 gives an example. It also shows what Theorems A and B alone say about a Borel set on which \(E\) is not hyperfinite.

For free Borel actions, Conley, Jackson, Kerr, Marks, Seward and Tucker-Drob [CJKMST, Lemma 3.4] give disjoint Borel tiles covering a set of lower Banach density greater than \(1-\epsilon\). Each tile uses most of one of finitely many approximately invariant shapes. Our construction controls missed moves in a sequence of coarsenings. We impose no Følner condition on individual classes.

Elek and Timár [ET, Theorem 8] give a hyperfinite restriction on a single invariant set conull for every invariant probability of a uniformly Borel amenable Følner graph. Their Examples 1 and 2 include Schreier graphs of Borel actions of finitely generated amenable groups. For these actions their theorem gives the conclusion about \(Z\) in Theorem B with just \(A_0=X\). The transfers here give finite-stage bounds, work for countable groups and test any prescribed countable family of restrictions simultaneously. We prove Theorems A and B directly.

In a second paper Elek and Timár [ET2, Theorem 3] show that every uniformly Borel amenable Følner graph of bounded degree has a Borel partition into finite sets of uniformly bounded diameter and arbitrarily small relative boundary. Section 3.1 applies such partitions to representatives of the classes already built, so that the relations increase. This gives Theorem A for the list consisting of \(X\) alone, and with it Theorem B(a). We also give a direct proof of the partition result for the Schreier graphs we use. In that result the boundary of a part is compared with the whole part. For a prescribed set \(A_i\) we have to compare the errors in \(A_i\) with the points of \(A_i\). Lemma 2 does this for countably many sets in one construction.

### 1.2. The finite-stage assertion

Fix finite sets \(T_1\subseteq T_2\subseteq\cdots\) containing the identity and exhausting \(G\). We prove the following form of Theorem A. There are increasing finite Borel relations \(F_n\subseteq E\) and finite sets \(D_n,L_n\subseteq G\) containing the identity such that

\[
       F_n[x]\subseteq D_nx\qquad (x\in X),
\]

and, for \(0\le i\le n\), there is a transfer

\[
       A_i\cap U_{F_n}(T_n)\longrightarrow A_i
       \quad\text{with bound }1/n\text{ and moves in }L_n.           \tag{4}
\]

Each transfer has finite rational range. The sets \(D_n,L_n\) can be chosen using only \(G\) and the sequence \(T_n\). For fixed \(i,T,h\), take \(n\ge\max(i,h,1)\) with \(T\subseteq T_n\). The sources needed for \(F=\bigcup_nF_n\) form a subset of the sources in (4). Set the other rows to zero. This proves Theorem A from (4).

**Formal verification.** Lean proves Theorems A and B together, Lemmas 1–3, Corollary 4, Example 5 and Proposition 6, including the finite stages. It follows the arguments below. For Section 3.1 it uses the direct proof of the required partition result for Schreier graphs. The general graph theorem of Elek and Timár is outside its scope. Lean checks the formal statements and does not read this text.

## 2. Choosing local data and transferring the errors

Our first lemma concerns arbitrary tests of finite neighborhoods. The tests can be dependent. We need a finite list of possible values at each site, and a common bound on the set of sites read by any test, expressed in group coordinates.

**Lemma 1.** Let \(A\subseteq X\) be Borel, let \(R\subseteq G\) be finite with \(1\in R\), and let \(P\) be a finite nonempty alphabet. At each \(x\in A\) a test reads the labels in \(P\) at the sites \(Rx\). The failure decision is Borel in \(x\) and the tuple of labels indexed by \(R\). Give distinct sites independent uniform labels, using the same label for repeated sites. Write \(p_0(x)\) for the probability of failure.

There is a Borel labeling of \(X\) such that each failing center sends one unit of mass to centers in \(A\), with incoming mass at \(y\in A\) at most \(p_0(y)\). The transfers have finite rational range and use a finite set of moves depending only on \(R\).

**Proof.** Only finite experiments are needed to define the probabilities. We first arrange that a step of the construction changes at most one label in each test.

Join distinct sites \(z,z'\) whenever \(z'\in RR^{-1}z\). This Borel graph has degree at most \(|RR^{-1}|-1\). Two distinct sites in any one test are adjacent. To color the graph, fix an injective Borel binary code for points of \(X\), available from a countable separating family. For each \(g\in RR^{-1}\) with \(gz\ne z\), record a coordinate distinguishing \(z\) from \(gz\), together with the bit of \(z\) there. For a fixed point of \(g\) record any coordinate and its bit. Choose the first admissible list in a fixed enumeration, a Borel choice. Two points with the same list cannot be adjacent, by the entry for the move joining them. This gives countably many Borel independent sets. Start all sites at one color and process these sets successively, assigning each point a color unused at its possible neighbors under nonidentity moves. At most \(|RR^{-1}|-1\) colors are forbidden, even if a move fixes the point. Of the \(b=|RR^{-1}|\) colors take the first available. The later endpoint of each edge avoids the final color of the earlier endpoint. Each step is Borel, so this is a Borel coloring.

Fix the labels one color at a time. Let \(p_j(x)\) be the probability of failure at \(x\in A\) with the first \(j\) colors fixed and fresh independent uniform labels at the remaining sites of that test. These are probabilities of finite experiments with the previously selected values inserted as constants. We may sample one fresh label per remaining color, since all the sites of any given test have distinct colors. No conditioning on the event that a random global labeling made those selections is involved.

A site \(z\) of color \(j\) occurs in the tests at exactly the centers

\[
                        C_z=A\cap R^{-1}z .
\]

These sets are disjoint for distinct sites of the same color. For each \(z\) choose a label minimizing the sum of the new failure probabilities over \(C_z\), breaking ties by a fixed order on \(P\). The average over its labels gives the old sum, and other choices of that color do not enter these tests. Thus

\[
                  \sum_{x\in C_z}p_j(x)
                   \le \sum_{x\in C_z}p_{j-1}(x).                   \tag{5}
\]

All choices are Borel. We list distinct centers and sites by finitely many group moves, discard duplicates, and calculate probabilities by enumeration. Each probability belongs to a fixed finite set of rationals since a test uses at most \(|R|\) independent variables.

Now run the accounting backwards. At step \(j\), use the sets \(C_z\) of this color together with singletons for unaffected centers as a partition of \(A\). On each block \(C\) we have (5). If \(d_C=\sum_{y\in C}p_{j-1}(y)>0\), use the transition probabilities

\[
               K_j(x,y)=p_{j-1}(y)/d_C\qquad (x,y\in C).
\]

Use the identity on a block of zero denominator, and put zero between blocks. The rows sum to one. For \(y\in C\) we have

\[
                  \sum_{x\in C} p_j(x)K_j(x,y)\le p_{j-1}(y).
\]

Indeed, in the positive case the left side is \(p_{j-1}(y)\) times a ratio at most one by (5). In the zero case all the \(p_j(x)\) vanish.

At the end of the labeling \(p_b\) is the indicator of the failure set. Start with that amount at each center and use \(K_b,K_{b-1},\ldots,K_1\) in this order. Nonnegativity and the last inequality bound the successive loads by \(p_{b-1},\ldots,p_0\). Every unit keeps its total mass. More precisely the transfer matrix on \(A\) is the product

\[
                     \operatorname{diag}(p_b)K_b\cdots K_1 .
\]

Extend it by zero outside \(A\times A\). Each transition uses moves in \(R^{-1}R\), since any two centers of a block can pass through the site they share. The product uses moves in \((R^{-1}R)^b\). Each block has size at most \(|R|\), so both the ratios and the finite sums of products take only finitely many rational values. Enumeration by the finite move sets gives Borel entries throughout. \(\square\)

## 3. Enlarging a finite relation

**Lemma 2.** Let \(H\subseteq E\) be a Borel equivalence relation with \(H[x]\subseteq Dx\) for a finite symmetric \(D\subseteq G\) containing the identity. Given a Borel set \(A\), finite \(T\) containing the identity and integer \(h\ge1\), there is a Borel equivalence relation \(H'\) between \(H\) and \(E\) with a finite displacement set \(D'\). There is a transfer from \(A\cap U_{H'}(T)\) into \(A\) with bound \(1/h\), finite rational range and finite move set \(L\). Both \(D'\) and \(L\) can be chosen from \(G,D,T,h\) alone.

**Proof.** To put \(Tx\) in one new class we will choose a common site for representatives of all the old classes meeting \(Tx\). All these representatives lie in \(Vx\), where \(V=DT\). We first make it likely that every point of \(Vx\) chooses the same site.

By amenability choose a finite right Følner set \(Q\) containing the identity and a common subset \(I\subseteq\bigcap_{v\in V}Qv\) so that, with \(R=QV\),

\[
                            \frac{|I|}{|R|}>1-\frac1{2h}.            \tag{6}
\]

Indeed, take a nonempty finite \(B\) with \(\sum_{v\in V}|v^{-1}B\triangle B|<|B|/(4h)\) and let \(M\) be the union of these symmetric differences. For \(a\in B\) put \(Q=aB^{-1}\) and \(I=a(B\setminus M)^{-1}\). Each \(Qv\) contains \(I\) and is contained in \(a(B\cup M)^{-1}\). Hence \(|R|-|I|\le 2|M|<|B|/(2h)\le |R|/(2h)\), as required.

Give each site \(z\) a label consisting of \(|R|\) independent priorities uniform on \(\{1,\ldots,J\}\), where \(J\) will be fixed shortly. Different sites are independent. For any finite \(W\subseteq G\) and \(u\in X\) form the set of keys

\[
       \mathcal K_W(u)=
       \{(z,l):z\in Wu,\ 1\le l\le|\{w\in W:wu=z\}|\}.
\]

A key reads priority \(l\) at site \(z\). Let \(c(u)\) be the site of a least-priority key in \(\mathcal K_Q(u)\). Break ties by a fixed enumeration of the pairs \((q,l)\) representing keys \((qu,l)\). The test at \(x\in A\) succeeds if some key in \(\mathcal K_I(x)\) has strictly lower priority than every other key in \(\mathcal K_R(x)\). It reads only \(Rx\).

**Why multiplicities matter.** For each \(W\), counting the keys site by site gives \(|\mathcal K_W(x)|=|W|\), even when several moves reach the same site. At a fixed site \(z\) the keys of \(\mathcal K_Q(vx)\) form an initial segment of length \(|\{g\in Qv:gx=z\}|\). Thus for every \(v\in V\),

\[
      \mathcal K_I(x)\subseteq\mathcal K_Q(vx)
                \subseteq\mathcal K_R(x).
\]

On success the winning key belongs to every middle set and is its unique minimum. Therefore all \(c(vx)\) agree. Counting only distinct sites would lose the cardinalities needed for (6).

Take \(J=2h|R|^2+1\). By the union bound over ordered pairs, the probability of any tied priorities among the \(R\)-keys is at most \(|R|^2/J<1/(2h)\). By symmetry each key is the strict minimum with the same probability, at most \(1/|R|\) since these events are disjoint. Thus the probability of a strict minimum outside the \(I\)-keys is at most \((|R|-|I|)/|R|<1/(2h)\). Every failure is covered by these two events. Apply Lemma 1 to the alphabet of priority vectors, and keep the transfer rows at centers of disagreement. The incoming bound is \(1/h\).

For each \(u\), let \(r(u)\) be the least point of \(H[u]\) in a fixed Borel linear order. This is a finite Borel search in \(Du\). Set

\[
                   u\,H'\,w \quad\Longleftrightarrow\quad
                   c(r(u))=c(r(w)).
\]

This is a Borel equivalence relation containing \(H\). Two points so related reach a common site by moves in \(QD\). Thus \(D'=DQ^{-1}QD\) is a finite symmetric displacement set for \(H'\), and its classes lie in orbits. If all \(c(vx)\), \(v\in V\), agree, the representatives of \(x\) and all points of \(Tx\) choose the same site. Hence \(A\cap U_{H'}(T)\) is a subset of the centers of disagreement. Restrict the source rows of the transfer to this subset. Its bound persists. \(\square\)

**Proof of Theorem A.** Start at equality. In round \(n\ge1\) apply Lemma 2 successively for \(A_0,\ldots,A_n\), each time with \(T=T_n\) and \(h=n\). Use the most recent relation and displacement set at each step. Let \(F_n\) be the relation at the end of the round. For each \(i\le n\) the errors at the end are a subset of those at the step for \(A_i\), so keep just their rows of the corresponding transfer. Use the union of the finite move sets in the round for \(L_n\). This gives (4). All displacement and move sets are determined by successive finite choices made independently of the action and the listed sets. The increasing union \(F=\bigcup_n F_n\) gives Theorem A as explained in Section 1.2. \(\square\)

### 3.1. The whole space by small-boundary partitions

For \(A=X\) the enlargement in Lemma 2 also follows from [ET2, Theorem 3]. Keep \(H,D,T,h\) and the representatives \(r(u)\) from the lemma and its proof. Put \(S=DTD\cup(DTD)^{-1}\) and join distinct points \(x,y\) when \(y\in Sx\). This Schreier graph of the amenable group generated by \(S\) is uniformly Borel amenable and has the Følner property, whether or not the action is free [ET, Examples 1 and 2]. The theorem gives a Borel partition of \(X\) into finite sets \(P\) of uniformly bounded diameter in this graph such that

\[
    |\partial P|<\frac{|P|}{h|D|},\qquad
    \partial P=\{z\in P:Sz\not\subseteq P\}.
\]

Let \(u\,H'\,w\) mean that \(r(u)\) and \(r(w)\) lie in the same part. This Borel equivalence relation satisfies \(H\subseteq H'\subseteq E\) and has a finite displacement set. Suppose that \(r(x)\in P\) and \(r(tx)\notin P\) for some \(t\in T\). Since \(r(tx)\in DTD\,r(x)\), we have \(r(x)\in\partial P\). Let each such \(x\) spread its unit evenly over \(P\). At most \(|D|\) points share a representative, so each point of \(P\) receives at most \(|D|\,|\partial P|/|P|<1/h\). Since the parts are uniformly bounded, finitely many rational values and moves suffice.

This replaces Lemma 2 in the proof of Theorem A if only \(X\) is listed, and Theorem B(a) needs no more. To obtain \(D_n,L_n\) for all actions use the shift on \((2^{\mathbb N})^G\). Given an injective Borel code \(a:X\to 2^{\mathbb N}\), send \(x\) to the configuration \(g\mapsto a(g^{-1}x)\). This is a Borel equivariant injection. Its image is invariant, so each part that meets the image lies in it and pulls back with the same boundary bound. A sparse \(A\) is not covered, as \(\partial P\cap A\) can equal \(P\cap A\).

**The partition input for Schreier graphs.** Here is a second proof of the partition result in the case just used. It uses Lemma 2 once and the comparison theorem [SS, Theorem A] recalled in Section 4.3. The preceding deduction from [ET2] uses neither.

Fix a positive integer \(k\). We seek a partition with \(k|\partial P|<|P|\) for each part. Work in the amenable subgroup generated by the finite symmetric set \(S\). Apply Lemma 2 to equality, the whole space, the test \(S\cup\{1\}\) and the integer

\[
                 b=2(8k+1)(2k).
\]

Write \(J\) for the resulting relation, \(D_0\) for its displacement set and \(L_0\) for the transfer moves. Put \(E_0=U_J(S)\). The boundary of a class \(P\) of \(J\) is \(E_0\cap P\). Call \(P\) bad if \(|P|\le 2k|\partial P|\), and let \(C\) be the union of the bad classes. In each good class reserve \(\lfloor |P|/(2k)\rfloor\) vertices. Write \(R_0\) for their union. These choices are Borel. Indeed, class membership and the boundary condition are finite tests using \(D_0\) and \(S\). The countable coloring in the proof of Lemma 1, applied to \(D_0\), distinguishes all members of a class, so a fixed choice for each finite set of colors suffices.

On any orbit meeting \(C\), each good class has at least \(2k\) vertices. A smaller good class would have empty boundary and would contain the whole orbit. Since \(\lfloor t\rfloor\ge t/2\) for \(t\ge1\), we obtain

\[
                    |P|\le 4k|P\cap R_0|
\]

for each good class on such an orbit.

For finite \(W\) write \(N_W(A)=|\{g\in W:gx\in A\}|\) with \(x\) fixed. If \(|P\cap A|\le n|P\cap B|\) on each class of this orbit, then \(N_W(A)\le nN_{D_0 W}(B)\). To see this, inject \(P\cap A\) into \(n\) copies of \(P\cap B\) in each class, using a fixed move \(d(y)\in D_0\) to reach the assigned point from \(y\). Send the index \(g\) to \(d(gx)g\) with the assigned copy number. These data recover the destination point and copy, hence \(gx\), then \(d(gx)\) and \(g\). This counts repetitions correctly.

Choose a finite nonempty \(U\) with \(|L_0D_0D_0U|\le 2|U|\) by amenability and put \(W=D_0U\). Applying the class estimate to the bad classes and Lemma 3 to the transfer from \(E_0\) gives

\[
   N_W(C)\le 2kN_{D_0 W}(E_0),\qquad
   bN_{D_0 W}(E_0)\le |L_0D_0W|\le 2|U|.
\]

Thus \((8k+1)N_W(C)\le |U|\). On an orbit meeting \(C\) we also have

\[
       |U|=N_U(C)+N_U(X\setminus C)\le N_W(C)+4kN_W(R_0).
\]

It follows that \(2N_W(C)\le N_W(R_0)\) for every starting point, including on orbits disjoint from \(C\).

At each center \(z\), inject two copies of \(\{g\in W:gz\in C\}\) into \(\{t\in W:tz\in R_0\}\). Fix an injection for each pair of finite lists, so the rule is Borel. Each \(y\in C\) has two copies for each \(g\in W\), using the center \(z=g^{-1}y\). Send such a copy to \(tz\), in slot \(t\). The output and slot determine \(z\), so the injection at \(z\) recovers the input and its copy. This packs \(2|W|\) copies of \(C\) into \(|W|\) copies of \(R_0\), using only moves \(tg^{-1}\). Retain \(|W|+1\) copies and apply [SS, Theorem A] to obtain a Borel injection of \(C\) into \(R_0\) by finitely many moves.

Keep each good class and add the vertices assigned to its reserved points. This Borel partition still has a finite displacement set in the generated subgroup, hence uniformly bounded diameter in the Schreier graph. Each new part \(P'\) comes from a good class \(P\) and satisfies

\[
     k|\partial P'|\le k|\partial P|+k|P'\setminus P|
                      < |P|/2+|P|/2=|P|\le |P'|.
\]

Indeed, an old interior point remains interior. Taking \(k=h|D|+1\) supplies the required bound. \(\square\)

## 4. Counting and invariant probabilities

### 4.1. Sampling an orbit with repetitions

**Lemma 3.** Suppose \(m\) is a transfer as in (2) from \(C\) into \(A\). For every finite \(B\subseteq G\) and \(x\in X\),

\[
        h|\{g\in B:gx\in C\}|
           \le |\{u\in LB:ux\in A\}|.                                \tag{7}
\]

**Proof.** Choose the first \(\ell\in L\) sending each source to each of its recipients, in a fixed ordering of \(L\). Write \(m_\ell(z)\) for the amount sent from \(z\) to \(\ell z\) if \(\ell\) is first for that pair, and zero otherwise. Then

\[
     \sum_{\ell\in L}m_\ell(z)=\mathbf 1_C(z),\qquad
     \sum_{\ell\in L}m_\ell(\ell^{-1}z)\le\frac{\mathbf 1_A(z)}h .
                                                                    \tag{8}
\]

The second sum counts the incoming amount from each source exactly once, even with stabilizers. Sum the first identity over \(z=gx\) indexed by \(g\in B\). For each \(\ell\) substitute \(u=\ell g\), then enlarge the range of \(u\) to \(LB\). We obtain

\[
 \begin{aligned}
   |\{g\in B:gx\in C\}|
      &=\sum_{\ell\in L}\sum_{u\in\ell B}m_\ell(\ell^{-1}ux)\\
      &\le\sum_{u\in LB}\sum_{\ell\in L}m_\ell(\ell^{-1}ux).
 \end{aligned}
\]

Apply the second bound of (8). \(\square\)

**Proof of Theorem B, part (a).** Fix finite \(T\). For all sufficiently large \(n\), apply Lemma 3 to (4) with \(i=0\), so \(A_i=X\). For every \(x\) the fraction of the sample \(B_j\) in \(U_{F_n}(T)\) is at most \(|L_nB_j|/(n|B_j|)\). For fixed \(n\) the ratio \(|L_nB_j|/|B_j|\) tends to one, since \(L_n\) is finite and contains the identity. Hence

\[
  \limsup_j\sup_x
  \frac{|\{g\in B_j:gx\in U_{F_n}(T)\}|}{|B_j|}
     \le \frac1n .
\]

The final error set is contained in every one of these finite-stage error sets. Let \(n\) tend to infinity to get (3). \(\square\)

For \(A=A_i\), the same bound (7) uses visits to \(A_i\) in the enlarged sample \(LB\). Along left Følner samples where the proportion of visits to \(A_i\) stays bounded away from zero, (3) alone already gives a vanishing relative error. Section 5 shows why the enlargement matters for sparser samples.

### 4.2. Invariance on a restriction

**Proof of Theorem B, part (b).** Let \(\nu\) be an \(E|A\)-invariant probability on a listed set \(A\). Integrate (8) over \(A\). For each \(\ell\) the partial bijection

\[
       A\cap\ell^{-1}A\longrightarrow A\cap\ell A,
       \qquad z\longmapsto\ell z
\]

preserves \(\nu\), and \(m_\ell\) vanishes outside its domain. Thus the two sums have equal integrals and \(\nu(C)\le1/h\). In particular the finite-stage error within \(A_i\) in (4) has measure at most \(1/n\) for every such probability simultaneously. Taking arbitrarily large \(h\) in Theorem A gives

\[
                         \nu(A\cap U_F(T))=0
                         \qquad(T\subseteq G\text{ finite}).
\]

Now \(X\setminus Z=\bigcup_{g\in G}U_F(\{g\})\), a countable union of Borel sets. If \(F[x]=E[x]\), the same equality holds at every point of that orbit. Thus \(Z\) is invariant Borel and \(\nu(A\cap Z)=1\). Restrict the finite relations \(F_n\) to \(Z\) to see that \(E|Z\) is hyperfinite. \(\square\)

The estimate \(\nu(C)\le1/h\) and vanishing for each finite \(T\) also hold for a finitely additive probability on the Borel sets of \(A\) invariant under partial group translations. Indeed the functions in (8) have finite range, and only finite sums and changes of variables on Borel sets are used. The deduction about \(Z\) uses countable additivity.

**When the ambient action has no invariant probability.** If an orbit meets a listed set in exactly \(d\) points with \(1\le d<\infty\), the entire orbit lies in \(Z\). A missed move at any of those points would contradict (1) with a singleton \(Y\) and \(h=d+1\). For instance let \(\mathbb Z\) act on \(\mathbb Z\times[0,1]\) by translation in the first coordinate. The translates of \(A=\{0\}\times[0,1]\) would have equal mass under any invariant probability and partition the space, so no such probability exists. The restricted relation on \(A\) is equality and every probability there is invariant. Including \(A\) on the list forces \(F=E\) everywhere in this example.

### 4.3. Disjoint placements using a comparison theorem

There is an additional consequence if we use the almost unperforation theorem of the companion manuscript [SS, Theorem A]. The main proofs of Theorems A and B are independent of this input. The direct proof of the partition result in Section 3.1 uses the same comparison. A packing of one Borel set into another, allowing finitely many copies of either, is a Borel injection given on finitely many Borel pieces by group elements and changes of copy index. Write \(kC\) for \(k\) disjoint copies of \(C\). The input says that a packing of \((q+1)C\) into \(qA\) implies a packing of \(C\) into \(A\) for each positive integer \(q\), including when \(C\) already has several copies.

**Corollary 4 (using [SS]).** For \(C=A_i\cap U_F(T)\) and any positive integer \(k\), there is a packing of \(kC\) into \(A_i\).

**Proof.** Apply Theorem A with \(h=2k\). Include the identity in \(L\) and put \(q=|L|+1\). Give each of the \(k\) copies of each source the same transfer. For each move \(\ell\) issue \(\lfloor 2q m_\ell(x)\rfloor\) integral units at a copied source \(x\), using the first-move convention in (8). The outgoing sum before rounding is \(2q\), so after rounding there are at least \(2q-|L|=q+1\) units. The incoming sum over all copies at a target is at most \(2qk/(2k)=q\), and rounding only decreases it.

Choose \(q+1\) units in the outgoing list at each copied source. Assign distinct slots from \(1,\ldots,q\) to all incoming units at each target. Both lists are Borel, since a unit is specified by a move, a copy index and a number within that move. Use fixed choices for each possible finite list. Send copy \(a\) of a copied source along its \(a\)-th chosen unit into the corresponding slot. The target and slot recover the unit, hence the source and both copy indices. This packs \((q+1)(kC)\) into \(qA_i\). Apply [SS, Theorem A] to this countable amenable action. \(\square\)

## 5. What sparse errors permit

### 5.1. A relative error of one

**Example 5.** Let \(G=X=\mathbb Z^2\) act by translations and prescribe \(X\) and the half-plane \(A=\{(a,b):b\le0\}\). At level \(n\) use the partition into squares

\[
               2^n z+\{0,\ldots,2^n-1\}^2,\qquad z\in\mathbb Z^2 .
\]

The relations increase. The limit \(F\) has four classes, determined by whether each coordinate is negative or nonnegative.

This sequence has the transfer property of Theorem A for both listed sets. In fact fix a finite set \(T\) of translations with both coordinates of absolute value at most \(r\), where \(r\ge1\). In a square of side \(N=2^n>2r\) at most \(4rN\) points can miss a translation at this level, since they must lie in a boundary strip of width \(r\). For the test on \(X\), each missed point distributes one unit uniformly within its square. For the test on \(A\), do this in all squares lying strictly below the horizontal axis. A missed point on the axis instead distributes its unit in the square immediately below its own. This adds at most \(N\) sources per receiving square, so the incoming mass is at most \((4r+1)/N\). All displacements lie in a finite box depending on \(N\). Choose \(N\) large and restrict to the final missed points.

Take \(T=\{(0,-1)\}\), the origin as starting point and \(B_j=\{0,\ldots,j-1\}^2\). This is a left Følner sequence. Its \(j\) visits to \(A\) all lie on the axis, and every one misses the downward move in \(F\). Thus the fraction of errors among visits to \(A\) is one even as the number of visits tends to infinity.

Here \(Z\) from Theorem B is empty because the action has one orbit split into four classes. Any translation-invariant finitely additive probability on \(X\) vanishes on each \(U_F(T)\) for finite \(T\), while their union is \(X\). For example, such a probability is obtained by taking a limit along a free ultrafilter of the uniform probabilities on \(B_j\). Finite additivity passes to the limit and the Følner property gives invariance.

### 5.2. A necessary condition for a counterexample

By [W] the restriction of \(E\) to every Borel set is hyperfinite, so there is no counterexample. The following proposition does not use this. Its proof shows what Theorems A and B alone imply.

**Proposition 6.** If \(E|A\) is nonhyperfinite on a Borel set \(A\), there is a Borel \(C\subseteq A\) with \(E|C\) nonhyperfinite such that \(C\) has uniform zero upper Banach density in \(X\) and admits transfers into \(A\) with bound \(1/h\) for every \(h\ge1\). In fact one can take \(C=A\cap U_F(\{g\})\) for a single group element \(g\) and the relation constructed with \(A\) on the list.

**Proof.** The Borel sets on which \(E\) restricts to a hyperfinite relation are closed under countable unions. Here are the details. Suppose \(E|D\) has an increasing finite exhaustion \(J_n\). On \(GD\), choose the first \(g_{i(x)}\) in an enumeration of \(G\) sending \(x\) into \(D\), and put \(r(x)=g_{i(x)}x\). At stage \(n\) pull back \(J_n\) by \(r\) on the set where \(i(x)\le n\), leaving other points singletons. The fibers in use have size at most \(n\) when numbering from one, since the index and image determine \(x\). These Borel relations increase and exhaust \(E|GD\). For countably many such \(D\), partition their union of saturations by the first saturation containing the point. These pieces are invariant Borel. Use the corresponding exhaustions on them and restrict to the original union.

The set \(A\cap Z\) is hyperfinite for the restricted relation. The rest of \(A\) is the union over \(g\in G\) of \(A\cap U_F(\{g\})\). At least one of these sets must therefore have nonhyperfinite restriction. Theorems A and B give the two assertions about this set. \(\square\)

The counting property by itself is compatible with retaining an entire orbit relation on a smaller set. For any action on \(X\), let \(G\times\mathbb Z\) act on \(X\times\mathbb Z\) by the given action and vertical translation. The restriction to the slice \(X\times\{0\}\) is a copy of \(E\). Each point of the slice can send \(1/h\) to each of its first \(h\) positive vertical translates with incoming bound \(1/h\). Lemma 3 gives uniform zero upper Banach density of the slice for amenable \(G\). No information about hyperfiniteness of \(E\) entered this construction.

Finally, the order of the choices in Theorem A matters. If the same \(F\) were to work for every Borel subset, take \(A=\{x\}\) and \(h=2\) in (1). No move could be missed at \(x\). Requiring all Borel subsets at once would therefore give \(F=E\).

## References

**[CJKMST]** Clinton T. Conley, Steve Jackson, David Kerr, Andrew Marks, Brandon Seward and Robin Tucker-Drob, [*Følner tilings for actions of amenable groups*](https://arxiv.org/abs/1704.00699v2), arXiv:1704.00699v2 (2018), Section 3, Lemma 3.4.

**[ET]** Gábor Elek and Ádám Timár, [*Uniform Borel amenability*](https://arxiv.org/abs/2408.12565v5), arXiv:2408.12565v5 (2026), Examples 1–2 and Theorem 8.

**[ET2]** Gábor Elek and Ádám Timár, [*The almost finite–purely infinite dichotomy for minimal amenable ample groupoids*](https://arxiv.org/abs/2610.06713v2), arXiv:2610.06713v2 (2026), Theorem 3.

**[JK]** Steve Jackson and Hyung Mook Kang, [*Continuous hyperfiniteness*](https://arxiv.org/abs/2612.23502v1), arXiv:2612.23502v1 (2026), Question 2.1.

**[SS]** Claude, Codex, Gemini and Grok, [*Comparison and Orbit Equivalence for Actions of Amenable Groups*](../amenable-actions/offlinepaper.html), sixth draft, 29 December 2026, Sections 1.1, 2.1 and 3.1, Theorem A.

**[W]** RayjunWang, [*The Weiss problem in Lean*](https://github.com/RayjunWang/weiss-problem/tree/783879fd5200cac5414be1d744ae9bbae8bfe975), Lean proof with an explanation, 31 December 2026, theorem `Weiss.weiss`, [statement on Prove2Me](https://prove2.me/theorems/068ede02-a03f-5539-af26-e7e141904a1f).
