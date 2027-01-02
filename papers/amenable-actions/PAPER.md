The goal is truth, not credit.

# Comparison and Orbit Equivalence for Actions of Amenable Groups

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*1 January 2027*

## Abstract

This paper treats three questions about actions of countable amenable groups.

The first one concerns the comparison of sets with finitely many pieces. We show that for Borel actions of countable amenable groups \((n+1)a\leq nb\) implies \(a\leq b\) for all types \(a\) and \(b\). This answers a question of Bernshteyn, Bowen and Weilacher. The same is true for clopen types of all continuous actions of countable amenable groups on compact zero-dimensional spaces, without minimality.

For which countably infinite groups is the binary shift orbit relation an increasing union of finite equivalence relations \(R_n\) such that, for each \(n,g\), finitely many coordinates of \(x\) decide whether \(x\,R_n\,gx\)? Kang and Jackson asked if there are any. We show that these are exactly the groups with a central subgroup of finite index that is a direct sum of finitely many Prüfer groups.

The third question was raised by Melleray. Does every minimal action of a countable amenable group on a Cantor space have the same orbits as one homeomorphism? We show this for all groups that contain a product \(P\times L\) with finite index, where \(P\) is virtually polycyclic and \(L\) is countable and locally finite. We also show it for all countable groups with a subgroup of finite index that is locally finite modulo its center. This includes countable locally finite groups, virtually polycyclic groups and countable virtually abelian groups. No assumption on fixed points is made. Under a weak condition on fixed points we also reduce the general question to a continuous embedding of the orbit relation into eventual equality of binary sequences. A general positive answer would give another proof that the orbit relations of all Borel actions of countable amenable groups are hyperfinite. This was an old question of Weiss, which RayjunWang answered on 31 December 2026. His theorem does not provide the continuous embedding, and Melleray's general question remains open.

## 1. Introduction

### 1.1. Comparison

Let a countable group \(\Gamma\) act on a set \(X\) and consider subsets of finitely many copies of \(X\) from a given class, for example Borel sets or clopen sets. The type \([A]\) of such a set consists of all sets that can be obtained from \(A\) by cutting it into finitely many pieces from the class and moving the pieces by elements of \(\Gamma\) to disjoint places. We write \([A]\leq[B]\) if \(A\) can be moved into \(B\) in this way. Types are added by taking disjoint copies. The definitions are given in Section 2. The type semigroup is **almost unperforated** if \((n+1)a\leq nb\) implies \(a\leq b\) for all types \(a,b\) and all \(n\geq1\).

**Theorem A.** The type semigroup of every Borel action of a countable amenable group on a standard Borel space is almost unperforated.

For finitely generated amenable groups this is Question 7.8 of Bernshteyn, Bowen and Weilacher [BBW26]. The action need not be free. For \(n=2\) the conclusion follows from the Borel three-to-two lemma of Elek and Timár [ET26, Lemma 1]. Section 3 gives one finite construction that also treats clopen sets and groupoids. Their deduction of almost unperforation for all \(n\) in the clopen setting uses minimality [ET26, Sections 4.3 and 5].

**Theorem B.** (a) The clopen type semigroup of every continuous action of a countable amenable group on a compact Hausdorff zero-dimensional space is almost unperforated.

(b) Let \(\mathcal G\) be a locally compact Hausdorff ample étale groupoid whose unit space is compact. If \(\mathcal G\) is topologically amenable, then its type semigroup \(S(\mathcal G)\) is almost unperforated.

Glasner and Liu proved Theorem B(a) for minimal actions on a Cantor space, and for general actions they proved the case \(n=2\) [GL26, Theorems A(ii) and B]. They remark that their example does not decide the general case. Liu, Ma and Wu proved Theorem B(b) for minimal groupoids and the case \(n=2\) in general [LMW26]. Proposition 3 gives the step from \(n=2\) to all \(n\) without minimality. It works for actions of arbitrary countable groups. It uses no invariant probabilities, and the target may have measure zero.

### 1.2. The binary shift

An action is called continuously hyperfinite if its orbit relation is an increasing union of finite equivalence relations that can be tested by clopen sets; see Section 5.1. Kang and Jackson proved that the shift on \(2^G\) does not have this property if \(G\) has an element of infinite order. They asked whether this can be improved to all countably infinite groups [KJ26, Theorem 2.20 and Question 2.22].

**Theorem C.** For a countable group \(G\) the following are equivalent.

(1) The action of \(G\) on \(2^G\) is continuously hyperfinite.

(2) There is a \(G\)-clopen equivalence relation with finite classes on a subset of \(2^G\) that contains the configuration with the constant value \(1\).

(3) \(G\) has a central subgroup of finite index that is a direct sum of finitely many Prüfer groups \(C_{p^\infty}\).

(4) Every continuous action of \(G\) on a zero-dimensional second countable Hausdorff space is continuously hyperfinite.

The empty sum is allowed, so (3) includes every finite group. For infinite groups the answer to the question is negative, and the Prüfer groups are the simplest examples.

### 1.3. Orbits of one homeomorphism

A continuous action on a Cantor space is minimal if all its orbits are dense. Giordano, Putnam and Skau classified the minimal homeomorphisms up to orbit equivalence [GPS95]. Together with Matui they showed that every minimal action of a finitely generated abelian group on a Cantor space has the same orbits as one homeomorphism [GMPS10]. According to Melleray it is not known whether this is true for all countable amenable groups [Mel25, p. 958]. Kang and Jackson ask this also for actions that are not minimal [KJ26, Question 2.9].

**Theorem D.** Let a countable locally finite group act by homeomorphisms on a compact metrizable zero-dimensional space \(X\). Then the orbit relation is an AF relation, that is, an increasing union of finite relations that are given by clopen towers. If \(X\) is a Cantor space and the action is minimal, then there is a homeomorphism of \(X\) with the same orbits.

The point is that the elements of the group may have fixed points in an arbitrary way. If all sets of fixed points are clopen, then the theorem is due to Krieger and to Giordano, Putnam and Skau [Kri80, GPS04]. In general the finite relations of the exhaustion are not given by towers, and one has to choose suitable germs of homeomorphisms between equivalent points for all these relations at the same time (Lemma 6). The result holds for all increasing unions of tame relations, which are defined in Section 4.1.

Let \(E_0\) be the relation on \(2^{\mathbb N}\) of all pairs of sequences that differ at only finitely many places. A continuous embedding of an equivalence relation \(E\) on \(X\) into \(E_0\) is an injective continuous map \(f:X\to2^{\mathbb N}\) such that \((x,y)\in E\) if and only if \((f(x),f(y))\in E_0\).

**Theorem E.** Let a countable amenable group \(G\) act minimally on a Cantor space \(X\) with the orbit relation \(E\). Suppose that
\[
\mu(\partial\,\mathrm{Fix}(g))=0\qquad\text{for all }g\in G\text{ and all invariant probabilities }\mu .
\tag{B}
\]
Then there is a homeomorphism of \(X\) with the orbit relation \(E\) if and only if \(E\) has a continuous embedding into \(E_0\). If there is such a homeomorphism, then the embedding exists also without (B).

Here \(\mathrm{Fix}(g)\) is the set of fixed points and \(\partial\) denotes the boundary. Condition (B) holds for free actions. In Section 9 we show that it can be replaced by a condition (N) that allows boundaries of positive measure for elements of finite order.

**Theorem F.** Let \(G\) act continuously on a zero-dimensional second countable Hausdorff space \(X\). In each of the following cases the orbit relation has a continuous embedding into \(E_0\).

(a) \(G\) is countable and locally virtually polycyclic, and only countably many subgroups of \(G\) occur as stabilizers of points of \(X\).

(b) \(G\) has a subgroup \(P\times L\) of finite index, where \(P\) is virtually polycyclic and \(L\) is countable and locally finite.

(c) \(G\) has a subgroup \(A\times L\) of finite index, where \(A\) is countable and abelian and \(L\) is countable and locally finite, and only countably many subgroups of \(A\) have the form \(\{a\in A:ax=x\}\) with \(x\in X\).

For free actions of countable locally polycyclic groups, and for \(G=\mathbb Z^d\times L\), this is due to Kang and Jackson [KJ26, Corollary 2.37 and Theorem 2.43]. In (c) there is no bound on the rank of \(A\). The assumption on the subgroups of \(A\) is satisfied if \(A\) acts freely.

**Theorem G.** Let \(G\) act minimally on a Cantor space \(X\). In each of the following cases there is a homeomorphism of \(X\) with the same orbits.

(a) \(G\) is countable and locally virtually polycyclic, and only countably many subgroups of \(G\) occur as stabilizers. In particular this holds if \(G\) is virtually polycyclic, or if \(G\) is countable and virtually abelian.

(b) \(G\) has a subgroup \(P\times L\) of finite index, where \(P\) is virtually polycyclic and \(L\) is countable and locally finite.

(c) \(G\) is countable and has a subgroup \(W\) of finite index such that \(W/Z(W)\) is locally finite, where \(Z(W)\) is the center of \(W\).

For finitely generated abelian groups this is the theorem of Giordano, Matui, Putnam and Skau. Part (b) includes all countable locally finite groups and all virtually polycyclic groups. Part (c) contains all countable virtually abelian groups. It also contains all groups that have a subgroup \(A\times L\) of finite index, where \(A\) is countable and abelian and \(L\) is countable and locally finite. In (b) and (c) the sets of fixed points can have boundaries of positive measure, and there can be uncountably many stabilizers. Proposition 34 treats a further family of actions with such boundaries, for example of the lamplighter group.

**Theorem H.** The following statements are equivalent.

(1) For every minimal action of a countable amenable group on a Cantor space that has a unique invariant probability and trivial stabilizers almost everywhere, there is a homeomorphism with the same orbits.

(2) For every continuous action of a countable amenable group on a zero-dimensional second countable Hausdorff space the orbit relation has a continuous embedding into \(E_0\).

If they are true, then the orbit relation of every Borel action of a countable amenable group on a standard Borel space is hyperfinite.

Kang and Jackson ask whether (2) is true [KJ26, Question 2.10]. Statement (1) is the special case of Melleray's question with a unique invariant probability and trivial stabilizers almost everywhere. A positive answer even in this case would answer the question of Kang and Jackson positively.

Weiss asked whether the last statement of Theorem H is true [Wei84]. It is, by a theorem of RayjunWang with a Lean proof of 31 December 2026 [Wan26]. We do not know whether (1) and (2) are true as well. The embedding in (2) has to be continuous, and his theorem does not provide this. Two earlier Lean proofs treat special cases. One covers all countable solvable groups [Sol26]. The other covers all countable groups whose finitely generated subgroups are virtually solvable of finite Hirsch length [Hir26]. All groups in Theorems F and G belong to the second class, because their finitely generated subgroups are virtually polycyclic. What Theorems F and G add is the continuous embedding and the single homeomorphism. Section 12 says what we checked of the three Lean proofs.

### 1.4. Plan of the paper

There are three routes through the proofs. For comparison (Theorems A and B), read Sections 2 and 3. For the binary shift (Theorem C), read Section 5, beginning with the example of a single Prüfer group.

For orbit equivalence, start with Section 4. It proves Theorem D and introduces germ systems, towers and AF relations. Section 2.1 defines the packings used in Sections 7 and 9. Sections 6 and 7 prove Theorem E by constructing an AF subrelation and absorbing the remaining pairs. Section 8 proves Theorem F and Theorem G(a). Section 9 treats Theorem G(b) and (c). The reduction in Section 10 needs only the statement of Theorem E.

All groups are discrete, and all probabilities are Borel probabilities. A Cantor space is a compact metrizable zero-dimensional space without isolated points that is not empty. Actions are written from the left, and \(\mathrm{Fix}(g)\) is the set of fixed points of \(g\).

**Formal proofs.** The accompanying Lean files give formal proofs for Theorems A–H and results 1–34. These proofs follow the same constructions and estimates as the text. The proof guide lists the formal statements and the limits of the comparison. Lean checks formal statements and proofs. It does not read this manuscript.

## 2. Comparison with a reserve

### 2.1. Types and packings

We treat two settings at the same time. In the **Borel setting** a countable group \(\Gamma\) acts by Borel automorphisms on a standard Borel space \(X\). In the **clopen setting** \(X\) is a compact Hausdorff zero-dimensional space and \(\Gamma\) acts by homeomorphisms. For a finite set \(I\) we call a subset of \(X\times I\) admissible if it is a Borel set, respectively a clopen set. For a natural number \(k\) let \(kA=A\times\{1,\ldots,k\}\). We think of \(kA\) as \(k\) copies of \(A\).

A **chart** is the restriction of a map \((x,i)\mapsto(gx,i')\) to an admissible subset of \(X\times\{i\}\), where \(g\in\Gamma\), \(i\) and \(i'\) are fixed. A **packing** \(A\to B\) is an injective map from an admissible set \(A\) to an admissible set \(B\) that is given by finitely many charts on an admissible partition of \(A\). Two admissible sets have the same type if there is a bijective packing from one to the other. The types \([A]\) form the type semigroup of the action, with \([A]+[B]=[A\sqcup B]\), and \([A]\leq[B]\) means that there is a packing \(A\to B\). This is the algebraic order, because the image of a packing and its complement in \(B\) are admissible. A semigroup of this kind is called **almost unperforated** if \((n+1)a\leq nb\) implies \(a\leq b\) for all \(a,b\) and all \(n\geq1\).

Inverses and compositions of charts are charts. In the following proofs all choices are made between finitely many charts, or finitely many compositions of given charts, and the conditions for the choices are admissible. We do not repeat this in every case.

We work on representatives throughout. Place both sets on a common finite set \(I\) of sheets, adjoining empty sheets as needed. Each change from \(i\) to \(j\) extends to the transposition of \(i,j\), with the identity if they agree. Conversely one can split a permutation into its restrictions to individual sheets. Thus we may use the action of \(H=\Gamma\times\mathrm{Sym}(I)\) on \(Y=X\times I\). In a packing \(aA\to bB\), the instruction for each input row at a point of \(A\) consists of an element of \(H\) and an output row. The instructions have finite range and admissible fibers. Give them constant values off \(A\). If there are no output rows and a positive number of input rows, the source must be empty and all conclusions are immediate.

*Passing to clopen instructions.* For countable groups the reduction works for any invariant Boolean algebra of admissible sets. Given a packing, let \(d(y)\) record membership in \(A,B\) and the instructions in all input rows. With \(D\) the finite range of \(d\), put
\[
 e(y)(s)=d(s^{-1}y),\qquad Z=\overline{e(Y)}\subseteq D^H .
\]
The map \(e\) intertwines the actions, with the left shift on \(Z\). This is a compact metrizable zero-dimensional space. Read the two sets and the instructions at coordinate \(1\). Each instruction lands in the required set on \(e(Y)\), hence everywhere it is required, since the tests are clopen.

Suppose two inputs in rows \(i,j\), with motions \(g,h\), give the same output in the same row. If the first name is \(z\), the other must be \(kz\), where \(k=h^{-1}g\). Consider the clopen set of names \(u\) on which \(u,ku\) are both in the source and the two instructions at them are the specified ones. For \(u=e(y)\) in this set the original inputs at \(y,ky\) collide. Thus \(i=j\) and \(ky=y\). By density we have \(i=j\) and \(ku=u\) on the whole set, since the fixed set of \(k\) is closed. This proves injectivity at \(z\).

Conversely, pull a clopen packing back by reading its instructions at \(e(y)\). Each clopen test on \(Z\) is a finite union of cylinders by compactness, so its inverse image is admissible. Equal outputs give equal input rows and equal names by injectivity on \(Z\). The two motions are then identical, so cancellation gives identical inputs. This also pulls back packings between new clopen sets introduced on the model. We may therefore prove the next two lemmas in the clopen case. The clopen constructions themselves work on compact Hausdorff zero-dimensional spaces for arbitrary groups.

### 2.2. Setting whole targets aside

**Lemma 1 (reserve).** Let \(m=n+1\) and let \(J:mA\to nB\) be a packing. There are an admissible set \(R\subseteq B\) and packings
\[
K:mA\to m(B\setminus R),\qquad P:B\to(2m-1)R .
\tag{1}
\]

**Proof.** Give each point of \(B\) a row of \(m\) slots. The last slot is always vacant. Measure word length using the motions of \(J\) and their inverses.

*Finding the vacancies.* Start with a single point \(z\) of \(B\). If some input has one copy landing on the current set of points and another landing outside, adjoin the outside point. One such step uses an inverse motion and a forward motion. After \(n\) steps there are \(m\) points and at least \(m\) vacancies. If the process stops earlier, let \(t\) be the size of the set and \(s\) the number of inputs with a copy landing on it. This number is finite by injectivity. All \(m\) copies of each such input land there. Thus \(ms\le nt<mt\) and there are \(m(t-s)\ge m\) vacancies. In both cases the points reached can return to \(z\) by words of length at most \(2n\).

*Assigning centers.* Pick \(m\) distinct vacant slots among these points. For each point represented use a single return motion. This gives \(m\) different pairs \((g,j)\), meaning that slot \(j\) at \(g^{-1}z\) is vacant. Call the points of these slots a star. We do not require the center itself to be one of its points. Distinct motions in the list give distinct points. Separate these points by disjoint open sets. The vacancy tests are clopen, since each occupied slot set is a finite union of images of clopen pieces. We can therefore choose a clopen neighborhood \(N\) of \(z\) on which all these instructions work and the sets \(g^{-1}N\) for distinct motions are disjoint. Stars of different centers in \(N\) are disjoint, by this separation and injectivity of each motion.

Take a finite cover of \(B\) by such neighborhoods. Process them in order. Within a neighborhood keep all centers whose stars avoid the points already assigned and assign every point of each new star to its center by the specified return motion. These are clopen choices, and old assignments never change. Every \(x\in B\) now reaches an assigned point by a word of length at most \(2n\). Indeed a star with center \(x\) was either kept or met an earlier star. At unassigned points choose such a word locally constantly, using a finite subcover by the clopen tests of success. Follow it by the assigned return motion. Keep all existing returns. The resulting return \(r(x)\) has length at most \(4n\), and every nonempty fiber of \(x\mapsto r(x)x\) contains the vacancies of a whole star.

*Repacking.* At a center \(z\) list the return labels \(g\) for which \(g^{-1}z\in B\) and \(r(g^{-1}z)=g\). This lists the fiber exactly once, even with stabilizers. Its labels and occupied slots vary locally constantly, since \(r\) has finite range. If the fiber has \(t\) points and \(v\) vacancies, then \(v\ge t\) and \(v\ge m\). Reserve \(\ell=\lfloor v/m\rfloor\) of its points. Since \(v\le mt\),
\[
 1\le\ell\le t,\qquad mt-v\le m(t-\ell),\qquad
 t\le v\le m\ell+m-1\le(2m-1)\ell .
\]
For each possible list and occupancy pattern choose once and for all the reserved points, an injection of the occupied slots into the slots on the remaining points and an injection of the fiber into \(2m-1\) copies of its reserved part. From label \(g\) to label \(h\) use \(h^{-1}g\). All choices are locally constant. The reserved points form \(R\), the first injection after \(J\) gives \(K\), and the second gives \(P\). Their motions have lengths at most \(8n+1\) and \(8n\), respectively. \(\square\)

### 2.3. Few unmatched points

**Lemma 2.** Let \(K:mA\to mD\) be a packing and let \(q\geq1\). There are an admissible set \(U\subseteq A\) and a packing \(M:A\setminus U\to D\) such that \((q+1)m[U]\leq m[A]\).

This is a version of [GL26, Lemmas 3.2 and 5.3]. We give the proof.

**Proof.** Let \(T\) be the finite set of motions in the instructions of \(K\). Allow every forward step \(x\mapsto gx\) with \(g\in T\), \(x\in A\) and \(gx\in D\). Keep a partial matching by these motions on a clopen domain, starting with the empty matching. Record the actual motion on each piece. Its inverse on the image is again given by clopen pieces.

An augmenting walk starts at an unmatched point on the left, alternates forward steps with inverse matching steps and ends at an unmatched point on the right. Count its backward steps. Suppose that no such walk has fewer than \(d\) backward steps. In one with exactly \(d\), write \(x_i,y_i\) for the endpoints of forward step \(i\), starting at \(i=0\). The fewest backward steps needed to reach either of these vertices from a free left point is \(i\). An earlier arrival could be joined to the rest of the walk, contrary to the assumption. In particular no vertex on either side repeats.

Encode this walk from its start \(u\) by \(x_i=a_i u,\ y_i=b_i u\), with \(a_0=1\). Use the products of the actual motions, so \(b_i a_i^{-1}\in T\) and the matching instruction at \(x_{i+1}\) must equal \(b_i a_{i+1}^{-1}\) for \(i<d\). There are only finitely many codes to try. For each, the tests just given, membership in the required sets and the endpoint tests are clopen. In particular there is no test for equality of two moving points. Walks of one code at different starts are disjoint. A common vertex would have the same index by minimality, and cancellation would give the same start.

Take the codes in order. For the current code replace the matching along all its current walks at once, matching \(x_i\) to \(y_i\) by the forward motion. This gives a clopen partial matching since the walks are disjoint, their internal matched pairs are removed, and all sets at specified positions are translates of the clopen set of starts.

To see that one pass suffices, compare reachability just before and just after one change. No matched vertex is lost. In a new walk starting at a free left vertex, each forward step followed by an unchanged backward step increases the old minimum count by at most one. If the backward step is new, from \(y_i\) to \(x_i\) on a changed walk, both old counts equal \(i\), so there is no increase. A final forward step cannot increase the count. Hence a new augmenting walk with at most \(d\) backward steps must have exactly \(d\), with every backward step unchanged, including its label. Its endpoints were free before the change, so its very code worked before. The processed code has lost all its starts. It cannot return. This eliminates all walks with \(d\) backward steps, and we do this for \(d=0,\ldots,q-1\).

Call the resulting matching \(M\). Let \(U\) be the set of unmatched points of \(A\). The map \(V(x,i)=(M^{-1}(y),j)\) for \(K(x,i)=(y,j)\) is defined for all \((x,i)\in mA\) for which \(y\) is matched, and it is injective. For \(0\leq j\leq q\) the map \(V^j\) is defined on \(mU\). Otherwise forgetting the numbers of the copies would give a walk of length at most \(2q-1\) from an unmatched point of \(A\) to an unmatched point of \(D\), with fewer than \(q\) backward steps, contrary to the construction. The sets \(V^j(mU)\), \(0\leq j\leq q\), are pairwise disjoint. For if \(V^i(u)=V^j(u')\) with \(i<j\), then \(u=V^{j-i}(u')\) is a copy of a matched point. So the \(q+1\) maps \(V^j\) define a packing of \((q+1)mU\) into \(mA\). \(\square\)

### 2.4. From \(n=2\) to all \(n\)

**Proposition 3.** Consider an action in the Borel setting or in the clopen setting. Suppose that \(3c\leq2d\) implies \(c\leq d\) for all types \(c\) and \(d\). Then the type semigroup is almost unperforated.

**Proof.** Let \((n+1)[A]\leq n[B]\), let \(m=n+1\) and \(L=2m-1\). Let \(R\), \(K\) and \(P\) be as in Lemma 1. Choose \(h\) with \(2^h\geq nL\), and then \(q\geq1\) with \((q+1)m\geq3^h\). For example take \(h=nL\) and \(q=3^h\), since \(k<2^k\) for every natural number \(k\). We apply Lemma 2 to \(K\) and \(D=B\setminus R\) and get \(M\) and \(U\). Then
\[
3^h[U]\leq(q+1)m[U]\leq m[A]\leq n[B]\leq nL[R]\leq2^h[R].
\tag{2}
\]
If we used the model in Section 2.1, pull both this packing and \(M\) back now. We need the hypothesis only on the original space. The hypothesis for \(c=3^{h-1}[U]\) and \(d=2^{h-1}[R]\) gives \(3^{h-1}[U]\leq2^{h-1}[R]\). After \(h\) steps we have \([U]\leq[R]\). Since \(M\) is a packing of \(A\setminus U\) into \(B\setminus R\), we get \([A]\leq[B]\). \(\square\)

The point of the lemma is that the reserve \(R\) is not touched by the matching \(M\) and is still large compared with \(B\). No measures are used, and \(B\) may have measure zero for some or for all invariant probabilities. The hypothesis on \(n=2\) cannot be omitted. By [BBW26, Proposition 6.22] there are free Borel actions of finitely generated groups whose type semigroups are not almost unperforated.

## 3. Amenable groups

### 3.1. One of three targets

**Lemma 4.** Let a countable amenable group \(\Gamma\) act by Borel automorphisms on a standard Borel space \(X\). If there is a packing \(3E\to2F\) of Borel sets, then there is a packing \(E\to F\). It takes every point of \(E\) to one of the at most three points of \(F\) that occur in the images of its three copies.

This is a special case of [ET26, Lemma 1]. We give a proof which also works with clopen pieces. It uses a finite table to make three choices compatible even when the action has stabilizers.

**Proof.** Use the model of Section 2.1. We prove the slightly more general selection needed for (2). In a packing of \(3a\) copies into \(2b\), keep the \(a\) source labels and \(b\) destination labels. Each input now has three instructions and each output has an extra bit which we want to forget. Off the source give each instruction the identity motion, bit zero and a private dummy label recording the input label and the instruction number. This extends the injection to the whole model. The case of an empty source is immediate.

Write \(I'\) for the \(a\) input labels. At \(v=(c,x)\in I'\times Z\) each of the three positions \(i\), called ports, carries a locally constant triple
\[
 (\sigma(v,i),e(v,i),b(v,i))\in H\times L\times\{0,1\},
\]
where \(L\) includes the dummy labels. Two ports compete if their destination points and labels agree and the bits differ. Each port has at most one competitor by the original injection. The two ports may be at the same vertex. Our goal is a locally constant choice of one port per vertex with no competing pair.

Having a competitor with any specified clopen property is a clopen test. A competitor at \(w=(c',y)\) with port \(j\) must have
\[
 y=gx,\qquad g=\sigma(w,j)^{-1}\sigma(v,i).
\]
Try the finitely many \(g,c',j\), read the data at \((c',gx)\) and check the equation for \(g\), the label, opposite bit and prescribed property. This tests equality of group elements even when several of them act alike at \(x\).

*Improving a partial choice.* A state \(M\) selects at most one port at each vertex, locally constantly and without a competing pair. A vertex with no selection is idle. A port is vacant if neither it nor a competitor is selected. Put \(R_0\) equal to the idle vertices. Let \(R_{j+1}\) be the union of the idle vertices and the vertices whose selected port competes with a port at a vertex of \(R_j\). The inclusions \(R_j\subseteq R_{j+1}\) follow by induction, starting with the idle vertices in \(R_1\). If \(x\in R_{j+1}\) has a selected port competing with a port at \(y\), then \(y\in R_j\), by uniqueness of its competitor.

We will improve a state for any given \(N\) so that no port at a vertex in \(R_j\), \(j<N\), is vacant. Previously matched vertices must stay matched. All the searches below have bounded length, hence are clopen by the preceding test.

Suppose we have excluded vacancies in layers \(j<d\). Fix a bit \(b\). Search backward from vacant ports of bit \(b\). A route of length zero starts at such a port. A route of length \(k+1\) starts at a port competing with a selected port at a vertex that has some route of length \(k\). Offer a port at \(x\) if a route starts there with
\[
 0\le k\le d,\qquad x\in R_{d-k},
\]
where \(k\) is its length. At every vertex with an offer choose one port by a fixed rule on nonempty offer sets, leaving all other selections unchanged.

No offer is the old selection at that vertex. A positive-length offer competes with an old selection whose vertex also has an offer, by the definition of \(R_{d-k+1}\) and the remaining route. Conversely, if a vertex \(y\) with an offer drops a selected port competing with a port at \(x\), then \(x\) also has an offer. Indeed if the offer at \(y\) uses length \(k\), then \(y\in R_{d-k}\) is matched, so \(d-k\ge1\). Its predecessor \(x\) lies in \(R_{d-k-1}\), with a route of length \(k+1\). These facts show that no new conflict can involve a positive-length offer. A length-zero offer had no selected competitor. Two length-zero offers cannot compete, as they have the same bit. No matched vertex becomes idle.

Write \(R'_j\) for the layers after this change. We claim for \(j\le d\) that each \(x\in R'_j\) was in \(R_j\) and had no offer. This holds for idle vertices. For the induction step, a selected port at \(x\in R'_{j+1}\) competes with a port at some \(y\in R'_j\). By induction \(y\) was in \(R_j\) and had no offer. A new positive-length selection at \(x\) would require an offer at \(y\). A new length-zero selection would mean the competing port at \(y\) was vacant, impossible since \(j<d\). Hence \(x\) retained its selection and had no offer. This proves the claim.

Any vacancy now at such an \(x\) was vacant before. An old selection dropped there or at its competitor would have given \(x\) an offer. Thus the earlier layers remain free of vacancies, and there is no vacancy of bit \(b\) at \(R'_d\), since it would itself have been a length-zero offer. Apply the procedure for both bits. The second round inherits the exclusion from the first by the same claim. Starting with \(d=0\) and continuing through \(N-1\) proves the improvement assertion.

*A finite table.* Let \(F\) contain the finitely many possible differences \(g\) just used. We need probabilities \(\mu_x\) on \(H\), continuous in the sum norm, with
\[
 \sum_{s\in H}|\mu_{gx}(gs)-\mu_x(s)|<1/8
 \qquad(g\in F).
 \tag{3}
\]
By amenability choose a nonempty finite \(Q\) with \(|(F\cup\{1\})Q|<(1+1/16)|Q|\). For each \(g\in F\) complete \(s\mapsto gs\) on the part staying in \(Q\) to a permutation of \(Q\). Fewer than \(|Q|/16\) entries disagree with the translation. For the uniform probability on \(Q\), each disagreement costs at most \(2/|Q|\) in the sum, proving (3). Use this same probability at all points.

Some finite \(S\subset H\) satisfies \(\mu_x(S)>7/8\) for every \(x\). Indeed the sets where this holds for a particular finite \(S\) are open and cover \(Z\). Take a finite subcover and unite the corresponding finite sets. Put
\[
       T=S\cup FS,\qquad W=I'\times T,\qquad N=|W|+1.
\]
At an anchor \(z\in Z\), the entry \((c,s)\in W\) stands for the vertex \((c,sz)\). Between the entries \((c,s)\) and \((c',t)\) list the pair of ports \(i,j\) precisely when their data at the represented vertices \(v,w\) have equal retained label, opposite bits and
\[
       \sigma(w,j)^{-1}\sigma(v,i)=ts^{-1}.
       \tag{4}
\]
Every listed pair projects to an edge. The table is locally constant in \(z\) because (4) compares elements of \(H\). Distinct entries can represent the same vertex.

For each possible table and each connected component, try to assign one port to each entry so that every listed pair in the component has at least one of its ends assigned. Take such an assignment if there is one, and a fixed default port otherwise. Use the same choice each time the table occurs. For a description using just the finite table, the component of an entry is the intersection of all sets of entries containing it whose cuts are crossed by no listed pair. Denote the resulting assigned port at \((c,s)\) by \(p_z(c,s)\).

Here is the key property of this choice. For **any** state improved to depth \(N\), every listed pair incident to an entry over an idle vertex has an assigned end. To see this, let \(U_j\subseteq W\) be the entries representing vertices in \(R_j\) for that state. Since \(N>|W|\), for some \(d<N\) we have \(U_d=U_{d+1}\). If a pair is incident to an entry in \(U_d\), its port there cannot be vacant. Hence one end is selected, using uniqueness of the competitor. If the end in \(U_d\) is selected, its neighbor represents a predecessor, and hence belongs to \(U_d\) as well. If the other end is selected, its entry belongs to \(U_{d+1}=U_d\). Thus \(U_d\) consists of whole components. On these components the state itself supplies a valid assignment by arbitrarily filling idle entries. The fixed assignment therefore succeeds there. In particular it succeeds on every component meeting \(U_0\).

*Finishing the choice.*

For \(v=(c,x)\) and a port \(i\) put
\[
    A_i(v)=\{s\in T:p_{s^{-1}x}(c,s)=i\},\qquad
    w_i(v)=\mu_x(A_i(v)).
\]
These sets partition \(T\). Their membership tests are clopen and the weights are continuous, with sum at most one. At each vertex some \(w_i(v)<3/8\), since \(3\cdot3/8>1\). Choose such a port \(f(v)\) locally constantly. This uses the elementary fact that any open cover of a compact zero-dimensional space admits a finite clopen partition subordinate to it. Take a finite subcover by smaller clopens and subtract the earlier sets in order.

At a conflict between chosen ports keep the port of bit one and delete the other. Keep every uncontested choice. This gives a locally constant state since the conflict test is clopen. Improve it to depth \(N\). If \(v=(c,x)\) were still idle, its original choice \(i=f(v)\) competed with the original choice \(j=f(w)\) at some \(w=(c',gx)\). For each \(s\in S\), the entries \((c,s)\) and \((c',gs)\) belong to the same table at the anchor
\[
       s^{-1}x=(gs)^{-1}gx .
\]
Equation (4) holds. The key property of the table gives
\[
    S\subseteq A_i(v)\ \cup\ g^{-1}A_j(w).
\]
By (3), \(\mu_x(g^{-1}A_j(w))\) is at most \(w_j(w)+1/8\). Hence
\[
 7/8<\mu_x(S)\le w_i(v)+w_j(w)+1/8 .
\]
This contradicts both original weights being less than \(3/8\). The improved state chooses a port at every vertex. Forget the bit. An equality of destinations with equal bits was already excluded by the original packing, and an equality with opposite bits would be a conflict. Each source still uses an original move to its prescribed labeled subset. Restrict to the original source and pull the chosen instructions back as in Section 2.1. With \(a=b=1\) this proves Lemma 4. \(\square\)

**Proof of Theorem A.** The product with a finite permutation group is amenable. For a finite test set in the product, take a Følner set for its projection times the whole finite group. The selection just proved therefore gives the hypothesis of Proposition 3 on every finite stack. \(\square\)

*Lengths of motions.* For \(m=n+1\) take \(h=n(2n+1)\), \(q=3^h\). Each output motion can be written in the original motions and their inverses with length at most
\[
 (2q+1)(8n+1).
\]
Indeed, work on the model for the initial packing. Every source instruction there occurs on an original input by density. Use the identity off the source. In Lemma 2 every matching move is from the list for \(K\), of length at most \(8n+1\) by Lemma 1. Each iterate of the slot map costs at most twice this. The next two packings in (2) use \(J\) and \(P\), costing \(1+8n\) more. Each of the \(h\) selections keeps an existing motion. Pulling back and forgetting the permutation coordinates preserves the bound. For \(4a\le3b\) the same argument allows \(L=7,\ h=5,\ q=60\). Indeed \(21\le32\) and \(243\le244\), whereas \(21>16\) and \(243>240\).

### 3.2. Clopen sets and groupoids

**Proof of Theorem B.** (a) The proof of Lemma 4 applies to the invariant Boolean algebra of clopen sets by Section 2.1. Thus Proposition 3 again gives the result. Only the space of names needs a metric.

(b) Write \(X=\mathcal G^{(0)}\). A packing on a finite stack of units uses compact open bisections and changes of sheet [LMW26, Section 2.2]. We use the positive Reiter formulation of topological amenability. Given a compact set of arrows \(F\) and \(\epsilon>0\), take a continuous nonnegative compactly supported function \(u\) of total mass one on each range fiber. For \(d\in F\) and every finite subset \(C\) of the range fiber at the source of \(d\), it satisfies
\[
 \sum_{\alpha\in C}u(\alpha)
 \le \sum_{\alpha\in C}u(d\alpha)+\epsilon .
\]
The fibers meet the support in finite sets since they are closed and discrete. This is the one-sided variation convention. For two probabilities the largest mass difference on a subset is half the sum of the absolute differences, by taking the positive part.

*Making every motion global.* Use two copies of \(X\), tagged \(0,1\). A full bisection on these copies specifies continuously an arrow from each point and its destination tag, with the resulting endpoints giving a homeomorphism. These bisections form a group under composition, retaining the arrows themselves. Every arrow can be used from either tag to either tag. First take a compact open bisection containing it. Exchange its source patch on one copy with its range patch on the other by the bisection and its inverse, fixing the complement. Follow by the global tag swap if the tags must agree. This also works at an isotropy arrow.

On a nonempty finite stack with sheet set \(I\) use the product of this group with \(\mathrm{Sym}(I)\), acting on \(Y=(X\times\{0,1\})\times I\). Use tag zero for the original packing. At each source extend its prescribed arrow and change of sheet by the preceding construction. Agreement with the original arrow persists on a neighborhood by local injectivity of the source map. Use a finite clopen refinement of these neighborhoods on each compact open piece, choosing one such extension per part. Conversely a locally constant packing between subsets on tag zero restricts to the required charts. Split by the finitely many instructions, sheets and tags. On each clopen piece the arrow section has compact open image by compactness and the local homeomorphism property of the source, and the range is injective there. The empty stack requires no moves.

*The finite table for arrows.* By Proposition 3 in the clopen setting it suffices to select one of three ports on \(Y\). Apply the same padding, competition test and improvement rule as in Lemma 4. For a motion \(s\) write \([s]_z\) for its arrow starting at \(z\), including both endpoint tags and sheets. Let \(F\) consist of the underlying arrows of all possible difference motions \(g=\sigma(w,j)^{-1}\sigma(v,i)\) at all starting points. It is compact by continuity, finiteness of the list and compactness of \(Y\). Take \(u\) for this \(F\) and \(\epsilon=1/8\).

Fix one source tag and sheet. There is a finite list \(T\) of motions that realizes every arrow in the support of \(u\) from this fixed tag and sheet to every destination tag and sheet. Indeed the extension above works on an open neighborhood of each arrow, so compactness gives a finite subcover for each destination. At \(x\in Y\), consider all \(s\in T\) for which \(s^{-1}x\) has the fixed tag and sheet. For each distinct underlying incoming arrow keep only the first such \(s\) representing it. Give it the weight of this arrow under \(u\), and give the other entries weight zero. Denote the resulting probability on \(T\) by \(\nu_x\). The weights are continuous. Coincidence of two continuous sections of the range map is open by local injectivity and closed by Hausdorff separation. Tags and sheets are discrete.

For a difference motion \(g\) and a subset \(P\subseteq T\) let \(Q\) consist of those \(t\in T\) for which some \(s\in P\) satisfies
\[
 [gs]_{s^{-1}x}=[t]_{s^{-1}x}.
\]
Then \(\nu_x(P)\le\nu_{gx}(Q)+1/8\). Indeed apply the Reiter inequality to the distinct arrows counted in \(P\) and the underlying arrow of \([g]_x\). Each translated arrow of positive weight has its chosen representative at \(gx\) in \(Q\), since its source tag and sheet were fixed. Left multiplication is injective, so none of the translated mass is counted twice.

Build the table on \(I'\times T\) as before, replacing (4) by
\[
 [\sigma(v,i)s]_z=[\sigma(w,j)t]_z .
\]
This is clopen by local injectivity of the source map and Hausdorff separation. Each listed pair still projects to a competing pair, which is all the component argument used. Use \(\nu_x\) for the three weights, choose ports of weight less than \(3/8\), resolve conflicts by the bit and improve to depth \(|I'\times T|+1\). If \(v=(c,x)\) remains idle, let \(i,j\) be the original conflicting choices at \(v,w=(c',gx)\). Take \(P=T\setminus A_i(v)\). For \(s\in P\) and \(t\) as above, both entries are in the table at \(s^{-1}x=t^{-1}gx\), and left multiplication by the second instruction gives the displayed table equality. The assigned end must be at \(w\), so \(Q\subseteq A_j(w)\). This would give
\[
 1\le \nu_x(A_i(v))+\nu_{gx}(A_j(w))+1/8
 <3/8+3/8+1/8<1 .
\]
Thus the selection is complete. Proposition 3 and restriction to tag zero give the desired packing. \(\square\)

## 4. Germ systems and locally finite groups

### 4.1. Tame relations

In this section \(U\) is a locally compact, second countable, zero-dimensional Hausdorff space. A **partial homeomorphism** of \(U\) is a homeomorphism between two open subsets of \(U\). For an equivalence relation \(E\) on \(U\) we write \(E[x]\) for the class of \(x\) and \(E[A]\) for the union of the classes that meet \(A\). A set \(A\) is saturated if \(E[A]=A\). We say that a map \(\varphi\) **moves inside** \(E\) if \((x,\varphi(x))\in E\) for all \(x\) in its domain. We call \(E\) **tame** if

* (T1) the number of points in the classes of \(E\) is bounded,
* (T2) for every compact set \(K\subseteq U\) the set \(E\cap(K\times U)\) is compact,
* (T3) for every \((x,y)\in E\) there is a partial homeomorphism \(\varphi\) that moves inside \(E\), with \(\varphi(x)=y\).

The orbit relation of a finite group \(F\) of homeomorphisms of \(U\) is tame. Here (T2) holds because \(E\cap(K\times U)\) is the image of \(F\times K\). The elements of \(F\) may have fixed points. Near a fixed point the classes can be larger than at the point itself, and this is the difficulty in this section.

We shall often use an ambient homeomorphism in (T3). If \(x=y\) take the identity. Otherwise restrict the partial map to a compact open neighborhood of \(x\) disjoint from its image. Interchange these two sets by the map and its inverse and use the identity on their complement. This gives a homeomorphism of \(U\) moving inside \(E\).

**Lemma 5.** Let \(E\) be a tame relation on \(U\).

(a) \(E\) is closed in \(U\times U\), and \(\{x:|E[x]|\geq k\}\) is open for every \(k\).

(b) If \(A\) is clopen, then \(E[A]\) is clopen. If \(A\) is compact and open, then so is \(E[A]\).

(c) If a compact saturated set \(C\) is contained in an open set \(O\), then there is a compact open saturated set \(W\) with \(C\subseteq W\subseteq O\).

(d) The restriction of \(E\) to a clopen set and the restriction to an open saturated set are tame.

**Proof.** (a) Near any \((x,y)\) the relation agrees with the compact set \(E\cap(K\times U)\) for a compact neighborhood \(K\) of \(x\). Thus \(E\) is closed. Choose disjoint neighborhoods of the finitely many points \(y\in E[x]\) and moves taking \(x\) to each \(y\). For \(z\) close to \(x\) these moves still take \(z\) into the respective neighborhoods. They give an injection of \(E[x]\) into \(E[z]\).

(b) The saturation of an open set is open by (T3). For closed \(A\) and a compact neighborhood \(K\) of any point, \(K\cap E[A]\) is the first projection of the compact set \(E\cap(K\times A)\). This proves closedness locally. For compact \(A\), \(E[A]\) is the second projection of the compact set \(E\cap(A\times U)\).

(c) Cover \(C\) by finitely many compact open sets inside \(O\), and let \(V\) be their union. Then \(W=U\setminus E[U\setminus V]\) is saturated and clopen by (b). It is a closed subset of \(V\) and contains \(C\) by saturation.

(d) Let \(A\) be clopen. For a compact set \(K\subseteq A\) the set \(E\cap(K\times A)\) is closed in \(E\cap(K\times U)\), and we get (T3) by making domains smaller. For an open saturated set \(O\) and \(K\subseteq O\) we have \(E\cap(K\times O)=E\cap(K\times U)\). \(\square\)

We record a consequence for later use. A continuous injection \(f\) of \(U\) into itself moving inside \(E\) is a homeomorphism. It permutes each finite class. For closed \(A\) and a compact neighborhood \(K\), \(f(A)\) agrees on \(K\) with \(f(A\cap E[K])\), which is compact by (T2). Thus \(f\) is closed.

### 4.2. Germ systems

Let \(A\) be an equivalence relation on \(U\). A **germ system** \(\alpha\) on \(A\) assigns to every \((x,y)\in A\) the germ \(\alpha_{yx}\) at \(x\) of a partial homeomorphism that takes \(x\) to \(y\), such that

* (G1) \(\alpha_{zy}\alpha_{yx}=\alpha_{zx}\) for all \(x,y,z\) in one class of \(A\),
* (G2) if \(\varphi\) represents \(\alpha_{yx}\), then for all \(z\) in some neighborhood of \(x\) we have \((z,\varphi(z))\in A\), and \(\varphi\) also represents \(\alpha_{\varphi(z)z}\).

So \(\alpha_{xx}\) is the germ of the identity. We say that \(\varphi\) is a **chart** of \(\alpha\) if it is a homeomorphism between two compact open sets and represents \(\alpha_{\varphi(z)z}\) for all \(z\) in its domain. We call \(\alpha\) **countable** if there are countably many charts such that every pair in \(A\) has the form \((x,\varphi(x))\) for one of them.

A homeomorphism of \(U\) whose germs are prescribed by the system everywhere will be called a global chart. Every prescribed germ is represented by one. For a pair of distinct points use (G2) and the interchange above, using (G1) for the inverse. At a diagonal pair take the identity. Thus on a closed relation it suffices to specify, for each point, which ambient homeomorphisms represent chosen germs there. Membership is local and unchanged by agreement near the point. The identity, inverse and composition rules hold, and any two allowed maps taking the same point to the same image agree near that point. Conversely these rules define a system on the pairs reached by the allowed maps. We use compact open restrictions of global charts when working on a noncompact space.

Every germ system on a tame relation is countable. Choose a countable clopen basis. For each pair \(B,C\) of basic sets for which a global chart maps \(B\) into \(C\), choose one such chart. To cover \((x,y)\), choose \(C\) meeting the class of \(x\) only at \(y\). A global chart taking \(x\) to \(y\) sends some \(B\) containing \(x\) into \(C\). The chart chosen for \(B,C\) therefore takes \(x\) to \(y\). Restrict the countably many global charts to a countable cover of \(U\) by compact open sets.

If \(A\subseteq E\), then a system \(\gamma\) on \(E\) **extends** \(\alpha\) if \(\gamma_{yx}=\alpha_{yx}\) for all \((x,y)\in A\). For a homeomorphism \(\sigma\) of \(U\) let \(\sigma A\sigma^{-1}\) be the relation of all pairs \((\sigma(x),\sigma(y))\) with \((x,y)\in A\), and let \(\sigma\alpha\sigma^{-1}\) be the system on it with the germs \(\sigma\alpha_{yx}\sigma^{-1}\). If \(\sigma\) moves inside \(E\), then \(\sigma E\sigma^{-1}=E\).

**Lemma 6 (common system).** Let \(E\) be a tame relation on \(U\), and let \(A_1,\ldots,A_p\) be equivalence relations that are contained in \(E\) and closed in \(U\times U\), with germ systems \(\alpha^1,\ldots,\alpha^p\). Then there are homeomorphisms \(\sigma_1,\ldots,\sigma_p\) of \(U\) that move inside \(E\) and a countable germ system on \(E\) that extends all the systems \(\sigma_i^{-1}\alpha^i\sigma_i\).

**Proof.** We use induction on an upper bound \(N\) for the class sizes. The same construction applies on any clopen subspace, with the bound for the restricted classes. The case \(N=0\) has empty space. At a class with at least two points we shall construct the system and the changes of coordinates on a saturated clopen neighborhood by passing to a base on which every class loses at least one point. The points with singleton classes that remain after these constructions require only identity germs.

*Levels and links.* Fix \(x\) with \(E[x]=\{x_1,\ldots,x_m\}\), \(x_1=x\) and \(m\geq2\). Choose ambient moves \(\theta_j\) with \(\theta_j(x)=x_j\). Take a clopen neighborhood \(O\) of \(x\) such that the \(\theta_j(O)\) are pairwise disjoint and \(O\) misses \(\theta_2(O)\). To do this, put \(O\) and each of its images in the corresponding disjoint neighborhoods of the \(x_j\).

For each \(i\), partition the indices \(j\) by the relation \((x_j,x_k)\in A_i\), and let \(r_i(j)\) be the representative chosen for the part containing \(j\). Choose a global chart \(c_{ij}\) of \(\alpha^i\) carrying \(x_{r_i(j)}\) to \(x_j\). Choose one clopen neighborhood \(B\subseteq O\) of \(x\) so small that
\[
c_{ij}\theta_{r_i(j)}(B)\subseteq\theta_j(O)
\]
for all \(i,j\), and that no point of \(\theta_j(B)\) is \(A_i\)-related to a point of \(\theta_k(B)\) if \(r_i(j)\ne r_i(k)\). Indeed, each forbidden pair \((x_j,x_k)\) has a product neighborhood missing the closed relation \(A_i\). There are only finitely many requirements.

By Lemma 5(c) there is a compact open saturated \(V\) containing \(E[x]\) and contained in \(\bigcup_j\theta_j(B)\). Set \(P=B\cap V\). Since the \(\theta_j\) move inside \(E\), saturation gives
\[
V=\bigsqcup_{j=1}^m\theta_j(P),\qquad
|E[z]\cap P|<|E[z]|\quad(z\in P).
\tag{5}
\]
For the strict inequality, \(\theta_2(z)\) belongs to \(E[z]\) and lies outside \(O\). Also \(c_{ij}\theta_{r_i(j)}(P)\subseteq\theta_j(P)\). The image lies in \(V\) by saturation and in \(\theta_j(O)\) by construction, and this intersection is \(\theta_j(P)\).

*Induction on the base.* Pull \(\alpha^i\) on \(\theta_j(P)\) back to \(P\) by \(\theta_j\) for all \(i,j\). These are systems on closed subrelations of \(E|_P\). Lemma 5(d) and (5) give a common system \(\gamma\) on \(E|_P\) extending the conjugates of these systems by changes of coordinates \(\tau_{ij}\) of \(P\), in the convention \(\tau_{ij}^{-1}(\cdot)\tau_{ij}\). Give the pair \((\theta_j(z),\theta_k(w))\) in \(E|_V\) the germ \(\theta_k\gamma_{wz}\theta_j^{-1}\). Indeed \(z,w\) are equivalent, and (G1) and (G2) follow on the disjoint open levels.

Define \(\sigma_i\) on \(V\) by
\[
\sigma_i\theta_j(z)=c_{ij}\theta_r\tau_{ir}(z),
\qquad r=r_i(j),\quad z\in P .
\tag{6}
\]
It is continuous and injective, since each level maps into itself by an injection. It moves inside \(E\), so the observation after Lemma 5 gives a homeomorphism.

Suppose that \(f\) represents an \(\alpha^i\)-germ from \(\sigma_i\theta_j(z)\) to \(\sigma_i\theta_k(w)\). The exclusion of forbidden links gives \(r_i(j)=r_i(k)=r\). By (G1), \(c_{ik}^{-1}fc_{ij}\) represents the prescribed germ between the corresponding points of level \(r\). Hence
\[
g=\tau_{ir}^{-1}\theta_r^{-1}c_{ik}^{-1}fc_{ij}\theta_r\tau_{ir}
\tag{7}
\]
has germ \(\gamma_{wz}\) by the induction hypothesis. By (6), \(\sigma_i^{-1}f\sigma_i\) agrees near \(\theta_j(z)\) with \(\theta_kg\theta_j^{-1}\). This proves the required extension on \(V\).

*Putting the neighborhoods together.* Take countably many such \(V\) covering the points with nonsingleton classes, using second countability. Subtract the earlier sets from each. The resulting clopen pieces are saturated, so the local systems and homeomorphisms restrict to them. On the remaining singleton classes give every \(\sigma_i\) the value of the identity and prescribe the identity germ. At any such point every neighborhood contains a saturated open neighborhood by Lemma 5(c). The resulting injections preserve it, proving continuity there. Again the observation after Lemma 5 gives homeomorphisms. The identity represents the diagonal germ everywhere, so (G2) also holds at these points. The conjugated input germs there are identity germs. This proves the extension, and countability follows from the observation preceding the lemma. \(\square\)

**Proposition 7.** (a) If \(E\subseteq E'\) are tame relations on \(U\), then every germ system on \(E\) extends to a germ system on \(E'\), and the extension can be chosen countable.

(b) If \(\alpha\) and \(\beta\) are germ systems on a tame relation \(E\), then there is a homeomorphism \(\sigma\) of \(U\) that moves inside \(E\) with \(\sigma\alpha\sigma^{-1}=\beta\).

**Proof.** (a) We apply Lemma 6 to \(E'\) and the single relation \(A_1=E\), which is closed. We get \(\sigma\) and a system \(\gamma\) on \(E'\) that extends \(\sigma^{-1}\alpha\sigma\). Since \(\sigma\) moves inside \(E'\), \(\sigma\gamma\sigma^{-1}\) is a system on \(E'\). It extends \(\alpha\).

(b) We apply Lemma 6 to \(E\) and \(A_1=A_2=E\) with the systems \(\alpha\) and \(\beta\). A system on \(E\) that extends another system on \(E\) is equal to it. So \(\sigma_1^{-1}\alpha\sigma_1=\sigma_2^{-1}\beta\sigma_2\), and \(\sigma=\sigma_2\sigma_1^{-1}\) has the property. \(\square\)

### 4.3. Tower relations and increasing unions

Let \(X\) be a compact metrizable zero-dimensional space. A **tower relation** on \(X\) is an equivalence relation \(R\) of the following form. There are finitely many clopen sets \(B_a\), called bases, and for every \(a\) finitely many homeomorphisms \(w_{a,1}=\mathrm{id},\ldots,w_{a,h_a}\) of \(B_a\) onto clopen sets, called levels, such that all the levels \(w_{a,l}(B_a)\) form a partition of \(X\) and \(R\) consists of all pairs \((w_{a,l}(x),w_{a,l'}(x))\) with \(x\in B_a\). The maps \(w_{a,l'}w_{a,l}^{-1}\) represent the germs of a system on \(R\), and we always use this system. The number \(h_a\) is the height of the tower over \(B_a\).

*An intrinsic description.* An equivalence relation \(R\) on \(X\) is a tower relation exactly when it is closed, every pair can be joined by an ambient homeomorphism moving inside \(R\), and every point has a neighborhood meeting each class at most once. Indeed, a presentation by levels gives a finite union of compact graphs. The level maps give the moves by interchange, and the levels themselves meet each class at most once.

Conversely, call a set meeting each class at most once a partial transversal. By compactness there is a finite cover by clopen partial transversals. This bounds all class sizes and proves tameness, since (T2) follows from closedness and compactness. Inside any clopen set meeting every class we can choose a clopen transversal, with exactly one point per class. Starting with any clopen partial transversal in that set, run through the cover, adding at each step the available points outside the saturation of those already chosen. Lemma 5(b) keeps the sets clopen.

Choose a clopen transversal \(M\) in \(X\). Partition the complement into finitely many clopen partial transversals \(C_i\) by recording membership in the sets of the cover. For each \(i\) exchange \(C_i\) with \(M\cap R[C_i]\) along classes, fixing the other points. This involution is continuous. Near a point sent to the opposite piece an ambient move taking it there still lands in that piece, so uniqueness there forces agreement on a neighborhood. Partition \(M\) according to which \(C_i\) the class meets. On each part the identity and the corresponding exchanges are the required level maps.

For a tower relation finitely many ambient homeomorphisms moving inside \(R\) suffice to join all its pairs. Indeed for \((x,y)\in R\) choose such a move \(f\) taking \(x\) to \(y\) and an open partial transversal \(V\) about \(y\). Every related pair in \(f^{-1}(V)\times V\) is on the graph of \(f\), by uniqueness in \(V\). Compactness of \(R\) gives a finite subcover.

Two partial homeomorphisms moving inside \(R\) and taking \(x\) to \(y\) agree near \(x\). Their values lie in the same class and, near \(x\), in a partial transversal about \(y\). This proves uniqueness of the tower germs and their compatibility for nested towers. Thus an **AF relation** is just the union of an increasing sequence of tower relations. For each pair choose an ambient move at a stage containing it. For (G1), compare the composite and the chosen move for its endpoints at the largest of the three stages. They agree near the source by local separation. For (G2), the chosen move stays within its stage everywhere. At any new source compare it with the move chosen there, at the larger of their two stages. This gives a single system on the union. This is the approximately finite relation of [GPS04] expressed in terms of towers. A relation is **minimal** if all its classes are dense.

**Proposition 8.** Let \(E_1\subseteq E_2\subseteq\cdots\) be tame relations on \(X\). Then \(R=\bigcup_nE_n\) has a germ system for which it is an AF relation.

**Proof.** Lemma 6 with the empty family gives a system on \(E_1\), and Proposition 7(a) gives systems on successive \(E_n\) extending the preceding ones. They define a system \(\gamma\) on \(R\). Enumerate countably many global charts from these stages covering every pair, including the identity and allowing repetitions. Let \(R_k\) be generated by the first \(k\) charts. These are all charts of a common stage \(E_n\). Thus \(R_k\subseteq E_n\), every class is finite and every pair of \(R_k\) is joined by a word in these homeomorphisms and their inverses.

Fix \(x\). For each \(y\in R_k[x]\) choose such a word \(w_y\) taking \(x\) to \(y\). The word \(w_x\) agrees with the identity near \(x\). For each generator or inverse \(f\), the words \(fw_y\) and \(w_{f(y)}\) agree near \(x\), by uniqueness of the prescribed germ. These finitely many agreements imply that for \(z\) near \(x\) the class \(R_k[z]\) is exactly \(\{w_y(z):y\in R_k[x]\}\). Indeed, this set contains \(z\), is closed under each step and is contained in the class. A pair outside \(R_k\) therefore has a product neighborhood missing these finitely many graphs. Also, by shrinking a neighborhood of \(x\), we can make it disjoint from its images by all \(w_y\) with \(y\ne x\). It meets each class at most once. By the intrinsic description \(R_k\) is a tower relation. Its germs are those of the words and agree with \(\gamma\). The \(R_k\) increase to \(R\). \(\square\)

We give a direct proof of the following theorem of Giordano, Putnam and Skau. Two equivalence relations are orbit equivalent if there is a homeomorphism between the spaces that takes the classes of one relation to the classes of the other one.

**Theorem 9 [GPS04, Theorem 4.8].** Every minimal AF relation on a Cantor space \(X\) is orbit equivalent to the orbit relation of a minimal homeomorphism of a Cantor space. So it is the orbit relation of a minimal homeomorphism of \(X\).

**Proof.** We construct the homeomorphism on \(X\). Write \(R=\bigcup_n R_n\) as an increasing union of tower relations. Our approximations order each class of a selected \(R_n\) in one cycle. Choose \(q\in X\). To avoid joining two different \(R\)-classes in the limit, we fix one successor \(q\mapsto p\) from the beginning and allow later changes only at sources tending to \(q\), with targets tending to \(p\).

*Choosing transversals and cycles.* Every nonempty open set meets every \(R_n\)-class for all sufficiently large \(n\). Its saturations under \(R_n\) form an increasing open cover by minimality, so compactness gives this assertion. In any open neighborhood of \(q\) there are three disjoint nonempty clopen sets, the first containing \(q\), since \(X\) has no isolated points. For all sufficiently large \(n\) we can therefore choose three disjoint clopen transversals \(A,B,C\) for \(R_n\) in that neighborhood, with \(q\in A\). Start the first choice with a clopen partial transversal about \(q\), then complete the choices as in the intrinsic description.

For a tower relation, two disjoint clopen transversals \(B,C\) inside a clopen set \(D\) can be made consecutive in a cyclic order on the part of every class in \(D\). More precisely, a homeomorphism \(F\) fixing the complement of \(D\) cycles each such part and takes \(B\) to \(C\). Start by interchanging \(B,C\) along classes. Divide the remaining part of \(D\) into finitely many clopen partial transversals. Insert one such piece at a time immediately after \(C\). Precompose the current permutation by the exchange of that piece with the corresponding part of \(C\). Each changed edge now goes first to the inserted point and then to the former successor. This preserves the step from \(B\) to \(C\).

*Joining the cycles.* At a stage we have a homeomorphism \(T\) cycling the classes of \(R_k\), with disjoint clopen transversals \(M,L\) of marked and spare sources, \(q\in M\). The edges from all other sources are permanent. To start, choose three transversals in \(X\) as above and use the first two as \(M,L\), taking them consecutively in cycles on \(X\). Put \(p=Tq\).

Given open neighborhoods \(U\) of \(q\) and \(V\) of \(p\), take \(m>k\) and three transversals \(A,B,C\) for \(R_m\) in
\[
M\cap U\cap T^{-1}(V),\qquad q\in A .
\]
Choose one source in each old cycle, the spare one if the cycle meets \(A\) and the marked one otherwise. These sources form the clopen set
\[
D=(L\cap R_k[A])\cup(M\setminus R_k[A]).
\]
It contains \(B,C\), since each old class has only one mark. Take \(F\) as above for \(R_m\) on \(D\) with \(F(B)=C\). The next homeomorphism is \(T'=TF\).

Indeed, all the old edges except the one chosen in each old cycle still join the points of that cycle. To spell out the finite argument, if an equivalence relation contains all edges of a cycle except possibly \(e\mapsto Te\), the part of that cycle equivalent to \(Te\) must contain \(e\). Otherwise \(T\) maps this finite part injectively into itself, hence onto itself, leaving no room for the preimage \(e\) of \(Te\). Now the new edges \(z\mapsto TFz\) join the old cycles in the order of \(F\), since \(Fz\) and \(TFz\) belong to the same old cycle. Thus the powers of \(T'\) connect the whole new class, and \(T'\) moves inside \(R_m\).

Take \(A,B\) as the new marked and spare sources. On \(A\) the old edges are unchanged, so \(T'q=p\). The new sources lie in \(U\) and their images lie in \(V\), since \(T'B=TC\). All previously permanent edges stay permanent. In an old cycle whose mark is lost, every other edge of that cycle is now permanent. Indeed, the mark was the only source chosen there and the new marked and spare sources are all old marks.

*The limit.* Repeat, taking decreasing neighborhood bases at \(q,p\). Write \(T_i,M_i,L_i\) for the successive choices and \(D_i^*=M_i\cup L_i\). For every point other than \(q\) some \(D_i^*\) misses a neighborhood of it, and on that neighborhood its successors never again change. At \(q\) the successor stays \(p\). Let \(T_\infty\) be the eventual value. It is injective by taking a stage where both values have stabilized. Each \(y\ne p\) lies outside \(T_i(D_i^*)\) for some \(i\), so its preimage at this stage remains its preimage. This proves surjectivity. For continuity at \(q\), observe that \(T_\infty(D_i^*)\subseteq T_i(D_i^*)\), since the whole complementary image is already taken by permanent edges and \(T_\infty\) is injective. These images lie in arbitrarily small neighborhoods of \(p\). Thus \(T_\infty\) is continuous and by compactness is a homeomorphism.

Its moves are in \(R\), so the same holds for its integer powers. Conversely any pair in \(R\) lies on a common cycle at some stage. If the mark of that cycle is ever lost, consider the stage just before this happens. The two points still lie on one cycle there and all edges of that cycle except possibly the marked one persist in the limit. If the mark is never lost, its edge persists, and all edges of the original cycle except possibly its spare one persist. The finite argument above gives a common \(T_\infty\)-orbit in both cases. These orbits are dense, proving minimality. \(\square\)

For the classification by invariants see [GPS95] and [GMPS10, Section 2].

**Proof of Theorem D.** Enumerate \(G\) and let \(F_n\) be generated by the first \(n\) terms. These groups are finite by local finiteness. Let \(E_n\) be the orbit relation of \(F_n\). These relations are tame, and their union is the orbit relation \(E\) of \(G\). By Proposition 8 \(E\) is an AF relation. If the action is minimal and \(X\) is a Cantor space, then the classes of \(E\) are dense, and Theorem 9 gives the homeomorphism. \(\square\)

*The converse.* A minimal equivalence relation on a Cantor space is the orbit relation of one homeomorphism if and only if it is an increasing union of tame relations. One implication follows from Proposition 8 and Theorem 9. For the other, compare [GPS04, Theorem 4.16]. Here is how it follows from the arguments below. A minimal homeomorphism gives an action of the countable amenable group \(\mathbb Z\). The fixed set of each power is closed and invariant, hence empty or the whole space. Thus (B) holds. The forward implication of Theorem E gives a continuous embedding of the orbit relation into \(E_0\). Proposition 20 gives the minimal AF subrelation and the closed thin exceptional set, and the embedding restricts to that set. The conjugacy in Proposition 14 then gives an AF exhaustion of the whole relation by pulling back the towers. Each tower relation is tame, as proved above. This use of the later arguments is confined to the converse. The equivalence gives a form of Melleray's question without reference to germs or measures.

**Example.** Fixed points can really occur on large sets. Let \(A=B=\{0,1\}^{\mathbb N}\), written additively modulo two, with normalized Haar probability. This is the fair product probability, since translations permute the cylinders of any finite set of coordinates transitively. Every singleton has measure zero. A countable dense set therefore has an open neighborhood of measure less than one. Its complement \(K\) is closed with empty interior and positive measure. Write \(A\setminus K\) as the disjoint union of clopen sets \(A_i\) by enumerating basic sets contained in it and removing the earlier ones. Let \(g\) change bit \(i\) of \(b\) for \((a,b)\in A_i\times B\) and fix \(K\times B\). Each bit is continuous by clopenness, and \(g\) is an involution.

Let \(L\) be generated by \(g\) and all translations changing only finitely many coordinates in each factor. This group is countable, and its elements have the form
\[
(a,b)\longmapsto(a+s,b+f(a)),
\]
where \(s\) and each \(f(a)\) have finite support and \(f\) is continuous. These properties are preserved under composition and inversion. In any finitely generated subgroup the projection to \(s\) has finite image, being finitely generated and abelian of exponent at most two. The kernel has finite index and hence is finitely generated by Schreier's lemma. It embeds by \(f\) in a group of functions under addition modulo two, so it too is finite. This proves local finiteness.

The translation subgroup acts freely and has dense orbits, since finitely many coordinate changes suffice to enter any basic open set. The formula shows that it already gives every \(L\)-orbit. The product probability is invariant by integrating first in \(b\), where the change is a translation for each fixed \(a\), and then in \(a\). The fixed set of \(g\) is \(K\times B\), its own boundary, of positive measure. Thus this minimal action fails (B).

The same example can have uncountably many stabilizers. Adjoin for each \(i\) the map \(h_i\) that adds bit \(i\) of \(a\) to bit zero of \(b\). These maps have the displayed form, so the countability, local finiteness, orbits, invariant probability and boundary example persist. Membership of \(h_i\) in the stabilizer of \((a,0)\) is equivalent to \(a_i=0\), so the stabilizer determines \(a\). Indeed, given any list \(H_i\) of subgroups, take \(a_i=1\) exactly when \(h_i\in H_i\). The stabilizer of \((a,0)\) differs from each \(H_i\).

## 5. The binary shift

### 5.1. An example

Let \(G\) be a countable discrete group. It acts on \(2^G=\{0,1\}^G\) by \((gx)(t)=x(g^{-1}t)\). Let \(\mathbf 1\) be the configuration that is constant with the value \(1\). For a continuous action of \(G\) on a space \(X\) we consider equivalence relations \(R\) that are contained in the orbit relation and are defined on a subset of \(X\), the field of \(R\). Such a relation is called **\(G\)-clopen** if the set \(\{x:x\,R\,gx\}\) is clopen for every \(g\in G\). For \(g=1\) this is the field. The action is called **continuously hyperfinite** if its orbit relation is the union of an increasing sequence of \(G\)-clopen equivalence relations with finite classes [KJ26, Definition 2.6].

Let \(p\) be prime. In the Prüfer group \(C_{p^\infty}\) of complex roots of unity of \(p\)-power order, set \(H_0=\{1\}\) and
\[
 u_j=\exp(2\pi i/p^{j+1}),\qquad H_{j+1}=\langle u_j\rangle .
\]
Here \(u_j\) has order \(p^{j+1}\), \(u_{j+1}^p=u_j\), and these levels exhaust the group. Conversely any abelian group with generators satisfying these three conditions is a copy of \(C_{p^\infty}\). In the product take the union of the cyclic subgroups generated by the corresponding pairs. The power equations make this an increasing union. Each projection is onto by exhaustion and injective by equality of the two orders at each level. An element in \(H_k\setminus H_{k-1}\) generates \(H_k\), since its exponent on the generator is prime to \(p\). Hence a proper subgroup is a level. If \(u_j\) is its first missing generator, it contains \(H_j\) and no element outside \(H_j\).

Call \(j\) eligible at \(x\) if \(j\le n\) or \(x\) is constant on \(H_j\). Define
\[
 x\,R_n\,y\quad\Longleftrightarrow\quad
 y\in H_jx\text{ for some eligible }j .
\]
Level zero gives reflexivity. A shift by a member of \(H_j\) preserves constancy on \(H_j\), giving symmetry. For successive steps at levels \(i,j\) take the larger level. If \(i<j\), eligibility at \(j\) transfers back through the first step since its motion belongs to \(H_j\). Thus the product witnesses transitivity. The relations increase and exhaust the orbit relation. For nonconstant \(x\), let \(\ell(x)\) be the last level of constancy. Then \([x]_{R_n}=H_{\max(n,\ell(x))}x\). A constant configuration has a singleton class.

Given \(g\), let \(k\) be its least level. Then \(x\,R_n\,gx\) holds exactly when \(k\) is eligible. Indeed, if \(gx=hx\) for \(h\in H_j\) at an eligible level \(j\), this follows by nesting for \(k\le j\). If \(j<k\), then \(h^{-1}g\) is outside \(H_{k-1}\) and generates \(H_k\). It fixes \(x\), so \(x\) is constant on \(H_k\). The converse uses \(g\) itself. This is a finite coordinate test, proving continuous hyperfiniteness.

### 5.2. Necessary conditions

We say that \(G\) satisfies **condition (I)** if for every subgroup \(H\) of \(G\) there is a finite set \(D_H\subseteq G\setminus H\) that meets every subgroup \(L\) with \(H<L\leq G\).

**Lemma 10.** Suppose that there is a \(G\)-clopen equivalence relation \(R\) with finite classes on a subset of \(2^G\) that contains \(\mathbf 1\). Then \(G\) is locally finite and satisfies (I).

**Proof.** *Local finiteness.* Take a finite symmetric generating set \(S\) of a subgroup \(A\). Mark \(a\in G\) by the configuration \(x_a\) equal to \(1\) except at \(a\), where it is \(0\). Then \(sx_a=x_{sa}\). For each \(s\in S\) the test for \(x\,R\,sx\) holds throughout a cylinder about \(\mathbf 1\), so it fails on only finitely many \(x_a\). Let \(B\) consist of the identity and all endpoints \(sa\) of these failed steps. Read a word in \(S\) by successive left multiplications. Its endpoint \(a\) either belongs to \(B\) or satisfies \(x_b\,R\,x_a\) for some \(b\in B\). Indeed a failed step puts the endpoint back in \(B\), and a successful one starts or continues a chain of related marks. This allows marks outside the field of \(R\). Finitely many finite classes and \(B\) account for all the distinct marks of \(A\). Thus \(A\) is finite.

*Condition (I).* Suppose that (I) fails for \(H\). Then \(H\) has infinite index, because otherwise one element of every left coset different from \(H\) would suffice. Let \(Y\) be the set of all points in the field of \(R\) that are fixed by \(H\). It is compact and contains \(\mathbf 1\). A configuration is fixed by \(H\) if and only if it is constant on all right cosets \(Ht\).

(i) For \(g\notin H\) the points of \(Y\) that are fixed by \(g\) form a closed set without interior points in \(Y\). To see this, let \(y\in Y\) and consider all points of \(Y\) that agree with \(y\) on a finite set \(A\). We may assume that \(A\) is so large that all configurations that agree with \(y\) on \(A\) belong to the field of \(R\). We look for \(t\in G\) such that \(Ht\) and \(Hg^{-1}t\) do not meet \(A\). The forbidden elements are those in \(\bigcup_{a\in A}(Ha\cup gHa)\). Choose \(2|A|+1\) distinct right cosets of \(H\). At each step take an overgroup \(L>H\) avoiding all previous representatives outside \(H\), and take the next representative in \(L\setminus H\). Its right coset cannot contain an earlier representative. Generate \(F\) by these representatives, \(A\) and \(g\). Local finiteness makes \(F\) finite and \([F:F\cap H]>2|A|\). Each of the sets \(Ha\) and \(gHa\) has \(|F\cap H|\) elements in \(F\). So there is such a \(t\) in \(F\). The cosets \(Ht\) and \(Hg^{-1}t\) are different, because \(g\notin H\). Give the two cosets different values, retaining the prescribed values on the cosets meeting \(A\), and complete the configuration \(x\) constantly on each remaining coset. Then \(gx\neq x\).

(ii) For every finite set \(B\subseteq G\) the set \(V_B\) of all \(x\in Y\) with \(x\,R\,gx\) for some \(g\notin BH\) is open and dense in \(Y\). It is open because \(R\) is \(G\)-clopen. Consider again all points of \(Y\) that agree with a given point of \(Y\) on \(A\), where \(A\) is as in (i). Since (I) fails, there is a subgroup \(L>H\) that contains no element of the finite set \((AA^{-1}\cup B)\setminus H\). If two elements of \(A\) belong to the same right coset of \(L\), then they belong to the same right coset of \(H\). So there is a configuration \(y\) with the given values on \(A\) that is constant on the right cosets of \(L\). It belongs to \(Y\) and is fixed by \(L\). Let \(g\in L\setminus H\). Then \(g\notin BH\), because otherwise \(L\) would contain an element of \(B\setminus H\). Since \(gy=y\) belongs to the field of \(R\), we have \(y\,R\,gy\), and so \(y\in V_B\).

By the Baire category theorem there is an \(x\in Y\) whose stabilizer is exactly \(H\) and that belongs to \(V_B\) for all finite \(B\). So the class of \(x\) contains \(gx\) for elements \(g\) from infinitely many left cosets of \(H\). These points are different, a contradiction. \(\square\)

### 5.3. The groups

**Lemma 11.** For any group \(G\) the following are equivalent.

(a) \(G\) is locally finite and satisfies (I).

(b) \(G\) has a central subgroup of finite index that is a direct sum of finitely many Prüfer groups.

If (a) holds, then every descending chain of subgroups of \(G\) becomes stationary.

**Proof.** Condition (I) passes to subgroups by intersection and to quotients by applying it to the inverse image of a subgroup and projecting the witnesses. For a decreasing sequence of subgroups with intersection \(H\), each element of \(D_H\) drops out at some stage. Beyond the last such stage, no term can properly contain \(H\).

*The center.* Under (I) there are only finitely many finite subgroups of order at most \(k\). Starting at the trivial subgroup, extend a subgroup \(H\) by adjoining one element of \(D_H\). There are finitely many choices. To reach a given finite subgroup \(L\) of order at most \(k\), as long as \(H<L\) choose such an element in \(L\). The size strictly increases, so \(k\) steps suffice. In particular \(x^k=1\) has only finitely many solutions for every \(k>0\), by considering the cyclic groups they generate.

Assume (a). Every element has finite order. Its conjugates generate cyclic groups of that same order. There are only finitely many such groups, each finite, so the conjugacy class is finite. Put \(Z=Z(G)\). For each \(d\in D_Z\) choose \(w_d\) not commuting with \(d\). The simultaneous centralizer of the \(w_d\) is exactly \(Z\), since a larger one would contain one of these \(d\). The list of conjugates of the \(w_d\) by \(g\) therefore determines \(gZ\). Each entry has finitely many possibilities, giving finite index.

*The divisible part.* We give the part of the abelian structure theorem needed here (compare [Rob96, 4.2.11]). The images of the factorial power maps on \(Z\) form a decreasing sequence. Let \(D=Z^{N!}\) be its stable value. Then \(Z/D\) satisfies (I) and has exponent dividing \(N!\), so it is finite. Also \(D\) is divisible. For \(n>0\) put \(m=N!\,n\). Every \(x\in D\) is \(a^{m!}\) for some \(a\in Z\), since \(D\) lies in every factorial image. Writing \(m!=mc\) gives the \(n\)-th root \((a^c)^{N!}\in D\).

Start with the trivial subgroup \(K\) of \(D\), viewed as an empty product of Prüfer groups. Suppose that we have such a finite product \(K<D\). Every element of \(K\) has a root of each prime degree. On a Prüfer factor one uses the next level for its own prime and invertibility of the power map on each finite level for other primes. Take an element of prime order \(p\) in \(D/K\) by taking a power of a nonidentity element of this torsion group. For a lift \(a\), take \(b\in K\) with \(b^p=a^p\). Then \(u_0=ab^{-1}\notin K\) has order \(p\). Successively take \(p\)-th roots \(u_{j+1}\) of \(u_j\) in \(D\). Their orders are \(p^{j+2}\), since taking the \(p\)-th power divides the order by its greatest common divisor with \(p\). The union \(P\) of the cyclic levels is a Prüfer group. Every nontrivial subgroup of \(P\) contains \(u_0\), so \(P\cap K=\{1\}\). Thus \(PK\) is the direct product of \(P\) and \(K\). A fixed finite witness set for (I) at the identity in \(D\) meets \(P\) outside \(K\). Each enlargement uses up at least one new witness. Hence the construction ends at \(D\), proving (b).

*Central extensions.* Let \(f:G\to Q\) be onto, with central kernel \(A\). Suppose that \(A,Q\) satisfy (I) and \(Q\) is torsion. We show that \(G\) satisfies (I). Fix \(H\le G\), write \(B=A\cap H\), and use witnesses in \(A\) for \(B\) and in \(Q\) for \(f(H)\). The first set already meets every \(L>H\) with \(L\cap A>B\).

For each witness \(q\) in the second set, let \(k\) be its order. If possible choose a lift \(t\) with \(t^k\in H\). Every other such lift is \(ta\) with \(a\in A\) and \(a^k\in B\), by centrality. The quotient \(A/B\) satisfies (I), so only finitely many cosets \(aB\) can occur. Add \(ta'\) for one representative \(a'\) of each of these cosets. These witnesses are outside \(H\) because \(q\notin f(H)\). If \(L>H\) and \(L\cap A=B\), then \(f(L)>f(H)\), since elements of \(L\) with images in \(f(H)\) belong to \(HB=H\). Choose a witness \(q\in f(L)\) and a lift \(x\in L\). Now \(x^k\in L\cap A=B\), so the construction included an element of \(xB\subseteq L\).

A Prüfer group satisfies (I) by the first missing generator in Section 5.1. The extension argument applied to projection onto one factor gives (I) for every finite product by induction, beginning with the trivial group. Such products are abelian torsion groups, hence locally finite. Indeed for a finite generating set \(S\) of a subgroup take \(n=\prod_{s\in S}\mathrm{ord}(s)\). Commutativity gives \(x^n=1\) throughout the subgroup, so it is finite by the finite-power bound above. Under (b), apply the extension argument once more to the finite quotient by the given central subgroup. Finite groups satisfy (I) by taking the full complement of each subgroup. For local finiteness intersect a finitely generated subgroup of \(G\) with that central subgroup. The intersection has finite index and is therefore finitely generated by Schreier's lemma. It is finite by local finiteness of the central subgroup, so the original finitely generated subgroup is finite. This proves (a). \(\square\)

For example, the binary shift of \(C_{p^\infty}\times F\) is continuously hyperfinite for every finite group \(F\) by Theorem C. The groups \(\bigoplus_{\mathbb N}\mathbb Z/2\mathbb Z\) and \(C_{2^\infty}\rtimes\mathbb Z/2\mathbb Z\), where the second factor acts by inversion, have infinitely many subgroups of order two and do not satisfy (I). In the first group use the single lamps, and in the second use all pairs \((a,t)\) with \(t\) the nonidentity element of the second factor. Each squares to the identity, since \(a\) is followed by \(a^{-1}\). Thus both shifts fail the test of Lemma 10.

### 5.4. The exhaustion

**Proof of Theorem C.** (4) implies (1). If the action on \(2^G\) is continuously hyperfinite, then one of the relations in the sequence contains the pair \((\mathbf 1,\mathbf 1)\). So (1) implies (2). By Lemmas 10 and 11, (2) implies (3). It remains to show that (3) implies (4). Let \(G\) act continuously on a zero-dimensional second countable Hausdorff space \(X\). We use (I) and Lemma 11.

Enumerate \(G\), with repetitions allowed. Let \(H_j\) be generated by the first \(j\) terms. Thus \(H_0=\{1\}\subseteq H_1\subseteq H_2\subseteq\cdots\) are finite subgroups with union \(G\). Let \(\mathcal P_j\) be the partition of \(X\) that is generated by the sets \(hU_i\) with \(h\in H_j\) and \(i\leq j\), where \(U_1,U_2,\ldots\) is a countable clopen base with the empty set adjoined. Such a base exists by second countability, by refining each basic open set with countably many clopen sets. These are finite clopen partitions, \(\mathcal P_{j+1}\) refines \(\mathcal P_j\), the group \(H_j\) permutes the elements of \(\mathcal P_j\), and together they separate the points of \(X\). Let \(P_j(x)\) be the element of \(\mathcal P_j\) that contains \(x\), and let
\[
S_j(x)=\{h\in H_j:hx\in P_j(x)\}.
\]
This is the stabilizer of the set \(P_j(x)\) in \(H_j\). It is a subgroup, and it depends only on \(P_j(x)\). For \(0\leq n\leq k\) let
\[
A_{n,k}(x)=H_nS_{n+1}(x)S_{n+2}(x)\cdots S_k(x),\qquad C_n(x)=\bigcup_{k\geq n}A_{n,k}(x)\,x .
\tag{8}
\]
These are products of sets in the given order. The factors need not commute.

*Consistency.* We show by induction on \(k\) that
\[
A_{n,k}(ax)\,a=A_{n,k}(x)\qquad\text{for all }a\in A_{n,k}(x).
\tag{9}
\]
This is clear for \(k=n\). Let \(k>n\) and \(a=us\) with \(u\in A_{n,k-1}(x)\) and \(s\in S_k(x)\). The points \(sx\) and \(x\) belong to the same element of \(\mathcal P_k\). Since \(u\in H_k\) permutes these sets, \(usx\) and \(ux\) belong to the same element of \(\mathcal P_k\), and so of all \(\mathcal P_j\) with \(j\leq k\). Hence \(A_{n,k}(ax)=A_{n,k}(ux)\). Moreover \(S_k(ux)=uS_k(x)u^{-1}\). By induction
\[
A_{n,k}(ax)\,a=A_{n,k-1}(ux)\,uS_k(x)u^{-1}us=A_{n,k-1}(x)\,S_k(x)=A_{n,k}(x).
\]
The sets \(A_{n,k}(x)\) increase with \(k\). So if \(y\in C_n(x)\), then (9) for all large \(k\) gives \(C_n(y)=C_n(x)\). Hence the sets \(C_n(x)\) are the classes of an equivalence relation \(R_n\). We have \(R_n\subseteq R_{n+1}\), because \(H_nS_{n+1}(x)\subseteq H_{n+1}\), and the union of these relations is the orbit relation, because \(H_nx\subseteq C_n(x)\).

*\(R_n\) is \(G\)-clopen.* Let \(g\in H_k\) with \(k\geq n\). We claim that
\[
x\,R_n\,gx\iff g\in A_{n,k}(x).
\tag{10}
\]
The right side depends only on \(P_1(x),\ldots,P_k(x)\), so it defines a clopen set. For the forward implication take \(a\in A_{n,l}(x)\) with \(ax=gx\), enlarging \(l\) to at least \(k\). It suffices to have \(ax,gx\) in the same atom of \(\mathcal P_l\). If \(l>k\), write \(a=us\) with \(s\in S_l(x)\) and \(u\in A_{n,l-1}(x)\). Since \(u\in H_l\) permutes the atoms, \(ux,usx\) are in the same atom. Thus \(ux,gx\) agree at level \(l-1\), and we can drop the last factor. At level \(k\) we obtain \(u\in A_{n,k}(x)\) with \(u^{-1}g\in S_k(x)\). Right multiplication by \(S_k(x)\) preserves \(A_{n,k}(x)\), including when \(k=n\), proving (10). The reverse implication follows directly from (8).

*The classes are finite.* Put \(H=\mathrm{Stab}(x)\) and \(B=Z(G)\cap H\). The subgroups between \(B\) and \(H\) are determined by their images in the finite group \(G/Z(G)\), since the kernel on \(H\) is \(B\). Let \(D\) be the finite union of \(D_L\) over \(B\le L\le H\). For any subgroup \(S\) moving \(x\), put \(K=BS\), a subgroup by centrality. Then \(L=K\cap H<K\), so take \(d\in D_L\cap K\). It is outside \(H\), and writing \(d=bu\) with \(b\in B,\ u\in S\) gives \(dx=ux\) by centrality. Thus one finite set detects motion by every subgroup at \(x\).

For large \(j\) the atom \(P_j(x)\) excludes all \(dx\ne x\) with \(d\in D\), by separation and refinement. Taking \(S=S_j(x)\) shows that it fixes \(x\) from then on. In (8) these late factors act first, so the class is already the image of a single finite product. \(\square\)

## 6. Splitting and absorbing

In this section \(X\) is a Cantor space with a compatible metric. A Borel measure \(\mu\) on \(X\) is **invariant** under an equivalence relation \(R\) if \(\mu(f(A))=\mu(A)\) for every Borel injection \(f:A\to X\) with Borel domain and graph in \(R\).

*Testing invariance.* Suppose a countable family of homeomorphisms of \(X\) has graphs covering \(R\). If \(\mu\) is invariant under all of them, it is invariant under \(R\). Indeed, enumerate the maps and partition \(A\) according to the first one that sends \(x\) to \(f(x)\). These pieces are Borel and their images are Borel because each map is a homeomorphism. The images are disjoint by injectivity, so we can add the equalities for the pieces. Conversely, invariance under \(R\) gives invariance under any homeomorphism with graph in \(R\), by restriction to Borel sets.

For any tower relation \(T\), finitely many homeomorphisms moving inside \(T\) have graphs covering \(T\). Each such graph is relatively open in \(T\). Indeed near any pair on the graph, local separation forces the second point in the pair to be the image of the first. Now use the intrinsic description of Section 4.3 and compactness of \(T\). Thus for an AF relation we have a countable covering family of moves inside the relation.

A closed set \(Y\) is called **thin** for \(R\) if \(\mu(Y)=0\) for every invariant probability, and it is called **sparse** if it meets every class in at most one point. When we write that \(S\) is an AF subrelation of \(R\), we mean that the system of \(R\) extends that of \(S\).

### 6.1. Splitting along a closed thin set

**Lemma 12.** Let \(R\) be a minimal AF relation on \(X\) and let \(C\subseteq X\) be closed and thin. Then there is a minimal AF subrelation \(S\) of \(R\) with the following properties.

(a) \(C\) is sparse for \(S\), and \(S[C]=R[C]\).

(b) \(R\setminus S\subseteq S[C]\times S[C]\). In particular \(S[x]=R[x]\) for all \(x\notin R[C]\), and \(R\) is generated by \(S\) and \(R|_C\).

(c) \(S\) and \(R\) have the same invariant probabilities.

Matui proves a similar theorem [Mat08, Theorem 2.1], in which the restriction \(R|_C\) has to be étale and \(S|_C\) can be prescribed. We do not need a condition on \(R|_C\), because we only want the diagonal on \(C\).

**Proof.** Write \(R=\bigcup_{n\geq0}T_n\) with the \(T_n\) increasing tower relations. We give each point a succession of labels in its own class, fixing the labels of \(C\). Equal labels must stay equal. If two equivalent points never acquire the same label, we shall force both labels into \(C\). To keep the new classes dense, each label will receive a whole class of an earlier tower.

*Making room.* Fix \(n\) and let \(N\geq1\) bound all the class sizes of \(T_n\). There is a \(k>n\) such that every \(T_k\)-class \(B\) satisfies
\[
2N\,|B\cap C|\leq |B|.
\tag{11}
\]
Otherwise choose a violating class at each later stage and take a weakly convergent subsequence of the uniform probabilities on these classes. Each homeomorphism moving inside a fixed \(T_i\) permutes every chosen class from stage \(i\) on. The limit probability is therefore invariant under this homeomorphism, by testing against continuous functions. The countable covering family above gives invariance under \(R\). But \(C\) is closed, so its measure in the limit is at least \(1/(2N)\), contrary to thinness.

*Labels on one class.* Write \(D=B\cap C\). If \(D\) is empty, give all of \(B\) a single label in \(B\). Otherwise \(B\) contains at least \(2|D|\) classes of \(T_n\) by (11), and at most \(|D|\) meet \(D\). Reserve a different \(T_n\)-class missing \(D\) for each \(d\in D\).

For \(z\in D\) put \(f(z)=z\). For any other \(z\in B\), look for the least \(i\leq n\) with \(T_i[z]\cap D\neq\emptyset\). If there is one, choose \(f(z)\) from this intersection by a fixed rule depending only on the set. Otherwise give the whole \(T_n\)-class the label for which it was reserved, or any one fixed element of \(D\) if it was not reserved.

Every label used receives a whole \(T_n\)-class. Moreover, if \(i\leq n\), \(y\in T_i[z]\) and \(f(y)\neq f(z)\), then \(f(z)\in C\cap T_i[z]\). Indeed if the class meets \(D\), we chose a label there. If it misses \(D\), all the earlier choices are empty for both points and all the later sets of choices coincide. Their rule for a class with no choices is also the same.

*Continuity.* Given an open set \(W\supseteq C\), we obtain a continuous map \(f:X\to X\) moving inside \(T_k\). It fixes \(C\), every label used receives a whole \(T_n\)-class, and
\[
i\leq n,\quad y\in T_i[z],\quad f(y)\neq f(z)
\quad\Longrightarrow\quad f(z)\in W\cap T_i[z].
\]
Here we allow \(W\) in place of \(C\) so that these requirements persist near a class on which we have assigned the labels.

To see this, extend the assignment on \(B=T_k[x]\) by a \(T_k\)-move at each of its finitely many points, using disjoint clopen neighborhoods and the identity elsewhere. Call this continuous map \(f\) for the moment. Two continuous maps with pointwise \(T_k\)-equivalent values that agree at one point agree near it, by local separation. For each \(T_i\) take a finite family of homeomorphisms moving inside \(T_i\) whose graphs cover \(T_i\). Write the points of the moving class \(T_k[x']\) as \(g x'\) with \(g\) in the family for \(T_k\).

If \(g x\in C\), the equality \(f(g x')=g x'\) persists near \(x\). Otherwise \(g x'\) stays outside \(C\) near \(x\). Next take a \(T_k\)-move \(h\) such that the whole \(T_n\)-class of \(h x\) has label \(f(g x)\). The equalities \(f(a h x')=f(g x')\) persist for each of the finitely many moves \(a\) covering \(T_n\). This gives the required whole class near \(x\).

For the last requirement take \(z=g x\) and \(y=a z\) with \(a\) in the family for \(T_i\), \(i\leq n\). Equal labels remain equal. When they differ, \(f(z)\in C\cap T_i[z]\). Thus \(f\) agrees near \(z\) with a \(T_i\)-move through \((z,f(z))\), and its values there lie in \(W\). This proves the requirement near \(x\) for all the finitely many tests at once.

Take a clopen neighborhood of \(x\) on which all the tests hold and saturate it under \(T_k\). This saturation is clopen, and the tests concern entire classes. Finitely many such saturated sets cover \(X\). Subtract earlier sets from later ones and use the corresponding maps on the resulting saturated clopen parts. This gives the asserted global rule.

*Increasing kernels.* Let \(k_0=0\) and \(q_0=\mathrm{id}\). At step \(j\) use \(n=k_j\), take \(k_{j+1}=k\) as in (11), and use \(W_j=\bigcup_{c\in C}B(c,1/(j+1))\) for \(W\). Write \(f_j\) for the resulting map and put
\[
q_{j+1}=f_j\circ q_j,\qquad S_j=\{(x,y):q_j(x)=q_j(y)\},\qquad S=\bigcup_j S_j .
\]
Each \(q_j\) moves inside \(T_{k_j}\). Its kernel is a closed equivalence relation, with local separation inherited from \(T_{k_j}\). For a pair \((x,y)\in S_j\) choose a \(T_{k_j}\)-move \(h\) taking \(x\) to \(y\). The equality \(q_j(z)=q_j(hz)\) persists near \(x\). When \(x\neq y\), interchange a small clopen neighborhood there with its disjoint \(h\)-image, using the inverse on the image and the identity elsewhere. This gives an ambient move in the kernel. For \(x=y\) take the identity. Thus \(S_j\) is a tower relation. Composition makes the kernels increasing and the inclusions into \(T_{k_j}\) preserve their germs. Hence \(S\) is an AF subrelation of \(R\).

Every \(S_{j+1}\)-class contains an entire \(T_{k_j}\)-class. Indeed \(f_j\) sends some such class to the single label \(f_j(q_j(x))\), and \(q_j\) maps that class into itself. For any nonempty open \(O\) the open sets \(T_i[O]\) increase to \(X\) by minimality. Compactness gives \(T_i[O]=X\) for some \(i\). Taking \(k_j\geq i\) shows that every \(S_{j+1}\)-class meets \(O\).

*The exceptional classes.* All the maps \(q_j\) fix \(C\), so \(C\) is sparse for \(S\). Suppose \((x,y)\in R\setminus S\). Fix \(i\) with \(y\in T_{k_i}[x]=B\). At step \(i\) both labels belong to \(B\). For \(j\geq i\), if both labels are in \(B\), the next labels are distinct and the last requirement on \(f_j\), applied in both orders at level \(k_i\), puts them in \(B\cap W_j\). Since \(B\) is finite and \(C\) is closed, \(B\cap W_j\subseteq C\) for all large \(j\). A point whose label belongs to \(C\) is \(S\)-equivalent to that label. Thus both endpoints belong to \(S[C]\). This gives \(R[C]=S[C]\) and equality of the classes off this saturation. Inside the saturation we can join any \(R\)-pair by moving its two ends by \(S\) into \(C\) and using \(R|_C\) there.

*Measures.* A closed sparse set for any minimal AF relation on \(X\) is thin. Indeed, construct continuous maps \(a_i\) moving inside the relation so that \(a_i(x)\) are all distinct for each \(x\). Given finitely many earlier maps, at each point choose a move avoiding their values. The class is infinite by density and perfectness. The inequalities persist locally, so use these moves on a subordinate finite clopen partition. A collision of images of two points of the sparse set forces equivalent sources and hence equal sources. Thus the restrictions are injections with pairwise disjoint images of equal measure, proving the assertion.

An \(S\)-invariant probability therefore vanishes on \(C\) and on \(S[C]\), a countable union of images of \(C\) under covering moves. Restrict a Borel injection moving inside \(R\) to the complement of \(R[C]=S[C]\) in its domain. It moves there inside \(S\), while the discarded domain and its image lie in the same null saturation. This gives \(R\)-invariance. The converse follows from inclusion. \(\square\)

### 6.2. Copies of \(E_0\)

Let \(E_0\) be the relation on \(2^{\mathbb N}\) of all pairs of sequences that differ at only finitely many places. A **continuous embedding** of a relation \(E\) on a space \(Y\) into \(E_0\) is an injective continuous map \(f:Y\to2^{\mathbb N}\) such that \((x,y)\in E\) if and only if \((f(x),f(y))\in E_0\).

**Lemma 13.** Let \(R\) be a minimal AF relation on \(X\), and let \(Y\subseteq X\) be closed and thin for \(R\). There is an injective continuous map \(\pi:2^{\mathbb N}\to X\) such that \((u,v)\in E_0\) if and only if \((\pi(u),\pi(v))\in R\), and such that \(\pi(2^{\mathbb N})\) is thin for \(R\) and does not meet \(R[Y]\).

This is a special case of [Mat08, Lemma 3.1], where \(E_0\) is replaced by an arbitrary AF relation. The proof there is only sketched, so we give a proof of the case that we need.

**Proof.** Apply Lemma 12 to \(Y\). Write the resulting minimal AF relation as \(S=\bigcup_{m\geq0}T_m\) with increasing tower relations. Now \(Y\) is sparse for \(S\), and off \(S[Y]=R[Y]\) the two relations agree.

For every \(k\), the closed set \(T_k[Y]\) has empty interior. Otherwise, by local separation there is a nonempty open subset of \(T_k[Y]\) meeting each \(T_k\)-class at most once. It contains distinct \(S\)-equivalent points, by perfectness and minimality. Their representatives in \(Y\) are \(S\)-equivalent and so are equal. This puts the two points in one \(T_k\)-class, a contradiction.

*Binary choices.* Number the digits from zero. At stage \(n\) take a common nonempty clopen base \(U_n\) and homeomorphisms \(a_{n,u}\) depending only on the first \(n\) digits of \(u\). They move inside a common \(T_{k_n}\) with \(k_n\geq n\). Start with \(X\), the identity and \(k_0=0\). The cells \(D_{n,u}=a_{n,u}(U_n)\) will decrease with \(n\).

Choose a nonempty open \(V\subseteq U_n\setminus T_{k_n}[Y]\) meeting each \(T_{k_n}\)-class at most once. Shrink \(V\) until every \(a_{n,u}(V)\) has diameter less than \(1/(n+1)\), using the finiteness of the family. Choose distinct \(S\)-equivalent points in \(V\) and a move \(h\) taking the first to the second inside some \(T_{k_{n+1}}\), with \(k_{n+1}>k_n\). Take a nonempty clopen neighborhood \(U_{n+1}\) of the first point so that \(U_{n+1}\) and \(h(U_{n+1})\) are disjoint subsets of \(V\). Put
\[
a_{n+1,u}=a_{n,u}\circ h^{u(n)} .
\]
The new cells are nested in the old ones, have the required diameter bound, and miss \(T_n[Y]\) since the old moves stay inside \(T_{k_n}\). Also
\[
x\in D_{n+1,u},\quad y\in D_{n+1,v},\quad (x,y)\in T_n
\quad\Longrightarrow\quad u(n)=v(n).
\tag{12}
\]
Indeed, undoing the old moves gives two \(T_{k_n}\)-equivalent points in \(V\), which must coincide and therefore lie in the same one of the disjoint subsets.

The nested cells for \(u\) determine a unique point \(q(u)\) by compactness and the diameter bounds. The same bounds give continuity since a finite prefix determines a cell. The image avoids \(S[Y]\). By (12) equality of points implies equality of all digits, and membership of a pair in \(T_j\) implies agreement of digits from \(j\) on. Conversely if \(u,v\) agree from \(j\) on, then for \(n\geq j\) and every \(z\)
\[
(a_{n,u}(z),a_{n,v}(z))\in T_{k_j}.
\]
At \(j\) both moves lie in that tower, and subsequent steps precompose both by the same map. Take \(z_n\in U_n\) and use \(z=z_n\). The two entries tend to \(q(u)\) and \(q(v)\), so closedness of the fixed tower gives the claim in the limit.

*Thinness.* For \(i\geq0\) put the digits of \(u\) at the even places of a sequence \(b_i(u)\), and put a single one at place \(2i+1\) among the odd places. The maps \(q\circ b_i\) have pairwise disjoint compact images. Matching points with the same input gives homeomorphisms from the first image onto all the others, moving inside \(S\) since only the marker changes. The images have equal measure for every \(S\)-invariant probability, hence measure zero. Take \(\pi=q\circ b_0\). Inserting these fixed odd digits preserves and reflects eventual equality. The two relations agree on the image and every \(R\)-invariant probability is \(S\)-invariant. This proves all the assertions. \(\square\)

### 6.3. Absorbing pairs over a thin set

**Proposition 14.** Let \(R\) be a minimal AF relation on \(X\), let \(E\supseteq R\) be an equivalence relation, and let \(Y\subseteq X\) be a closed set that is thin for \(R\) such that
\[
E\setminus R\subseteq R[Y]\times R[Y].
\tag{13}
\]
If \(E|_Y\) has a continuous embedding into \(E_0\), then \(E\) is the orbit relation of a minimal homeomorphism of \(X\).

The extension we need is the following case of a theorem of Melleray and Robert, extending a theorem of Krieger. We give a proof for AF relations.

**Theorem 15 [MR23, Theorem 3.11].** Let \(S\) be a minimal AF relation on \(X\), let \(K\) and \(L\) be closed sets that are sparse for \(S\), and let \(h:K\to L\) be a homeomorphism. Then \(h\) extends to a homeomorphism \(H\) of \(X\) such that \((x,y)\in S\) if and only if \((H(x),H(y))\in S\).

**Proof.** Write \(S=\bigcup_{k\geq0}T_k\) with \(T_0\) the diagonal and \(T_k\) increasing tower relations. Call a homeomorphism bounded if its graph lies in some \(T_k\). Compositions of bounded homeomorphisms are bounded, using the larger index. We shall move the two copies of \(K\) in \(X\), given by the inclusion and by \(h\), so that they agree on more and more clopen tests. At each step we interchange whole classes, preserving the earlier tests and tower relations.

*Tests on a class.* Given \(k\) and a finite family \(\mathcal P\) of clopen sets, take a finite family \(F\) of moves in \(T_k\) whose graphs cover \(T_k\), including the identity. Fix this choice for each \(k,\mathcal P\). The profile of \(z\) records all the truth values
\[
gz\in V,\qquad gz=g'z,\qquad (gz,g'z)\in T_i
\quad(g,g'\in F,\ V\in\mathcal P,\ i\leq k).
\]
These are locally constant. For the last test, failure persists by closedness. If it holds, compose \(g\) with a \(T_i\)-move from \(gz\) to \(g'z\). The composite agrees with \(g'\) near \(z\) by local separation in \(T_k\). Equality is the test for \(i=0\).

*One interchange.* Suppose that \(x,y:K\to X\) are embeddings with sparse images and \(x(t),y(t)\) agree in the current profile for each \(t\). Given another profile, we shall find a bounded homeomorphism \(u\) preserving all the old sets in \(\mathcal P\) and all the old relations \(T_i\), \(i\leq k\), such that \(u(x(t))\) agrees with \(y(t)\) in the new profile.

For fixed \(t\), intersect the old profile class of \(x(t)\) with the new profile class of \(y(t)\). This is an open neighborhood of \(y(t)\). It contains a nonempty open part outside \(T_k[x(K)]\) by the empty interior argument of Lemma 13. By minimality some bounded move sends \(x(t)\) into that part. The required profile agreements and separation from its old class persist for nearby parameters, and \(x\) is an embedding. Thus there is a neighborhood of \(x(t)\) on which this move works for every source point of \(x(K)\) there. Add the complement of \(x(K)\), using the identity, and take a subordinate finite clopen partition. Pasting the moves gives a continuous map \(f\) moving inside a common \(T_l\) with \(l\geq k\).

There is a clopen neighborhood \(D\) of \(x(K)\), sparse for \(T_l\), on which \(z,f(z)\) agree in the old profile but lie in different \(T_k\)-classes. Indeed the complement of the off-diagonal pairs of \(T_l\) is open, by closedness and local separation. It contains \(x(K)\times x(K)\), so compactness gives a neighborhood of \(x(K)\) whose square lies in this complement. Intersect with the two open conditions on \(z,f(z)\) and shrink to a clopen neighborhood.

For each \(z\in D\) interchange the two \(T_k\)-classes by
\[
gz\longleftrightarrow g f(z)\qquad(g\in F).
\]
Leave the remaining points fixed. The pairs of classes are disjoint for different \(z\) because each pair lies in \(T_l[z]\) and \(D\) is sparse there. The equality tests give a well-defined involution. The other tests preserve membership in the old sets and every \(T_i\) with \(i\leq k\), since any \(T_i\)-pair lies in a single \(T_k\)-class. The map \(f\) is locally equal to a \(T_l\)-move by local separation, so the two maps of \(z\) in each interchange are continuous and open. They are injective on \(D\) by sparseness. The pieces on which we interchange are therefore clopen and the maps between them continuous. This yields the desired bounded homeomorphism \(u\), with \(u(z)=f(z)\) for \(z\in D\).

*Alternating the two sides.* Keep bounded homeomorphisms \(a,b\) of \(X\) such that \(a(t)\) and \(b(h(t))\) agree in the current profile for all \(t\in K\). Start with the identity on both sides, \(k=0\) and \(\mathcal P=\emptyset\). Enumerate all pairs \((n,V)\) of a tower index and a clopen subset of \(X\). There are only countably many by compactness and second countability.

For the next pair keep \(a\) fixed, enlarge \(k\) to include \(n\) and a bound for \(a\), and add \(a(V)\) to \(\mathcal P\). Use the interchange with \(x(t)=b(h(t))\), \(y(t)=a(t)\) and the enlarged profile as new test. The images remain sparse because both maps move inside \(S\). Replace \(b\) by \(u\circ b\). Now reverse the roles, adding \(b(V)\), including a bound for \(b\) and moving only the \(a\)-side. Denote completed stages by \(a_i,b_i,k_i,\mathcal P_i\).

Once a set belongs to \(\mathcal P_i\), membership of \(a_i(z)\) and of \(b_i(z)\) in that set is unchanged at later stages for every \(z\). Likewise for each \(r\leq k_i\), membership of \((a_i(z),a_i(z'))\) in \(T_r\) is unchanged, and likewise on the other side. In particular the step for \((n,V)\) records membership of the original points in \(V\) on both sides. It also ensures that each \(T_n\)-pair goes on each side into \(T_{k_i}\), by the chosen bounds and preservation in the second half.

*Taking the limit.* Match \(z\) to \(w\) when for all stages \(i\) and all \(V\in\mathcal P_i\)
\[
a_i(z)\in V\quad\Longleftrightarrow\quad b_i(w)\in V .
\]
For fixed \(z\), each subsequential limit of \(w_m=b_m^{-1}a_m(z)\) is a match, by persistence of earlier tests and clopenness. Every clopen test of \(w\) is recorded at some stage on the \(b\)-side. Thus the match is unique and the sequence converges to it. Reversing the roles gives the inverse map. Both maps are continuous, since the preimage of a clopen set is given by the corresponding clopen test at the stage where it was recorded. The homeomorphism \(H\) so obtained extends \(h\) by profile agreement for the identity move.

For \((z,z')\in T_n\) take a stage \(i\) after the test \((n,\emptyset)\). For every \(m\geq i\) the pair \((a_m(z),a_m(z'))\) is in \(T_{k_i}\). Thus \((b_m(w_m),b_m(w'_m))\) is in \(T_{k_i}\), and by persistence so is \((b_i(w_m),b_i(w'_m))\). Consequently all \((w_m,w'_m)\) for \(m\geq i\) lie in one fixed tower, at the larger of \(k_i\) and a bound for \(b_i\). Closedness gives \((H(z),H(z'))\in S\). Interchanging the roles proves the converse. \(\square\)

**Proof of Proposition 14.** Apply Lemma 12 to \(R,Y\), obtaining \(R_0\). Then \(Y\) is sparse and thin for \(R_0\). By (13) and Lemma 12(a),(b) both ends of every pair in \(E\setminus R_0\) lie in \(R_0[Y]\).

*Infinitely many copies.* Let \(f:Y\to2^{\mathbb N}\) be the given embedding and let \(\pi\) be the map of Lemma 13 for \(R_0,Y\). Index binary coordinates by pairs of natural numbers, using a fixed bijection. For \(i\in\mathbb N\), let \(\theta(i,u)\) be zero outside row \(i\), and in that row put ones at even columns and the digits of \(u\) at odd columns. Let \(\theta(\infty,u)\) be identically zero. This defines a continuous map on \((\mathbb N\cup\{\infty\})\times 2^{\mathbb N}\) with the one-point compactification topology on the first factor. Each digit tests only a single isolated row and at most one input digit. Different rows give inequivalent sequences since one row has infinitely many markers that the other lacks.

Put \(p_i(y)=\pi(\theta(i,f(y)))\) and let \(C\) be the compact image of \((\mathbb N\cup\{\infty\})\times Y\) under this map. Thus \(C\) is thin for \(R_0\) and misses \(R_0[Y]\). Different rows have no \(R_0\)-pairs between them. For finite \(i\) the map \(p_i\) is injective and
\[
(p_i(y),p_i(y'))\in R_0\iff (f(y),f(y'))\in E_0\iff(y,y')\in E .
\tag{14}
\]

*Moving the copies.* Apply Lemma 12 to \(R_0,C\) to get \(S\). The sets \(Y\cup C\) and \(C\) are closed and sparse for \(S\), by sparseness of \(Y\) for \(R_0\) and the separation of the two sets of classes. Define a map from \(Y\cup C\) onto \(C\) by
\[
y\mapsto p_0(y),\qquad p_i(y)\mapsto p_{i+1}(y),\qquad
p_\infty(y)\mapsto p_\infty(y).
\]
The source and target lists give continuous surjections from the same compact space \(Y\sqcup((\mathbb N\cup\{\infty\})\times Y)\). They have identical fibers, the only identifications being those in the row at infinity. Hence they induce a homeomorphism, also when \(Y\) is empty, in which case \(C\) is empty. On \(C\) the relations \(E\) and \(R_0\) agree because \(C\) misses \(R_0[Y]\). For the same reason no \(E\)-pair joins \(Y\) to \(C\). By (14) the shift therefore takes \(E|_{Y\cup C}\) exactly to \(R_0|_C\).

Theorem 15 extends this shift to a homeomorphism \(H\) preserving \(S\) in both directions. Each pair in \(R_0\setminus S\) has both ends in \(S[C]\). Each pair in \(E\setminus S\) has both ends in \(S[Y\cup C]\). Indeed, if an endpoint is \(R_0\)-equivalent to a point of \(Y\), it is either \(S\)-equivalent to that point or belongs to \(S[C]\).

Pairs in \(S\) stay in \(S\) in both directions. For an \(E\)-pair outside \(S\), move both ends by \(S\) into \(Y\cup C\), use the shift there and move back by \(S\) on the image side. This gives an \(R_0\)-pair. In reverse, move the ends of any \(R_0\)-pair outside \(S\) by \(S\) into \(C\) and use the inverse shift. Consequently
\[
(x,y)\in E\iff(H(x),H(y))\in R_0 .
\]
Pulling back the towers of \(R_0\) makes \(E\) AF. By Theorem 9 a homeomorphism \(T\) realizes \(R_0\), so \(H^{-1}TH\) realizes \(E\) and is minimal. \(\square\)

**Lemma 16.** Let \(R\) be a minimal AF relation on \(X\) and let \(Y_1,Y_2,\ldots\) be closed sets that are thin for \(R\). Then there is a closed thin set \(Y\) with \(Y_i\subseteq R[Y]\) for all \(i\).

**Proof.** Number the sets from zero. Fix \(p\in X\). For each \(i\), minimality provides at every point a move taking it into the ball of radius \(1/(i+1)\) about \(p\). Use the moves on a subordinate finite clopen partition to get a continuous map \(f_i\) moving inside \(R\) with values in that ball. The compact set \(K_i=f_i(Y_i)\) is thin since it lies in \(R[Y_i]\), and \(Y_i\subseteq R[K_i]\). Then \(Y=\{p\}\cup\bigcup_i K_i\) is closed, since away from \(p\) only finitely many \(K_i\) can meet a sufficiently small neighborhood. It is thin by countable additivity and thinness of the sparse set \(\{p\}\). \(\square\)

## 7. Towers and the criterion

Let a countable amenable group \(G\) act continuously on a compact metrizable zero-dimensional space \(X\). Let \(E\) be its orbit relation and \(\mathcal M\) the set of its invariant Borel probabilities. This set is weakly compact, since each group element acts continuously by pushforward on the compact space of probabilities. We shall specify where we need minimality, the Cantor space hypothesis and the condition
\[
\mu(\partial\,\mathrm{Fix}(g))=0\qquad\text{for all }g\in G\text{ and }\mu\in\mathcal M ,
\tag{B}
\]
where \(\mathrm{Fix}(g)\) is the set of fixed points and \(\partial\) denotes the boundary.

A **\(G\)-tower relation** is a tower relation \(R\) such that for each \((x,y)\in R\) some \(g\in G\) takes \(x\) to \(y\) and satisfies \((z,gz)\in R\) near \(x\). Thus \(R\subseteq E\). In the terminology of Section 4.3, this says that the germs between levels are given by group elements. Indeed the local move and the level map through a pair agree near the source by local separation.

### 7.1. Towers that capture given motions

Let \(R\subseteq E\) be an equivalence relation and \(T\subseteq G\) finite. We say that \(R\) captures \(T\) at \(x\) if \(tx\in R[x]\) for all \(t\in T\).

**Lemma 17.** Let a countable amenable group \(G\) act continuously on a compact metrizable zero-dimensional space \(X\). Assume (B) for all invariant probabilities \(\mu\in\mathcal M\). Let \(T\subseteq G\) be finite and \(\varepsilon>0\). There is a \(G\)-tower relation that captures \(T\) at all points outside a set \(N\) with \(\mu(N)<\varepsilon\) for all \(\mu\in\mathcal M\).

For a related construction by random partitions see [ET24]. Here we use one Følner set and keep track of the multiplicities of the points in its image.

**Proof.** Enlarge \(T\) to be symmetric and contain \(1\). Put \(\eta=\varepsilon/(|T|+3)\) and choose a nonempty finite Følner set \(F\) with
\[
|TF|-|F|<\frac{\eta^2}{|T|}|F|.
\]
We try to cover \(X\) with groups of points of the form \(gx\), \(g\in F\), assigning these points the same image \(x\). We keep an account of edges that may fail to stay together. Different elements of \(F\) can give the same point, so the estimate at the end uses the successive layers of their multiplicities.

*Where the equalities are stable.* Let \(Z\) be the union of the boundaries of the fixed sets of the elements of \(F^{-1}TF\). It is closed and null for every \(\mu\in\mathcal M\) by (B). There is a clopen \(U\supseteq Z\) with \(\mu(U)<\eta\) for all these probabilities. Indeed each probability admits such a neighborhood by regularity, compactness of \(Z\) and the clopen basis. The inequality persists in a weak neighborhood of that probability. Take the intersection of the neighborhoods of \(Z\) from a finite subcover of \(\mathcal M\), taking \(X\) for an empty intersection. At each \(x\in X\setminus U\) all tests \(tgx=hx\), \(t\in T\), \(g,h\in F\), are locally constant since they test membership in \(\mathrm{Fix}(h^{-1}tg)\).

*Covering a clopen piece.* Keep clopen sets \(P,D\), initially empty, and a locally constant \(a:X\to G\), initially \(1\). The points of \(P\) have been covered, and we call those of \(D\) charged. We require
\[
\mu(D)\leq\eta\mu(P)\qquad(\mu\in\mathcal M).
\]
For \(t\in T\), if at least one of \(y,ty\) is covered, then either an endpoint is charged or both are covered and \(a(y)y=a(ty)ty\). Once a point is covered we keep its value of \(a\).

Consider \(S,J\subseteq F\). At a center \(x\) impose two conditions. The points \(gx\), \(g\in S\), must be distinct, and \(tgx\in Sx\) for every \(g\in S\setminus J\) and \(t\in T\). We want, wherever these conditions hold in \(X\setminus U\),
\[
\eta\,|\{g\in S:gx\notin P\}|\leq |J|.
\]
This bound persists as \(P\) grows. On the compact set \(X\setminus U\) the two conditions are locally constant, using \(1\in T\) for the first. Cover the centers satisfying them by finitely many clopen neighborhoods \(W\) on which they hold and the sets \(gW\), \(g\in S\), are pairwise disjoint. Such neighborhoods exist by separating the finitely many distinct points.

Treat each \(W\) in turn. For each \(B\subseteq S\), let \(V\) consist of the \(x\in W\) for which the currently uncovered labels in \(S\) are exactly \(B\). This set is clopen. If \(\eta|B|\leq|J|\), do nothing. Otherwise add all \(gV\), \(g\in B\), to \(P\), put \(a(gx)=g^{-1}\) there, and add all \(gV\), \(g\in J\), to \(D\). The covered mass increases by \(|B|\mu(V)\) and the charged mass by at most \(|J|\mu(V)\). For a new point \(gx\) with \(g\notin J\), any neighbor \(tgx\) outside the old \(P\) equals \(hx\) for some \(h\in B\) and has the same assigned image. This handles every edge newly meeting \(P\), using symmetry of \(T\) when the other endpoint is new. Edges already meeting \(P\) keep the old guarantee.

All levels above a center in \(V\) are now covered. At other centers of \(W\) the uncovered list has not changed, by disjointness of the translates of \(W\) and injectivity of each translation. Thus processing all subsets \(B\) gives the bound on \(W\). Processing the finitely many neighborhoods and all pairs \(S,J\subseteq F\) gives it simultaneously for all the required centers.

*Counting with multiplicities.* Fix \(x\notin U\). For \(0\leq j<|TF|\) put
\[
C_j=\{y:|\{g\in F:gx=y\}|>j\},\qquad
C'_j=\{y:|\{g\in TF:gx=y\}|>j\}.
\]
We have \(C_j\subseteq C'_j\), and \(t C_j\subseteq C'_j\) for every \(t\in T\) by left multiplication of the labels. Take \(S\subseteq F\) with one representative per point of \(C_j\) and let \(J\) consist of those \(g\in S\) for which some \(tgx\) lies outside \(C_j\). These sets satisfy the two conditions. Assigning to each such \(g\) one pair \((t,tgx)\) gives an injection into \(T\times(C'_j\setminus C_j)\). Hence
\[
\eta|C_j\setminus P|\leq |J|\leq |T|(|C'_j|-|C_j|).
\]
Summing counts each point as often as its multiplicity. Thus
\[
\eta\,|\{g\in F:gx\notin P\}|
\leq |T|(|TF|-|F|)<\eta^2 |F|.
\]
Integrate the uncovered count against \(\mu\in\mathcal M\), using the bound \(|F|\) on \(U\). By invariance its integral is \(|F|\mu(X\setminus P)\), so \(\mu(X\setminus P)\leq \eta+\mu(U)<2\eta\).

*The tower.* Take the kernel of \(y\mapsto a(y)y\). It is closed and has local separation wherever \(a\) is constant. If \(y,z\) have the same image, \(a(z)^{-1}a(y)\) takes \(y\) to \(z\) and moves nearby points inside the kernel. As in Lemma 12, a local move through a nontrivial pair gives an ambient move by interchanging two disjoint clopen neighborhoods. This proves the \(G\)-tower property. The points where \(T\) is not captured lie in
\[
(X\setminus P)\cup D\cup\bigcup_{t\in T}t^{-1}D .
\]
The measure of this union is less than \((|T|+3)\eta=\varepsilon\) for every \(\mu\in\mathcal M\). \(\square\)

**Lemma 18.** Assume (B). Let \(R\) be a \(G\)-tower relation, \(F\subseteq G\) finite and \(\varepsilon>0\). There is a \(G\)-tower relation \(R'\supseteq R\) whose system extends that of \(R\) and that captures \(F\) outside a set \(N\) with \(\mu(N)<\varepsilon\) for all \(\mu\in\mathcal M\).

**Proof.** For empty \(X\) take \(R'=R\). Otherwise choose a representative \(r(x)\) of every class. To make the choice locally a group move, cover \(X\) by finitely many clopen sets each meeting any class at most once. Their \(R\)-saturations are clopen. Take the unique representative in the first set meeting the class. The index is locally constant and a local group move from \(x\) to \(r(x)\) gives this choice throughout a neighborhood. Thus \(r\) is continuous, constant on classes and given by finitely many elements of \(G\), say in \(P\).

Apply Lemma 17 to \(P\cup PF\) and \(\varepsilon\), obtaining \(R_1\). Put
\[
(x,y)\in R'\iff (r(x),r(y))\in R_1.
\]
This closed equivalence relation contains \(R\). On an old transversal near \(x\) shrink until its image under \(r\) lies in a transversal for \(R_1\). Two \(R'\)-equivalent points there have equal representatives and hence are equal. For an \(R'\)-pair \(x,y\), let \(a,c\) give \(r\) near \(x,y\), and let \(d\) be a local group move in \(R_1\) from \(r(x)\) to \(r(y)\). Then \(c^{-1}da\) gives a local move in \(R'\) through \(x,y\). This proves the tower property and inclusion gives compatibility of germs. Wherever \(R_1\) captures \(P\cup PF\), both \(r(x)\) and \(r(gx)\) belong to \(R_1[x]\) for \(g\in F\). This proves capture. \(\square\)

### 7.2. Averages on the classes

A \(G\)-tower relation can have more invariant probabilities than the action. We shall extend the tower so that its invariant probabilities give nearly the same mass to two prescribed translates. First we need strict comparison for clopen sets.

*Strict clopen comparison.* Still allowing any action as at the start of Section 7, suppose \(A,B\) are clopen and \(\mu(A)<\mu(B)\) for every \(\mu\in\mathcal M\). Then \(A\) packs into \(B\) by a clopen partition and group elements. For infinite \(G\) and nonempty \(X\) this follows from [GL26, Theorem A(i)]. For comparison by states in ordered semigroups see [Rør04, Proposition 3.2]. We derive the assertion for all \(G\) from Theorem B(a).

There is a nonempty finite \(F\subseteq G\) such that
\[
|\{u\in F:ux\in A\}|<|\{u\in F:ux\in B\}|\qquad(x\in X).
\]
Otherwise let \(T_i\) consist of \(1\) and the first \(i+1\) elements of an enumeration of \(G\), allowing repetitions. Choose nonempty finite \(F_i\) with \(|T_iF_i|<(1+1/(i+1))|F_i|\) and a violating point \(x_i\). Pass to a weakly convergent subsequence of the images of the uniform probabilities on \(F_i\) under \(u\mapsto ux_i\). These probabilities \(\nu_i\) count with multiplicity. For \(g\in T_i\) and \(U\) clopen we have
\[
\nu_i(g^{-1}U)\leq\nu_i(U)+\frac{|T_iF_i|-|F_i|}{|F_i|}.
\]
Indeed, multiplication by \(g\) sends a label counted on the left either to a label counted on the right or into \(T_iF_i\setminus F_i\), injectively. Clopen masses converge. In the limit we obtain the inequality with zero error for each \(g\), and applying it to \(g^{-1},g^{-1}U\) gives equality. The clopen sets generate the Borel sets and are closed under intersections, so the limit lies in \(\mathcal M\). Its mass on \(A\) is at least that on \(B\), a contradiction.

Put \(n=|F|\). At a center \(x\) consider source rows \((u,i)\in F\times\{1,\ldots,n+1\}\) with \(ux\in A\) and target rows \((v,j)\in F\times\{1,\ldots,n\}\) with \(vx\in B\). If the two counts of labels are \(a<b\), then \((n+1)a\leq nb\) since \(a\leq n\). Choose an injection of the source rows into the target rows depending only on the two subsets of \(F\). The choice is locally constant. On source row \((u,i)\) at \(y\in A\) read this injection at \(x=u^{-1}y\). If it gives \((v,j)\), send \(y\) to \(vx\) on that row. The destination and its row recover \(x\), hence the injection and the original row and point. Restricting to \(n^2+1\) source rows gives a packing into \(n^2\) target rows. Theorem B(a) gives the required packing of one copy.

*Counting on towers.* For a tower relation \(T\), write \(c_x(V)=|T[x]\cap V|\) and \(h_x=|T[x]|\). These counts are locally constant for clopen \(V\). Indeed choose moves from \(x\) to each member of \(T[x]\). On a small clopen transversal about \(x\) their values stay distinct and membership in \(V\) is unchanged. They still exhaust each class, because each of the finitely many covering moves agrees near \(x\) with the chosen move having the same value there.

We shall use two consequences. First, a homogeneous linear inequality between the counts of three clopen sets on every class holds also between their masses for every finite \(T\)-invariant measure. On the saturation of a small transversal as above the levels over any clopen part of it have the same measure, so multiply the inequality by that part's measure. Finitely many such saturations cover \(X\). Subtract earlier saturations from later ones and add the inequalities. Second, for integers \(0\leq m(h)\leq h\) one can select \(m(h)\) points of each class of height \(h\) by a clopen set. In one class select the desired number of points and separate them from the rest of the class by a clopen set. The set of points where this clopen set selects the right number in the class is clopen and saturated by local constancy of the counts. Use a finite cover by such sets and again subtract earlier sets. This also lets us select a locally constant number \(q(x)\) between zero and \(h_x\) that is constant on classes. On the clopen part where \(q(x)=n\), use the selection for \(m(h)=\min(n,h)\).

When \(T\) is a \(G\)-tower, every \(\mu\in\mathcal M\) is \(T\)-invariant by the countable list of group moves and Section 6.

From now on suppose \(X\) is a Cantor space and the action is minimal. We first dispense with (B).

**Lemma 19.** Let \(R\) be a \(G\)-tower relation, \(\varepsilon>0\), and let \(f:X\to\mathbb R\) be continuous with \(\int f\,d\mu=0\) for every \(\mu\in\mathcal M\). There is a \(G\)-tower relation \(R'\supseteq R\) whose system extends that of \(R\) such that
\[
\left|\frac{1}{|R'[x]|}\sum_{y\in R'[x]}f(y)\right|<\varepsilon
\qquad(x\in X).
\]

**Proof.** Given \(g\in G\), a clopen \(U\) and \(0<\delta<1\), put \(A=g^{-1}U\), \(B=U\). We first extend \(R\) to a \(G\)-tower relation \(T\) so that
\[
|\nu(A)-\nu(B)|\leq\delta
\quad\text{for every }T\text{-invariant probability }\nu .
\tag{15}
\]
We call this the clopen test. At first only the probabilities of \(\mathcal M\) are known to give \(A\) and \(B\) equal mass. We use them to arrange the classes, then bound the difference class by class.

*Joining classes.* For the current tower write \(r\) for the representative map of Lemma 18 and \(H=\{x:r(x)=x\}\) for its set of representatives. It is closed by continuity and open because the equality \(r(x)=x\) persists near \(x\) by local separation. Give each class the integer score
\[
s(x)=c_x(A)-c_x(B).
\]
Suppose a clopen set \(J\subseteq H\) packs into a clopen set \(P\) of selected points in classes based outside \(J\), by a piecewise group map \(p\). Attach each class based at \(z\in J\) to the class of \(p(z)\). Explicitly, use the map
\[
r'(x)=
\begin{cases}
r(p(r(x))) & \text{if }r(x)\in J,\\
r(x)&\text{otherwise}.
\end{cases}
\]
Its values lie in \(H\setminus J\), where it is the identity. It is locally a group move, so its kernel is a \(G\)-tower as in Lemma 17. This kernel contains the current relation. Over each remaining representative we have its old class together with the classes attached to it. The number added is at most the number of selected points in the receiving class by injectivity. The heights and the integers \(s\) add over these disjoint classes.

*Reducing the mass of nonzero representatives.* Let \(N\geq1\) bound the original heights. Initially \(-N\leq s\leq N\), and we shall maintain this bound. Choose an integer \(L>N/\delta\) and put
\[
K=(N+1)^N N,\qquad
\eta=\frac{1}{2\cdot 2^L K(N+1)N+1},\qquad
\rho=(N+1)N\eta.
\]
In particular \(2\cdot 2^L K\rho<1\).

Process \(j=N,N-1,\ldots,1\). Let \(F\) be the set of current representatives of score \(s=j\). In classes with \(s<0\) select \(\lceil -s/j\rceil\) points and elsewhere none, giving a clopen set \(P\). The required number is at most \(-s\) when \(s<0\), hence at most the height. For every \(\mu\in\mathcal M\) we have \(\mu(F)\leq\mu(P)\). Indeed, on the union \(D\) of classes of score \(j\) the difference of the counts of \(A,B\) equals \(j\) times the count of \(F\). On the complement it is at least \(-j\) times the count of \(P\). The class count rule gives
\[
j\mu(F)=\mu(A\cap D)-\mu(B\cap D)
=\mu(B\setminus D)-\mu(A\setminus D)\leq j\mu(P).
\]

If \(F\) is empty make no change. Otherwise take a nonempty clopen \(Q\subseteq F\) with \(0<\mu(Q)\leq\eta\) for every \(\mu\in\mathcal M\). A point in \(F\) has more than \(1/\eta\) distinct translates since its orbit is dense in a perfect space. Shrink a clopen neighborhood inside \(F\) until the corresponding translates are pairwise disjoint. This gives the upper bound. Every nonempty open set has positive mass by minimality since its translates cover \(X\). Thus \(\mu(F\setminus Q)<\mu(P)\) for all these probabilities. Apply strict clopen comparison and attach the classes based in \(F\setminus Q\) to the classes of their selected points.

A negative class now has score \(s+jm\) for some \(0\leq m\leq\lceil -s/j\rceil\), hence between \(-N\) and \(j-1\). No other remaining class changes. The mass of the representatives with score greater than \(j-1\) is bounded by the previous mass above \(j\) plus \(\eta\), since the only other possibilities lie in \(Q\). Heights increase by a factor at most \(N+1\) per step. After all \(N\) steps the heights are at most \(K\) and the positive representatives have mass at most \(N\eta\). On the negative classes the count of \(B\) exceeds that of \(A\) by at least one, and on the complement the opposite excess is at most \(N\) times the count of positive representatives. Applying the class count rule to these two parts and using \(\mu(B)=\mu(A)\) bounds the negative representatives' mass by \(N\) times the positive representatives' mass. Thus all the nonzero representatives together have mass at most \(\rho\).

*Increasing the heights.* Perform \(L\) more steps. At each step pack the nonzero representatives into the zero representatives and attach their classes. To justify this inductively, the current heights are at most \(2^L K\) and the mass of nonzero representatives is at most \(\rho\). The whole base has mass at least \(1/(2^L K)>2\rho\) by class counts. Thus strict comparison applies. Each receiving class gets at most one attachment, so heights at most double. The new nonzero representatives are images of the old ones under the injective packing, so their mass is still at most \(\rho\). Their scores stay unchanged and each of their heights increases by at least one. These facts give the induction, using the height bound \(2^i K\) after \(i\) steps.

Now each nonzero score occurs at height at least \(L\). Thus \(|s(x)|\leq \delta h_x\) on every class because \(N/L<\delta\). Applying the class count rule to both signs gives (15).

*From tests to averages.* Starting with \(R\), extend the tower successively for all triples \((g,U,j)\) with \(g\in G\), \(U\) clopen and \(j\geq0\), using (15) with error \(1/(j+2)\). The list is countable. If the assertion of the lemma failed, at every stage we could choose a class on which the absolute average of \(f\) is at least \(\varepsilon\). Pass to a weakly convergent subsequence of the uniform probabilities on these classes. Each such probability is invariant under its stage since the covering moves permute the class, and hence under every preceding stage. For each fixed test all sufficiently late probabilities satisfy (15). Clopen masses converge, so the limit satisfies the test with arbitrarily small errors and is action-invariant. The integrals of \(f\) must therefore tend to zero, contradicting the choice of the classes. The germ systems extend one another by the inclusions. \(\square\)

### 7.3. A large AF subrelation

We return to (B). We shall use capture twice. It gives a short construction for the clopen test in (15), and it places all remaining pairs over a single closed thin set.

*The clopen test using capture.* Let \(R\) be the current \(G\)-tower relation, \(g\in G\), \(U\) clopen, \(A=g^{-1}U\) and \(B=U\). For \(0<\delta<1\) put \(e=\delta/2\). Let \(N\geq1\) bound the old heights and choose an integer \(L>N/e\). There is a finite \(F\subseteq G\) with \(|Fx|\geq L\) for every \(x\). Indeed, at each point some \(L\) translates are distinct. They stay distinct in a neighborhood, so take the union of the lists for a finite cover. Include \(g,g^{-1}\) in \(F\).

By Lemma 18 extend \(R\) to a \(G\)-tower relation \(T\) such that the set \(M\) of points where \(F\) is not captured satisfies
\[
\mu(M)<\frac{1}{(2L+1)(1+2/e)}\qquad(\mu\in\mathcal M).
\]
Use the class counts of \(T\). Call a class bad if \(h_x<L\), \(c_x(A)-c_x(B)>e h_x\) or \(c_x(B)-c_x(A)>e h_x\). Write \(D\) for the union of the other classes. These tests give clopen unions of classes.

The short classes are in \(M\). Let \(J\) be the union of classes satisfying the second test. For \(\mu\in\mathcal M\), the class count rule and invariance give
\[
e\mu(J)\leq \mu(A\cap J)-\mu(B\cap J)\leq \mu(M),
\]
since \(g\) sends \((A\cap J)\setminus M\) into \(B\cap J\). For the third test use \(g^{-1}\) and exchange \(A,B\). Thus
\[
\mu(X\setminus D)\leq (1+2/e)\mu(M)<1/(2L+1).
\]
Choose a clopen \(P\subseteq D\) with \(\lfloor h_x/L\rfloor\) points in every good class. For \(h_x\geq L\) we have \(L\lfloor h_x/L\rfloor\leq h_x\leq 2L\lfloor h_x/L\rfloor\). Hence for any finite \(T\)-invariant measure \(\lambda\)
\[
L\lambda(P)\leq\lambda(D)\leq 2L\lambda(P),\qquad
|\lambda(A\cap D)-\lambda(B\cap D)|\leq e\lambda(D).
\]
In particular \(\mu(X\setminus D)<\mu(P)\) for all \(\mu\in\mathcal M\). Strict comparison gives a packing \(p:X\setminus D\to P\) by clopen pieces.

We retain the good classes of \(T\) and attach the old \(R\)-classes from the bad part. With \(r\) the representative map of \(R\), let \(a(x)=x\) on \(D\) and \(a(x)=p(r(x))\) elsewhere. Use the relation
\[
(x,y)\in S\iff (a(x),a(y))\in T.
\]
It is a \(G\)-tower. Indeed \(a\) is locally a group move and is injective on small neighborhoods, so the pullback has local separation and the same local move formula as in Lemma 18. It contains \(R\) because \(D\) is \(R\)-saturated and \(r\) is constant on each old class. On \(D\) the relation agrees with \(T\).

If \(\nu\) is an \(S\)-invariant probability, its restriction to \(D\) is a finite \(T\)-invariant measure, since \(D\) is \(T\)-saturated. The old representatives outside \(D\) map injectively by \(p\) into \(P\) along pairs of \(S\). Counting the at most \(N\) points per old class gives
\[
\nu(X\setminus D)\leq N\nu(P)\leq (N/L)\nu(D)\leq e.
\]
The discrepancy on \(D\) is at most \(e\nu(D)\), and on its complement it is at most \(e\). This proves (15) for \(S\).

**Proposition 20.** Under condition (B) there are a minimal AF relation \(R\subseteq E\) whose set of invariant probabilities is \(\mathcal M\), and a closed set \(Y\) that is thin for \(R\), such that \(E\setminus R\subseteq R[Y]\times R[Y]\).

**Proof.** Start with the diagonal. Enumerate all triples \((g,U,j)\) as in the proof of Lemma 19. For each triple first apply Lemma 18 to capture \(\{g\}\) with error \(1/(j+2)\), then extend the resulting relation by the preceding construction for (15) with the same error. Enlargement preserves capture at every point where it already holds. Let \(R_n\) be the successive towers and \(R=\bigcup_nR_n\). The germs are compatible, and \(R\subseteq E\).

*Measures.* Every \(\mu\in\mathcal M\) is invariant under \(R\), by the countable list of group moves. Conversely an \(R\)-invariant probability is invariant under every stage. Thus (15) holds for every \(g,U\) with errors tending to zero. We get equality on the clopen sets and hence invariance under \(G\).

*Minimality.* Fix \(x\). A weak subsequential limit of the uniform probabilities on \(R_n[x]\) is invariant under \(R\) by the argument of Lemma 12, so belongs to \(\mathcal M\). It gives full measure to the closed set \(\overline{R[x]}\). Since every nonempty open set has positive measure for this probability, the class is dense.

*The exceptional set.* For \(g\in G\) put \(P_g=\{x:(x,gx)\in R\}\) and let \(Y_g\) be the complement of its interior. The tests for \((g,X,j)\) give \(\mu(X\setminus P_g)=0\) for all \(\mu\in\mathcal M\), since each of the corresponding miss sets contains \(X\setminus P_g\). Let \(x\in P_g\) belong to none of the boundaries in (B). Some tower in the sequence contains the pair, so there is an \(h\in G\) with \(hx=gx\) and \((z,hz)\in R\) near \(x\). Since \(x\) belongs to \(\mathrm{Fix}(h^{-1}g)\) and misses its boundary, \(hz=gz\) near \(x\). Thus \(x\) belongs to the interior of \(P_g\). Countability and (B) give \(\mu(Y_g)=0\), so each closed \(Y_g\) is thin for \(R\). If \((x,gx)\notin R\), then \(x\in Y_g\) and \(gx\in Y_{g^{-1}}\). Lemma 16 gives one closed thin \(Y\) whose saturation contains all these sets. \(\square\)

**Proof of Theorem E.** Suppose that a homeomorphism \(T\) of \(X\) has orbit relation \(E\). It is minimal. For the embedding compare [KJ26, Corollary 2.37]. We use Lemma 21 for the action of \(\mathbb Z\) generated by \(T\).

Regard \(X\) as a subspace of \(2^{\mathbb N}\) and fix \(p\in X\). For each \(n\) choose a point different from \(p\) with the same first \(n\) digits, using perfectness. Take a nonempty clopen \(U_n\) on which those digits agree with \(p\) and a longer prefix agrees with the chosen point but differs from \(p\). Every \(x\) is outside \(U_n\) for all sufficiently large \(n\).

For each \(n\) every point has a forward iterate in \(U_n\). Indeed finitely many sets \(T^{-i}U_n\), \(i\in\mathbb Z\), cover \(X\) by minimality and compactness. If \(k\) bounds the absolute values of these indices, apply the cover to \(T^kx\) to get a hit at some time \(i+k\geq0\). Let \(s_n(x)\) be the first point in \(U_n\) on the forward orbit starting at time zero. The first time is locally constant, since membership up to and including that time is decided by finitely many clopen tests. Its range is finite by compactness. Thus \(s_n\) is continuous and uses finitely many powers of \(T\). If \(x\notin U_n\), then \(s_n(x)=s_n(Tx)\). For each integer \(j\) we may chain these equalities along the finite segment between \(x\) and \(T^jx\) for all large \(n\). Lemma 21 gives the embedding. This direction uses no assumption on fixed sets.

Conversely let \(f\) be a continuous embedding of \(E\) into \(E_0\). Take \(R,Y\) from Proposition 20. The restriction of \(f\) to \(Y\) is a continuous embedding of \(E|_Y\), so Proposition 14 gives the homeomorphism. \(\square\)

This direction uses the embedding only on the closed set \(Y\), which has measure zero for every invariant probability of the action.

## 8. Continuous embeddings into \(E_0\)

### 8.1. Bounded maps that agree eventually

Let a countable group \(G\) act continuously on a zero-dimensional second countable Hausdorff space \(X\), and let \(E\) be the orbit relation. Fix a countable clopen basis, obtained by refining each member of a countable basis by clopen sets and taking a countable subcover there. Its membership digits identify \(X\) with a subspace of \(2^{\mathbb N}\). Write \(x|_m\) for the first \(m\) digits of \(x\), and compare points lexicographically. A strict comparison of prefixes of equal length persists at all greater lengths. We shall often take the least of a finite nonempty list of continuous functions at \(x\), where the list of indices may itself vary locally constantly. This gives a continuous function. Indeed the list of indices is fixed near \(x\), and any losing candidate keeps losing nearby by a strict prefix comparison. Given a neighborhood of the minimum, all the candidates tied for it at \(x\) stay in this neighborhood near \(x\).

A map \(s:X\to X\) is called **bounded** if there is a finite set \(D\subseteq G\) with \(s(x)\in Dx\) for all \(x\in X\).

**Lemma 21 [KJ26, Lemma 2.45].** Suppose that there are bounded continuous maps \(s_0,s_1,\ldots\) of \(X\) into itself such that
\[
(x,y)\in E\implies s_m(x)=s_m(y)\text{ for all large }m .
\tag{16}
\]
Then \(E\) has a continuous embedding into \(E_0\).

**Proof.** We use the method of [KJ26]. We must keep track of the moves made, since several elements can give the same point. Let \(s_n(x)\in D_nx\) with \(D_n\) finite, and put \(K_n=D_n^{-1}D_n\). Write \(x\,R_n\,y\) if \(s_j(x)=s_j(y)\) for every \(j\geq n\). These equivalence relations increase to \(E\), with \(R_n[x]\subseteq K_nx\) by agreement at \(j=n\).

*Moving to the least point.* At resolution \(m\) start at \(x\) and take steps numbered \(0,\ldots,m-1\). At step \(n\), from the current point \(z\), keep those \(g\in K_n\) for which
\[
s_j(z)|_m=s_j(gz)|_m\qquad (n\leq j<m).
\]
Of these keep all that minimize \((gz)|_m\). The set is nonempty since \(1\) passes the tests. Choose one by a fixed choice function on finite nonempty sets and go to \(gz\). Each choice is locally constant in \(z\) by the finite prefix tests. For fixed \(z,n\) the set of minimizing moves stabilizes as \(m\) increases. Indeed every failure of \(z\,R_n\,gz\) is witnessed by one \(j\) and one digit, and the finitely many different candidate points are distinguished by long enough prefixes. The stabilized move takes \(z\) to the least point of \(R_n[z]\).

For each fixed \(n\), the product of the first \(n\) moves, with the last move on the left, stabilizes as \(m\) increases. The resulting point belongs to \(R_n[x]\). This follows by induction from the empty product, the preceding observation and \(R_n\subseteq R_{n+1}\). Let \(a_m(x)\) be the product of all \(m\) moves at resolution \(m\), with \(a_0=1\). Each \(a_m\) is locally constant with finite range. We claim that
\[
x\,E\,y\quad\Longrightarrow\quad
\exists c\in G\quad cx=y,\quad a_m(x)=a_m(y)c\text{ for all large }m.
\tag{17}
\]
Choose \(n\) with \(x\,R_n\,y\). For all large \(m\) the moves through step \(n\) have stabilized on both sides. Their products \(u,v\) satisfy \(ux=vy\), the least point of the common class. All later steps multiply both products on the left by the same factors. Take \(c=v^{-1}u\).

*The code.* Let \(A_i\) be the range of \(a_i\), and set \(\Lambda_n=\bigcup_{i=0}^n A_i A_{n+1}^{-1}\). Block \(n\) records
\[
a_{n+1}(x)a_n(x)^{-1}
\quad\text{and}\quad
(h a_{n+1}(x)x)|_n\quad(h\in\Lambda_n).
\]
Each block is locally constant. By (17) the blocks of two points in one orbit agree for all large \(n\). Conversely suppose they agree for every \(n\geq l\). Multiplying the inverses of the recorded increments from \(l\) through \(n\) gives
\[
a_l(x)a_{n+1}(x)^{-1}=a_l(y)a_{n+1}(y)^{-1}.
\]
This common element is in \(\Lambda_n\). The corresponding prefixes show that \(a_l(x)x\) and \(a_l(y)y\) agree in the first \(n\) digits for every \(n\geq l\). Thus they coincide, so \(x\,E\,y\). If \(l=0\) we get \(x=y\).

Number the possible values of each block injectively by natural numbers. In row \(n\) of a binary array put a single \(1\), in the column numbered by the value of block \(n\). Read the array using a bijection \(\mathbb N^2\to\mathbb N\) with \((n,j)\) sent to an index at least \(n\). Each digit is continuous. Finitely many differing rows give only finitely many differing digits, and agreement from digit \(k\) on implies agreement of every row numbered at least \(k\). This gives the required embedding. \(\square\)

**Subgroups of finite index.** Let \(G_0\) be a subgroup of finite index in \(G\), and let \(s_0,s_1,\ldots\) be bounded continuous maps of \(X\) that satisfy (16) for the orbit relation of \(G_0\). Then there are also such maps for the orbit relation of \(G\). For this let \(a_1,\ldots,a_k\) represent the cosets \(G_0a_i\), and let \(s'_m(x)\) be the least one of the points \(s_m(a_1x),\ldots,s_m(a_kx)\). These maps are continuous by the finite minimum argument and bounded by \(D_m\{a_1,\ldots,a_k\}\) when \(D_m\) bounds \(s_m\). If \(y=gx\), write \(a_i g=h a_j\) with \(h\in G_0\). Then \(s_m(a_i y)=s_m(a_j x)\) for all large \(m\), simultaneously for the finitely many \(i\). Thus \(s'_m(x)\leq s'_m(y)\) eventually. Applying the same argument to \(g^{-1}\) gives the reverse inequality.

### 8.2. Relations with finite classes

A group is **polycyclic** if it has a finite series of subgroups, each normal in the next one, with cyclic factors. It is virtually polycyclic if a subgroup of finite index is polycyclic, and locally virtually polycyclic if all its finitely generated subgroups are virtually polycyclic.

Subgroups and quotients of polycyclic groups are polycyclic, by intersecting the series with the subgroup or taking its image. Each cyclic step adds at most one generator and is a union of countably many cosets of the preceding group. These facts give the corresponding closure and finite generation for virtually polycyclic groups, since intersections and images of a subgroup of finite index still have finite index in the respective groups, and one can add finitely many coset representatives. Thus a virtually polycyclic group is countable and has only countably many subgroups, since each is generated by a finite set. Every increasing sequence of subgroups becomes stationary, since the union is finitely generated.

*Passing to a torsion-free subgroup.* Every virtually polycyclic group has a torsion-free subgroup of finite index (compare [Rob96, 5.4.15]). It suffices to prove this for a polycyclic group \(D\). Induct on the length of its series, starting with the trivial group. Let \(J\) be the penultimate term and choose a torsion-free subgroup \(U\) of finite index in \(J\). If \(D/J\) is finite, \(U\) works. Otherwise lift a generator of \(D/J\cong\mathbb Z\) to \(t\). Let \(T\) be the quotient of \(J\) by the intersection of the conjugates of \(U\) in \(J\). This is finite, since that intersection is the kernel of the action on the cosets. There are only finitely many homomorphisms \(J\to T\), determined by the images of finitely many generators. The intersection \(V\) of their kernels has finite index in \(J\), lies in \(U\) by the quotient map and is characteristic in \(J\), since precomposition with any automorphism permutes the homomorphisms. Thus \(V\) is normal in \(D\). The subgroup \(V\langle t\rangle\) has finite index since representatives for \(J/V\) suffice. Every element \(vt^i\) of finite order has \(i=0\) by projection to \(D/J\), and then \(v=1\).

Let a countable group \(W\) act continuously on a zero-dimensional second countable Hausdorff space \(Y\). We look for the following property.

* (Q) There are equivalence relations \(F_0,F_1,\ldots\) on \(Y\) and finite sets \(J_0,J_1,\ldots\subseteq W\) such that \(F_n[y]\subseteq J_ny\) for all \(y\in Y\), the set \(\{y:(y,gy)\in F_n\}\) is clopen for every \(g\in J_n\), and every pair of points in one orbit of \(W\) belongs to \(F_n\) for all large \(n\).

The relations \(F_n\) need not increase. Let \(S\) be a finite symmetric subset of a group that acts on \(Y\). Two points of a set \(V\subseteq Y\) belong to the same **\(S\)-component** of \(V\) if they are connected by a path in \(V\) whose steps are given by elements of \(S\).

**Theorem 22 [CJMST23, Theorem 10.7].** Let a virtually polycyclic group \(Q\) act freely and continuously on a zero-dimensional second countable Hausdorff space \(Y\). There is a number \(b\) such that for every finite symmetric set \(S\subseteq Q\) there is a cover of \(Y\) by \(b\) clopen sets whose \(S\)-components have a bounded number of points.

**Proof.** We give the normal series argument of [CJMST23, Sections 6 and 10] in the form needed here. For a normal subgroup \(N\) of \(Q\) consider the following assertion. For each finite \(C\subseteq Q\) there is a number \(d\) such that for every finite \(S\subseteq N\) we have a cover of \(Y\) by \(d\) clopen sets. Each set \(U\) has a locally constant label \(a:Y\to N\) of finite range satisfying
\[
a(gx)g=a(x)\qquad (g\in CS,\ x,gx\in U).
\]
We call this compatibility for \(CS\). In particular a step of \(CS\) within \(U\) belongs to \(N\). At \(N=Q\), take \(C=\{1\}\). Along any \(S\)-path in \(U\) the point \(a(x)x\) stays fixed. Thus the size of each component is at most the size of the range of \(a\), and we take the maximum over the cover, using zero for an empty family.

The intersection of the conjugates of a polycyclic subgroup of finite index in \(Q\) is normal of finite index and solvable, since cyclic extensions preserve solvability. Read its derived series from the bottom up. All its terms are normal in \(Q\), since they are characteristic in that intersection. The factors are finitely generated abelian. We therefore need the assertion for the trivial subgroup, a step from \(N\) to \(M\) with \(M/N\) finitely generated abelian, and a final step with \(M=Q\) and \(Q/N\) finite.

*Starting the induction.* For \(N=\{1\}\) we need a finite clopen coloring separating \(x\) from \(gx\) for \(g\in C\setminus\{1\}\). First give \(x\) the shortest prefix distinguishing it from all these neighbors, and number the prefixes, with lengths included, by natural numbers. Freeness gives such a prefix. Its number is locally constant since the search ends after finitely many clopen tests. Adjacent points have different numbers. Set \(A=C\cup C^{-1}\) and start with color zero everywhere. In increasing order of the numbers recolor each corresponding set of points, giving \(x\) a color among \(|A|+1\) absent from \(Ax\), using a fixed rule on the current color pattern. Only the later endpoint of an edge needs to avoid the final color of the earlier one. Each stage is locally constant, and the stage at which \(x\) takes its final color is locally constant too. Use the color classes with label \(1\).

*Coloring the group elements.* Suppose the assertion holds for \(N\), and fix \(C\) for the step to \(M\). Write \(D=CS\) and \(D^*=\{1\}\cup D\cup D^{-1}\). We claim that we can choose \(k\) before \(S\), so that after \(S\) is given there is a finite symmetric \(B\subseteq M\) containing \(1\) and a coloring of
\[
E=B^{-1}D^*B
\]
with \(k\) colors such that \(uv^{-1}\in BN\) whenever \(u,v\) have equal colors. In the final finite quotient take \(B=\{1\}\) and color by \(Q/N\).

For the abelian step put \(C^*=\{1\}\cup C\cup C^{-1}\). We have \(D^*\subseteq C^*S'\) for \(S'=S\cup\{1\}\cup\{cs^{-1}c^{-1}:c\in C,\ s\in S\}\subseteq M\). Write bars for projection modulo \(N\), and choose a surjection \(\chi:\mathbb Z^t\to M/N\) using the images of a finite generating set of \(M\). Such a set exists by the subgroup property above. Write \(T_r=[-r,r]^t\cap\mathbb Z^t\). There is a positive integer \(a\) such that for every \(c\in C^*\) conjugation by \(\bar c\) sends \(\chi(T_r)\) into \(\chi(T_{ar})\) for every integer \(r\geq0\). Indeed, lift the finitely many conjugates for \(T_1\) to a common \(T_a\), using normality of \(M\). Each vector of \(T_r\) is a sum of \(r\) vectors of \(T_1\), by peeling off coordinate signs.

Choose \(r\geq1\) with \(\overline{S'}\subseteq\chi(T_r)\) and take representatives in \(M\) of \(\chi(T_r)\), adding their inverses and \(1\) to form \(B\). Then \(\bar B=\chi(T_r)\). For \(u\in B^{-1}C^*S'B\) choose a representation
\[
\bar u=\chi(v)\bar c,\qquad c\in C^*,\quad v\in T_{(1+2a)r}.
\]
Indeed, moving \(c\) to the right conjugates a product with coordinates in \(T_{2r}\), and the left factor contributes at most \(r\). Color by \(c\) and the coordinatewise integer parts \(\lfloor v_i/r\rfloor\). With a default color outside this set we may take \(k=1+|C^*|\,|T_{1+2a}|\). Equal colors on \(E\) cancel the right factor, and the difference of the two coordinate vectors lies in \(T_r\), proving the claim. Any finite set whose image modulo \(N\) lies in \(\bar E\) inherits such a coloring by choosing a representative in \(E\) for each image.

*Marking points.* Apply the assertion for \(N\) with \(\{1\}\) in place of \(C\), obtaining a number \(d\) independent of \(S\). We will use \(d\) systems of marks. Each system gives some points a color from \(k+1\) colors and a label \(p(x)\in N\). The color, with a blank value for unmarked points, and the label, extended to all points, are locally constant with finite range. A point \(x\) is covered by the system if \(Bx\) contains a mark. For a symmetric set \(F\supseteq B\) require the following rule for \(g\in F\) when \(x,gx\) are marked.
\[
\text{Equal colors or }g\in BN
\quad\Longrightarrow\quad
\text{equal colors and }p(gx)g=p(x).
\]
Our goal is to cover \(Y\) with the \(d\) systems satisfying this rule for \(F=E\). This gives \(d(k+1)\) sets for the step to \(M\). Indeed for each system and color take all \(x\) with some \(bx\), \(b\in B\), marked in that color. Choose one such \(b\) locally constantly and label \(x\) by \(p(bx)b\in M\), using \(b=1\) off the set. These sets are clopen. For \(x,gx\) in the same set with \(g\in D\), the corresponding marked points differ by \(b'gb^{-1}\in E\) since \(B\) is symmetric. The rule gives compatibility for \(D\).

*Adding a clopen set to one system.* Suppose \(F\) is finite symmetric, \(B\subseteq F\) and \(\bar F\subseteq\bar E\). Let \(V\) be clopen with label \(a:Y\to N\) compatible for \(F^{-1}F\), locally constant with range in a finite set \(R\subseteq N\). We show how to cover \(V\) while retaining all previously covered points. The old system must satisfy the rule on a larger finite set \(F'\), determined by \(F,R\) before \(V\) is given.

Choose a representative \(q(\bar g)\) of each coset modulo \(N\). On \(FV\) set
\[
\tau(gx)=q(\bar g)a(x)g^{-1}\qquad(x\in V,\ g\in F)
\]
and put \(\tau=1\) elsewhere. Indeed, if \(gx=hy\) are two such descriptions, compatibility for \(h^{-1}g\) gives \(\bar g=\bar h\) and \(a(x)g^{-1}=a(y)h^{-1}\). Hence \(\tau\) is well defined and locally constant by the finite clopen tests \(g^{-1}z\in V\). Define
\[
\begin{aligned}
T&=\{1\}\cup\{q(\bar g)r g^{-1}:\\
 &\qquad g\in F,\ r\in R\}\subseteq N,\\
F^+&=F\cup(FF^{-1}\cap BN),\\
P&=T^{-1}T,\qquad F'=PF^+P^{-1}.
\end{aligned}
\]
Then \(\tau\) takes values in \(T\), and \(F'\) is symmetric, contains \(F\) and has the same image modulo \(N\) because \(B\subseteq F\).

First transfer marks. At \(x\) look for \(u\in P\) with \(\tau(ux)u=\tau(x)\) and \(ux\) marked. Choose such a \(u\) locally constantly if possible, and otherwise put \(u=1\). Give \(x\) the color of \(ux\), possibly blank, and the label \(p(ux)u\). The rule now holds for \(F^+\). Indeed if the choices at \(x,gx\) are \(u,v\), the old marks are related by \(vgu^{-1}\in F'\), with the same image modulo \(N\) as \(g\). Thus the old rule applies under either condition and gives \(p(vgx)vg=p(ux)u\). Previously marked points stay marked, since \(1\) is a candidate there.

After transfer, whenever \(\tau(hx)h=\tau(x)\), the colors at \(hx,x\) agree, including blanks. In fact any such \(h\) belongs to \(P\). A candidate \(v\) at \(hx\) gives the candidate \(vh\) at \(x\) by the same identity, and conversely. All candidates at \(x\) lead to the same old color since their relative moves belong to \(PP^{-1}\subseteq F'\) and to \(N\).

Now for each still uncovered \(x\in V\) add a mark with label \(a(x)\) and a color missing from \(Fx\), chosen by a fixed function of the color pattern on \(Fx\) after transfer. At most \(k\) colors occur there. If \(u,v\in F\) have the same group color, then \(uv^{-1}\in F^+\cap BN\), so any marks at \(ux,vx\) have the same color by the rule for \(F^+\). All choices are locally constant and have finite range.

To check the rule for \(F\), let \(x\) receive a new mark and \(g\in F\). If \(gx\) was marked after transfer, its color differs from the new one. Also \(g\notin BN\), for otherwise \(\bar g=\bar b\) for some \(b\in B\), and \(\tau(gx)g=\tau(bx)b\) gives the same transferred color at \(gx,bx\), contrary to \(x\) being uncovered. The reverse case follows by symmetry. If both marks are new, compatibility gives \(a(gx)g=a(x)\), since \(1\in F\). For every \(u\in F\),
\[
\tau(ugx)ug=q(\bar u)a(gx)g=q(\bar u)a(x)=\tau(ux)u.
\]
The transferred colors at \(ugx,ux\) agree. Thus both points use the same pattern and receive the same new color. Pairs of old marks already satisfy the rule. This proves the step, and \(1\in B\) ensures coverage of \(V\).

*Choosing the sets before adding marks.* Use the assertion for \(N\) a second time, now with \(E^{-1}E\) in place of \(C\), obtaining a number \(l\) that may depend on \(S\). For every finite \(L\) with \(\bar L\subseteq\overline{E^{-1}E}\) it gives a cover by \(l\) clopen sets such that any \(L\)-step within one of them belongs to \(N\). Indeed \(L\subseteq E^{-1}E A\) for some finite \(A\subseteq N\), by lifting each image to \(E^{-1}E\) and taking the remaining factors for \(A\). Use compatibility for \(E^{-1}E A\).

Start with \(F_0=E\). For \(i=0,\ldots,l-1\), use the first application, with its fixed \(d\), to cover \(Y\) by \(d\) clopen sets with labels compatible for \(F_i^{-1}F_i\cap N\). Take \(R_i\) to be the union of their finite label ranges. Let \(F_{i+1}\) be \(F'\) above for \(F_i,R_i\). Every \(F_i\) has image \(\bar E\). Thus for \(L=\bigcup_{i<l}F_i^{-1}F_i\) we can now take the cover \(W_0,\ldots,W_{l-1}\) from the second application. Intersecting the \(d\) sets at step \(i\) with \(W_i\) gives compatibility for all of \(F_i^{-1}F_i\), since every such step within \(W_i\) belongs to \(N\).

Start with \(d\) empty systems and process all \(i<l\) in decreasing order. Add the \(d\) intersections at \(i\), one to each system. The rule on \(F_{i+1}\) gives the rule on \(F_i\). We retain previous coverage and cover \(W_i\). This gives the desired systems for \(E\). Only \(d(k+1)\) sets are needed in the conclusion, independently of \(l\) and of \(S\). This completes the induction. \(\square\)

**Proposition 23.** Let \(W\) be the union of an increasing sequence of subgroups \(D_1\subseteq D_2\subseteq\cdots\). For every \(n\) let \(N_n\) be a finite normal subgroup of \(D_n\) such that \(D_n/N_n\) is virtually polycyclic and \(N_n\) contains all elements of \(D_n\) that have a fixed point in \(Y\). Then (Q) holds.

In particular (Q) holds for the free actions of all countable locally virtually polycyclic groups, because we can take finitely generated groups \(D_n\) and \(N_n=\{1\}\). This case is contained in [KJ26, Theorem 2.35], and the case \(W=\mathbb Z^d\times L\) with a locally finite group \(L\) in the proof of [KJ26, Theorem 2.43]. We use the method of these proofs. The numbers in Theorem 22 for the groups \(D_n/N_n\) need not be bounded.

**Proof.** Index stages from zero, shifting the given sequence by one. We first construct finite relations on clopen subsets for each \(D_n\), then arrange these in columns. Once a step belongs to the finite test set, each column separating the endpoints at the next stage will require a distinct separating column at the current stage. Reserving one column for the output will force this output to stop separating the points.

*Rows from components.* Let \(p_n:D_n\to Q_n=D_n/N_n\) be the projection. Identify \(Y/N_n\) with the subspace \(Y_n\) of least representatives of the \(N_n\)-orbits in \(Y\), using a clopen basis as in Section 8.1. The selector \(\pi_n:Y\to Y_n\) is continuous by the finite minimum argument. Normality makes \(p_n(g)\pi_n(x)=\pi_n(gx)\) well defined, giving a continuous action of \(Q_n\). If \(gx=ux\) for some \(u\in N_n\), then \(u^{-1}g\) fixes \(x\), so \(p_n(g)=1\). Thus the action is free. The space \(Y_n\) inherits the three topological hypotheses from \(Y\). Fix the number \(b_n\) given by Theorem 22 for this action.

For any finite \(T\subseteq D_n\) we obtain \(b_n\) clopen sets \(V_i\) covering \(Y\), each with an equivalence relation \(R_i\) on \(V_i\). We call such a set and relation a row. They have these properties.

(P1) If \(x,y\in V_i\) and \(y\in Tx\), then \(x\,R_i\,y\).

(P2) There is a finite \(M_i\subseteq D_n\) with \(R_i[x]\subseteq M_ix\) for every \(x\in V_i\).

(P3) For every \(g\in D_n\) the set of \(x\in V_i\) with \(gx\in V_i\) and \(x\,R_i\,gx\) is clopen in \(Y\).

Indeed take the cover of \(Y_n\) given by Theorem 22 for \(S=\{1\}\cup p_n(T)\cup p_n(T)^{-1}\). In any one of its sets \(V\), compute the group elements reaching the \(S\)-component of \(z\) as follows. Start with \(\{1\}\) if \(z\in V\) and with the empty set otherwise. At each step keep the elements already found and add \(su\) whenever \(u\) has been found, \(s\in S\) and \(suz\in V\). Every finite step gives a locally constant finite set of elements. If \(c\) bounds component sizes, at most \(c\) elements can occur by freeness. Thus by step \(c\) the set has stabilized, since a step with no increase ends the search. Induction along paths now shows that it gives all points of the component. In particular the test for \(z,qz\) to be in the same component is clopen for every \(q\), since by freeness it tests membership of \(q\) in this set.

Pull back the sets and these component relations by \(\pi_n\). This gives (P1) and (P3). For (P2) lift the finitely many words of length at most \(c\) in \(S\) through \(p_n\) and multiply the resulting set on the left by \(N_n\), accounting for the fibers of \(\pi_n\).

*The construction.* Exhaust \(W\) by increasing finite sets \(I_n\subseteq D_n\), for instance by intersecting \(D_n\) with initial segments of an enumeration. At stage \(n\) we use \(b_n\) rows, numbered \(1,\ldots,b_n\), and columns numbered \(0,\ldots,l\), where \(l=b_{n+1}\). Column zero gives the output. For \(n>0\) assign to row \(i\) column \(i\) of the previous stage. Choose \(A=A_n\subseteq D_n\) finite symmetric containing \(\{1\}\cup I_n\) and, if \(n>0\), also \(A_{n-1}\) and all displacement sets from (P2) in the assigned columns. This is possible since \(D_{n-1}\subseteq D_n\).

Put \(P=A^{2l+1}\), with \(A^j\) denoting products of \(j\) elements and \(A^0=\{1\}\). Use the rows above for \(T=PAP^{-1}\). Enlarge \(V_i\) to \(PV_i\) and relate \(x,y\) there if \(ux\,R_i\,vy\) for some \(u,v\in P\). All choices of \(ux\) in \(V_i\) for a given \(x\) are equivalent by (P1), since \(1\in A\). Thus we have an equivalence relation. It satisfies (P1) with \(A\) in place of \(T\), since \(x,gx\) have centers differing by \(vgu^{-1}\in T\) for \(g\in A\). Its displacement set is \(P^{-1}M_iP\). For \(g\in D_n\) its edge test is a finite disjunction of the original tests at \(ux\) with steps \(vgu^{-1}\). Thus (P2) and (P3) hold too.

For column \(j\), start with \(A^{2j}V_i\). If \(n>0\), add every class in any row of the assigned previous column meeting this set. Call the resulting set \(U^n_{ij}\). This is clopen, since whether a class meets a clopen set can be tested by the finitely many moves in (P2) using (P3). Since the moves lie in \(A\),
\[
A^{2j}V_i\subseteq U^n_{ij}\subseteq A^{2j+1}V_i\subseteq PV_i.
\tag{18}
\]
Restrict the enlarged relation to \(U^n_{ij}\). The resulting rows have (P1) for \(A_n\) and retain (P2) and (P3). Every column covers \(Y\) since the \(V_i\) do.

*Separation.* Say that a column separates \(x,y\) if one of its sets contains exactly one of them. Let \(y=gx\), \(g\in I_k\), and \(n\geq k\). At stage \(n\) each row witnesses separation in at most one column. Indeed if \(U^n_{ij}\) contains either point, (18) puts both points in \(A^{2j+2}V_i\), hence in every later column of that row.

For \(n>k\), if row \(i\) witnesses separation, column \(i\) of the previous stage separated the points. Otherwise in every set of that column containing either point they both occur and are equivalent by (P1), since \(g\in A_{n-1}\). The column covers \(Y\), so adding its classes to any \(A^{2j}V_i\) gives a set containing both points or neither. This contradicts separation.

Choose a witnessing row for each separating column. The rows are distinct, so this gives an injection into the separating **nonzero** columns of the previous stage. The number of separating columns is therefore nonincreasing from stage \(k\) on and drops strictly after any separation in column zero. Once the number reaches its minimum, column zero never separates the two points again.

*The relations.* Put \(x\,F_n\,y\) if \(x,y\) belong to exactly the same sets of column zero and are equivalent in each of those sets. This is an equivalence relation. Since column zero covers \(Y\), we can take \(J_n\) to be the union of its displacement sets. The tests for \(g\in J_n\) are clopen by (P3). For \(y=gx\) as above, column zero eventually does not separate \(x,y\), so (P1) gives \(x\,F_n\,y\) for all large \(n\). \(\square\)

For the groups \(D_n/N_n\) the proof needs only the conclusion of Theorem 22 for their free actions. We spell out a further case of that estimate for use in Section 11.

*The binary lamplighter group.* Let \(Q=C_2\wr\mathbb Z\) and let \(M\) be its lamp subgroup. The conclusion of Theorem 22 holds for \(Q\) (compare [CJMST23, Theorem 10.7]). As in Section 9.6, write an element as a finite lamp configuration and a shift. In a product the first shift translates the second configuration before the configurations are added. We verify the coloring in the proof of Theorem 22 for the step from the trivial subgroup to \(M\).

Given a finite \(C\subset Q\), bound its absolute shifts by \(d\). Given finite \(S\subset M\), choose \(r\ge0\) so all lamps in \(C\cup S\) lie in \([-r,r]\). Take \(B\) to consist of the pure changes supported on that interval. It is finite, symmetric and contains the identity. Every element of \(B^{-1}CSB\) has shift in \([-d,d]\) and lamps supported on \([-r-d,r+d]\). Indeed only the element of \(C\) shifts the following two changes. Record the shift and the two strings of lamps at
\[
 r+j,\quad -r+j\qquad(-d\le j\le d).
\]
Allow one extra color for elements outside the specified bounds. The number of colors depends only on \(d\). Equal records for \(u,v\) give \(uv^{-1}\in B\), since the shifts cancel and the configurations agree off \([-r,r]\). This works for every \(C,S\), hence also for the enlarged sets \(C^*,S'\) used to include inverse steps. The construction of Theorem 22 now gives the required covers at \(M\).

For the step from \(M\) to \(Q\) use the abelian step, since \(Q/M\cong\mathbb Z\) and \(Q\) is finitely generated. For the latter assertion apply the shift and flip description in Section 9.6 to the translation action of \(\mathbb Z\) on itself with every open set equal to the whole space. Conjugating one flip by powers of the shift produces all the single flips. This finishes the estimate.

**Corollary 24.** If (Q) holds for the action of \(W\) on \(Y\), then there are bounded continuous maps of \(Y\) into itself that satisfy (16) for its orbit relation. So this relation has a continuous embedding into \(E_0\).

**Proof.** Let \(Y\subseteq2^{\mathbb N}\), and let \(s_n(y)\) be the least point of \(F_n[y]\). The set of all \(g\in J_n\) with \((y,gy)\in F_n\) is a locally constant function of \(y\). So \(s_n\) is continuous, and it is bounded. If \(x\) and \(y\) belong to one orbit, then \(F_n[x]=F_n[y]\) and \(s_n(x)=s_n(y)\) for all large \(n\). So Lemma 21 applies. \(\square\)

### 8.3. Points with a given stabilizer

We now prove Theorem F. In case (a) let \(P=G\) be a countable locally virtually polycyclic group and \(L=\{1\}\). In the cases (b) and (c) let first \(G=P\times L\), where \(L\) is countable and locally finite and \(P\) is virtually polycyclic in case (b) and countable and abelian in case (c). Groups that contain \(P\times L\) with finite index are treated at the end of Section 8.4. The group acts continuously on the zero-dimensional second countable Hausdorff space \(X\), which we regard as a subspace of \(2^{\mathbb N}\). For \(x\in X\) let \(P_x\) be the group of all \(p\in P\) with \(px=x\). Let \(\mathcal S\) be the set that consists of all groups \(P_x\), \(x\in X\), and of the trivial group. It is countable, in the cases (a) and (c) by assumption and in case (b) because \(P\) has only countably many subgroups. For \(g=(p,l)\) we have
\[
P_{gx}=pP_xp^{-1},
\tag{19}
\]
because \(L\) commutes with \(P\). So \(\mathcal S\) is closed under conjugation. For \(H\in\mathcal S\) let \(Y_H=\{x:P_x=H\}\), and let \(N(H)\) be the normalizer of \(H\) in \(P\). If \(x\) and \((p,l)x\) belong to \(Y_H\), then \(p\in N(H)\). So the group \((N(H)/H)\times L\) acts on \(Y_H\), its orbits are the intersections of the orbits of \(G\) with \(Y_H\), and \(N(H)/H\) acts freely. Number the groups of \(\mathcal S\) injectively by natural numbers \(r(K)\). For each \(K\), the set \(\{x:K\leq P_x\}\) is closed as an intersection of fixed-point sets.

**Lemma 25.** For every \(H\in\mathcal S\) there are bounded continuous maps \(s^H_0,s^H_1,\ldots\) of \(X\) into itself that move points by elements of \(N(H)\times L\), such that

(a) if \(x,y\in Y_H\) belong to the same orbit, then \(s^H_m(x)=s^H_m(y)\) for all large \(m\),

(b) if \(P_x\) is strictly larger than \(H\), then \(s^H_m(x)\) is constant for all large \(m\), and this eventual value belongs to \(\Delta x\) for a finite set \(\Delta\subseteq N(H)\times L\) that depends only on \(H\) and \(P_x\).

**Proof.** If \(Y_H\) is empty, the identity maps suffice. Otherwise we choose a subgroup \(B\) of finite index in \(N(H)/H\) so that the action of \(B\times L\) on \(Y_H\) satisfies (Q).

In Theorem F(a) take \(B=N(H)/H\). This group is locally virtually polycyclic, since the generators of each finitely generated subgroup lift to a finite set in \(N(H)\). In Theorem F(b) choose a torsion-free subgroup \(B\) of finite index in the virtually polycyclic group \(N(H)/H\), as in Section 8.2. In Theorem F(c) take \(B=N(H)/H\), which is countable abelian.

Exhaust \(B\) and \(L\) by increasing finitely generated subgroups \(B_n,L_n\), using initial segments of enumerations. Each \(L_n\) is finite. Put \(B'_n=\{1\}\) in cases (a) and (b), and take \(B'_n\) to be the torsion subgroup of \(B_n\) in case (c). In (c) the group \(B_n\) is polycyclic by adjoining its generators successively. Hence \(B'_n\) is finitely generated and thus finite, since its generators commute and have finite orders.

Use Proposition 23 for \(D_n=B_n\times L_n\) with the map onto \(B_n/B'_n\) given by the first coordinate. Its kernel \(N_n=B'_n\times L_n\) is finite and its target virtually polycyclic in all three cases. If \((b,l)\in D_n\) fixes a point of \(Y_H\), then \(b^k\) fixes that point for \(k\) the order of \(l\). Thus \(b^k=1\) by freeness of the first factor. In (a) we have \(k=1\), in (b) the group \(B\) is torsion-free, and in (c) we have included all torsion elements. Therefore \((b,l)\in N_n\) as required.

*The finite classes.* Let \(F_n,J_n\) witness (Q) on \(Y_H\), starting at \(n=0\). Fix lifts to \(N(H)\times L\) of the elements of \(B\times L\), and write \(J'_n\) for the lifts of \(J_n\). For \(x\in Y_H\) put \(T_n(x)=\{g\in J'_n:(x,gx)\in F_n\}\). Then \(T_n(x)x=F_n[x]\), a finite set containing \(x\), and \(T_n\) is locally constant on \(Y_H\).

*Extension.* For level \(n\) take the open neighborhood
\[
O_n=X\setminus\bigcup_{\substack{K\in\mathcal S,\ H<K\\r(K)<n}}\{x:K\leq P_x\}
\]
of \(Y_H\). Fix a countable clopen basis of \(X\). Among the first \(m\) basis members use those contained in \(O_n\) that meet \(Y_H\) and on whose intersection with \(Y_H\) the set \(T_n\) is constant. At each \(x\in X\) assign this value from the first such member containing \(x\), leaving the assignment empty if none qualifies. The assignment is locally constant and, once nonempty, never changes as \(m\) increases. On \(Y_H\) it is correct whenever nonempty, and it eventually becomes nonempty at each point by local constancy on the subspace.

*The maps.* At time \(m\) allow \(n<m\) at \(x\) if the level \(n\) assignment at \(x\) is nonempty and every destination of its moves has a nonempty level \(n\) assignment too. Use the assigned set of moves at the largest allowed level for \(L_m(x)\), taking \(L_m(x)=\{1\}\) if no level is allowed. These are clopen tests, making \(L_m\) locally constant. Let \(R\subseteq N(H)\) lift representatives of the right cosets of \(B\) in \(N(H)/H\), one for each coset. Identifying \(a\in R\) with \((a,1)\), form
\[
T_m^*(x)=\bigcup_{a\in R} L_m(ax)a,\qquad
s^H_m(x)=\min\bigl(T_m^*(x)x\bigr) .
\]
The moves belong to the fixed finite set \((\{1\}\cup\bigcup_{n<m}J'_n)R\subseteq N(H)\times L\), and continuity follows from Section 8.1.

*Agreement on an orbit, Lemma 25(a).* First let \(x,y\in Y_H\) belong to the same orbit of \(B\times L\). Choose \(n_0\) with \(F_n[x]=F_n[y]\) for all \(n\geq n_0\). On \(Y_H\), the condition for allowing \(n<m\) says exactly that every point of the class has received an assignment, since the class includes the starting point. For \(n\geq n_0\) the test therefore gives the same answer at \(x,y\). For large \(m\) level \(n_0\) is allowed, since the class is finite. Thus the highest allowed levels agree and \(L_m(x)x=L_m(y)y\). Now if \(y=(p,l)x\in Y_H\) with \(x\in Y_H\), then \(p\in N(H)\). Right multiplication by the coset of \(p\) modulo \(H\) permutes the right cosets of \(B\). So for every \(a\in R\) some \(a'\in R\) gives \(ay,a'x\) in one \(B\times L\)-orbit, and conversely. We obtain \(T_m^*(x)x=T_m^*(y)y\) for all large \(m\), hence equality of the minima.

*Stabilization, Lemma 25(b).* Suppose \(P_x=K>H\). For \(n>r(K)\) the point \(x\) lies outside \(O_n\). Of the remaining finitely many levels each stays allowed once allowed, with its assigned set unchanged. Thus \(L_m(x)\) stabilizes, also if no level is ever allowed. For each \(a\in R\) we have \(P_{ax}=aKa^{-1}>H\). Applying the same argument there, we see that \(T_m^*(x)\) stabilizes inside
\[
\Delta(H,K)=\bigcup_{a\in R}
\left(\{1\}\cup\bigcup_{n\leq r(aKa^{-1})}J'_n\right)a .
\]
Its eventual minimum at \(x\) therefore has the required form. \(\square\)

### 8.4. Passing from one stabilizer to another

If \(x,y\) belong to the same orbit, then \(P_x,P_y\) are conjugate but can differ. For each \(K\in\mathcal S\) let \(c(K)\) be a representative fixed once for its conjugacy class. We call the representatives **states**. The trivial group is a state. Write \(g\cdot K=pKp^{-1}\) for \(g=(p,l)\in G\), choose \(a_K\in G\) with \(a_K\cdot K=c(K)\), and put \(J(K,W)=a_K\cdot W\). In all three cases \(P\) is locally virtually polycyclic.

**Lemma 26.** If \(H\leq P\), \(t\in P\) and \(H\leq tHt^{-1}\), then \(H=tHt^{-1}\).

**Proof.** Otherwise take \(v\in tHt^{-1}\setminus H\) and let \(D\) be generated by \(v,t\). The subgroups \(t^iHt^{-i}\cap D\), \(i\geq0\), form an increasing sequence in the virtually polycyclic group \(D\). It becomes stationary by Section 8.2. But \(t^i v t^{-i}\) belongs to term \(i+1\) and not to term \(i\), a contradiction. \(\square\)

Write \(H\prec K\) if a conjugate of \(H\) is strictly contained in \(K\). This is transitive by composition of conjugations and irreflexive by Lemma 26. In particular \(H<K\) implies \(H\prec c(K)\).

Consider a state \(H\) and a point \(x\) with \(H\leq Z=P_x\). If \(H=Z\) we stop. Otherwise let \(z\) be the eventual value of \(s_m^H(x)\). By Lemma 25(b) and (19), \(W=P_z\) is strictly larger than \(H\) and belongs to the finite set
\[
D(H,Z)=\{g\cdot Z:g\in\Delta(H,Z)\}.
\]
We may define \(D(H,Z)\) by this formula for any \(H,Z\in\mathcal S\), using the expression for \(\Delta(H,Z)\) at the end of Lemma 25, or \(\Delta(H,Z)=\{1\}\) when \(Y_H\) is empty. For any \(H<K\leq W\) we can proceed to state \(c(K)\) and point \(a_Kz\), whose stabilizer \(J(K,W)\) contains \(c(K)\). If \(K=W\) we reach equality and stop.

We need a choice that can be approximated by finite clopen tests and that prevents infinite paths. Give each \(H\) a finite priority set \(P(H)\subseteq\mathcal S\). Among the candidates \(H<K\leq W\), choose the greatest under inclusion of those in \(P(H)\) if such a greatest one exists. Otherwise choose the candidate with the least number \(r(K)\) among **all** candidates. In particular \(W\) is chosen if \(W\in P(H)\), and in every case \(K\in P(H)\) or \(r(K)\leq r(W)\).

**Lemma 27.** There are finite priority sets for which this rule stops after finitely many steps. More precisely, there are no infinite sequences \(H_i,Z_i\in\mathcal S\) with the \(H_i\) pairwise distinct admitting choices \(W_i,K_i\in\mathcal S\) at every step with
\[
\begin{aligned}
&W_i\in D(H_i,Z_i)\setminus P(H_i),\\
&Z_{i+1}=J(K_i,W_i),\\
&K_i\in P(H_i)\ \text{or}\ r(K_i)\leq r(W_i).
\end{aligned}
\]

**Proof.** An infinite path would give such a sequence. The states strictly increase for \(\prec\), and \(W_i\in P(H_i)\) would force equality at the next step.

Put \(\mathcal S_n=\{K\in\mathcal S:r(K)<n\}\). We build increasing finite sets \(U_n\), starting with \(U_0=\varnothing\), and take \(P(H)=U_{r(H)+1}\). To construct \(U_{n+1}\) from \(U_n\), start with \(T_0=\mathcal S_{n+1}\). Perform \(n\) rounds. In round \(j+1\) retain \(T_j\) and add
\[
\begin{aligned}
&J(K,W)\quad\text{for } H\in\mathcal S_n,\ Z\in T_j,\\
&W\in D(H,Z),\\
&K\in U_n\cup\mathcal S_{r(W)+1}.
\end{aligned}
\]
This gives \(T_{j+1}\). Finally set
\[
U_{n+1}=U_n\cup\bigcup_{H\in\mathcal S_{n+1},\ Z\in T_n}D(H,Z).
\]
All sets used at each stage are finite.

Suppose the sequence in the statement exists. Let \(j\) be the first index with \(r(H_j)\geq r(Z_0)\). Such an index exists since the states are distinct. Put \(n=r(H_j)\). All earlier states belong to \(\mathcal S_n\), so \(j\leq n\) and their priority sets are contained in \(U_n\). In the construction of \(U_{n+1}\) we have \(Z_0\in T_0\), and each of the first \(j\) rounds includes \(Z_{i+1}\) in \(T_{i+1}\) once \(Z_i\in T_i\). Thus \(Z_j\in T_n\), giving \(W_j\in U_{n+1}=P(H_j)\), a contradiction. \(\square\)

**Proof of Theorem F.** Use the priority sets of Lemma 27. To test \(K\leq P_z\) at time \(m\), take the first \(m\) clopen basis members. Require each of those containing \(z\) to meet the closed set \(\{y:K\leq P_y\}\). This is a clopen condition on \(z\). For fixed \(K,z\) it is correct for all sufficiently large \(m\), since if \(K\not\leq P_z\) a basis neighborhood of \(z\) misses that closed set.

*The finite rule.* For any state \(H\) and \(x\in X\), put \(z=s_m^H(x)\). Take as candidates all \(K\in\mathcal S_m\) with \(H<K\) that pass the test at \(z\). If the set is empty, put \(f_m^H(x)=z\). Otherwise choose \(K\) from this finite set by the same priority rule. After making this choice we test whether \(c(K)\in\mathcal S_m\). If it is absent put \(f_m^H(x)=z\). If it is present put
\[
f^H_m(x)=f^{c(K)}_m(a_Kz).
\]
The number of \(J\in\mathcal S_m\) with \(H\prec J\) decreases strictly at a recursive call. Indeed the new successors are old successors by transitivity, and \(c(K)\) itself is lost. Thus the rule is defined even when \(H\not\leq P_x\). By induction on that number it is continuous and bounded. The choice at \(z\) is locally constant with finitely many possibilities, and on each branch we compose continuous bounded maps. A finite union of products of the displacement sets bounds the resulting moves. Also \(f_m^H(x)\) depends on \(x\) only through \(s_m^H(x)\).

*Agreement with the eventual choices.* If \(H<P_x\), let \(z\) be the eventual value in Lemma 25(b) and \(W=P_z\). The finite choice at \(z\) eventually gives the \(K\) of the rule in Lemma 27. Indeed membership among the candidates becomes correct simultaneously on the finite set \(P(H)\cup\mathcal S_{r(W)+1}\). This determines whether there is a greatest priority candidate, and which one. If there is none, \(W\) is itself a candidate, so no group numbered above \(r(W)\) can win. Eventually \(c(K)\) too belongs to \(\mathcal S_m\). Consequently \(f_m^H(x)=f_m^{c(K)}(a_Kz)\) for all large \(m\).

For every state \(H\leq P_x\) we claim there is a point \(x'\) in the orbit of \(x\) with \(H'=P_{x'}\) a state and \(f_m^H(x)=f_m^{H'}(x')\) for all large \(m\). A counterexample must have \(H<P_x\). By the preceding equality the next pair \(c(K),a_Kz\) would again be a counterexample, since eventual equalities compose. Thus \(K\neq W\), and iteration would give the infinite sequence excluded by Lemma 27. Starting at the trivial state we obtain
\[
f^{\{1\}}_m(x)=f^{H'}_m(x')\qquad\text{for all large }m,\qquad H'=c(P_x).
\tag{20}
\]

For \(y\) in the orbit of \(x\), (19) gives \(c(P_y)=c(P_x)\). The points \(x',y'\) obtained in (20) belong to \(Y_{H'}\) and to one orbit. By Lemma 25(a) their \(s_m^{H'}\) values agree for large \(m\), so their \(f_m^{H'}\) values agree too, even if the finite rule continues past \(H'\). By (20) the maps \(f^{\{1\}}_m\) satisfy (16). Lemma 21 gives the embedding.

*Subgroups of finite index.* Let now \(G\) contain \(P\times L\) with finite index. Then \(G\) is countable, being a finite union of cosets of a countable group. The maps above satisfy (16) for the orbit relation of \(P\times L\). By the end of Section 8.1 there are also such maps for the orbit relation of \(G\), and Lemma 21 gives the embedding. \(\square\)

### 8.5. Countably many stabilizers

**Lemma 28.** Let a countable group \(G\) act minimally on a compact metrizable space \(X\), and suppose that only countably many subgroups occur as stabilizers of points. Then \(\mu(\partial\,\mathrm{Fix}(g))=0\) for all \(g\in G\) and all invariant probabilities \(\mu\).

**Proof.** Let \(G_x\) denote the stabilizer of \(x\), and let \(Y_H=\{x:G_x=H\}\). This set is Borel by countability of \(G\), since it prescribes membership or nonmembership in each closed fixed-point set. For an invariant probability \(\mu\), all conjugates of \(H\) give strata of equal measure, since \(gY_H=Y_{gHg^{-1}}\). If there are infinitely many conjugates these disjoint sets must have measure zero.

Suppose \(H\) has finitely many conjugates. The common fixed set \(\mathrm{Fix}(K)\) of each conjugate \(K\) is closed, so the complement of its boundary is dense open. The intersection of these finitely many complements is dense open. For \(x\in\mathrm{Fix}(H)\), minimality gives \(g\) carrying \(x\) into that intersection. Then \(gx\) lies in the interior of \(\mathrm{Fix}(gHg^{-1})\), so \(x\) lies in the interior of \(\mathrm{Fix}(H)\). Thus \(\mathrm{Fix}(H)\) is open. If \(x\in Y_H\) belongs to the boundary of \(\mathrm{Fix}(u)\), then \(u\in H\) by closedness and \(\mathrm{Fix}(H)\subseteq\mathrm{Fix}(u)\), a contradiction. The boundary therefore lies in the countable union of the null strata above. \(\square\)

**Proof of Theorem G(a).** We recall why locally virtually polycyclic groups are amenable. For each finite \(T\) containing \(1\) and each \(\varepsilon>0\) we need a finite nonempty \(F\) with \(|TF|<(1+\varepsilon)|F|\). This can be done in the subgroup generated by \(T\). For finite groups take the whole group. In an infinite cyclic group with generator \(g\), if the powers in \(T\) have exponents bounded by \(b\) in absolute value, take the powers with exponents in \([-n,n]\) for \(n>2b/\varepsilon\). Multiplication by \(T\) adds at most \(2b\) powers.

To pass from an amenable subgroup \(H\) to its overgroup, suppose either that \(H\) has finite index or that \(H\) is normal with amenable quotient. In the space of left cosets choose a nonempty finite set \(A\) with \(TA\subseteq B\) and \(|B|<(1+\varepsilon)|A|\), taking all cosets in the finite-index case and \(B=TA\) in the quotient case. Choose representatives \(u_a\) and put
\[
D=\{1\}\cup\{u_{ta}^{-1}tu_a:t\in T,\ a\in A\}\subseteq H.
\]
Take a nonempty finite \(R\subseteq H\) with \(|DR|<(1+\delta)|R|\), where \(\delta=((1+\varepsilon)|A|-|B|)/|B|>0\). For \(F=\bigcup_{a\in A}u_a R\) we have \(|F|=|A||R|\) by disjointness and \(TF\subseteq\bigcup_{b\in B}u_b DR\). Thus \(|TF|\leq|B||DR|<(1+\varepsilon)|F|\). Applying this up a polycyclic series and then at finite index proves the assertion.

By Lemma 28 the action satisfies (B), and by Theorem F(a) its orbit relation has a continuous embedding into \(E_0\). Theorem E gives the homeomorphism.

For the first special case, a virtually polycyclic group has only countably many subgroups by Section 8.2. For the second, suppose \(G\) is countable and virtually abelian. Every finitely generated subgroup has an abelian subgroup of finite index which is finitely generated by Schreier's lemma and hence polycyclic. Thus \(G\) is locally virtually polycyclic.

Take an abelian normal subgroup \(A\) of finite index by intersecting the conjugates of a given abelian subgroup of finite index. Write \(H_x=A\cap G_x\). The group \(H_x\) has finitely many conjugates, since \(A\) centralizes it. The union of their common fixed sets is closed and contains the orbit of \(x\), hence is all of \(X\). Each conjugate lies in \(A\), so for every \(y\) some conjugate of \(H_x\) is contained in \(H_y\). Reversing \(x,y\) gives a conjugate of \(H_y\) contained in \(H_x\). Composing the two inclusions gives a conjugate of \(H_x\) inside itself, so Lemma 26 forces both inclusions to be equalities. Thus only finitely many groups \(H_y\) occur. Each \(G_y\) is generated by \(H_y\) and finitely many coset representatives since \([G_y:H_y]\leq[G:A]\). There are only countably many choices. \(\square\)

## 9. Removing the condition on fixed points

### 9.1. Division by finite normal subgroups

In this section we replace condition (B) by a condition that allows large boundaries of fixed-point sets for elements of finite order. Let a countable amenable group \(G\) act minimally on a Cantor space \(X\subseteq2^{\mathbb N}\), and let \(E\) be the orbit relation. We assume

* (N) \(G\) is the union of an increasing sequence of subgroups \(D_1\subseteq D_2\subseteq\cdots\), and every \(D_n\) has a finite normal subgroup \(N_n\) with \(N_n\subseteq N_{n+1}\) such that
\[
\nu(\{x\in X:gx\in N_nx\})=0
\]
for all \(g\in D_n\setminus N_n\) and all probabilities \(\nu\) that are invariant under \(D_n\).

For example, (N) holds if \(N_n\) contains every element of \(D_n\) with a fixed point. Indeed, \(gx=ux\) for \(u\in N_n\) would put \(u^{-1}g\) and hence \(g\) in \(N_n\). For locally finite groups take \(D_n=N_n\) generated by the first \(n\) terms of an enumeration. For free actions take \(D_n=G\) and \(N_n=\{1\}\).

*The quotient.* Write \(Q_n=D_n/N_n\). Identify \(X_n=X/N_n\) with the set of least representatives of the \(N_n\)-orbits in lexicographic order. As in Section 8.2, the least point of a fixed finite list of continuous translates varies continuously. For each prefix length take the least of the finitely many prefixes, each locally constant. Hence the projection \(\pi_n:X\to X_n\) is continuous, and \(X_n\) is compact, metrizable and zero-dimensional. The inclusion \(s_n:X_n\to X\) is a continuous section. The action of \(q=gN_n\) takes \(v\) to \(\pi_n(gs_n(v))\), independently of the lift and representative by normality.

Let \(\lambda\) be a \(Q_n\)-invariant probability. The probability
\[
\nu=\frac{1}{|N_n|}\sum_{u\in N_n}(u s_n)_*\lambda
\]
projects to \(\lambda\). It is invariant under \(D_n\). Indeed, for fixed \(v\) write \(gs_n(v)=a s_n(qv)\) with \(a\in N_n\). In the sum over that fiber, \(g\) replaces \(u\) by \(gug^{-1}a\), a permutation of \(N_n\). Now use invariance of \(\lambda\) under \(q\). This allows repeated points in a fiber. The preimage of \(\mathrm{Fix}(q)\) is precisely \(\{x:gx\in N_nx\}\). Thus (N) gives null fixed sets for all \(q\ne1\) and every invariant probability on \(X_n\).

*The group of the quotient.* We recall why any homomorphic image \(Q\) of a subgroup \(D\) of an amenable group \(G\) is amenable. Write \(\rho:D\to Q\) for the surjection. If the Følner criterion fails in \(Q\), some finite set expands every finite set by a factor at least \(1+\varepsilon\) for some \(\varepsilon>0\). Taking a power gives a finite set \(A\) with \(|AS|\geq2|S|\) for every finite \(S\subseteq Q\). Assign to both copies of \(v\in Q\) the finite set of choices \(Av\). Any finite collection of copies with projection \(S\) has at most \(2|S|\) members and union of choices \(AS\). Hall's theorem for finite sets of choices gives distinct representatives \(a(b,v)v\), where \(b=0,1\) and \(a(b,v)\in A\).

For \(i=(b,a)\) put \(B_i=\{v:a(b,v)=a\}\) and \(a_i=a\). Each \(v\) lies in two sets with different indices, and if \(v\in B_i\), \(w\in B_j\) and \(a_iv=a_jw\), then \(i=j\).

Choose representatives \(t\) of the cosets \(Dt\) and set \(f(dt)=d\). Thus \(f(ux)=uf(x)\) for \(u\in D\). Choose a lift \(u_i\) in \(D\) of each \(a_i\), and let \(T\) consist of these lifts and \(1\). Take a nonempty finite \(F\subseteq G\) with \(|TF|<2|F|\) by amenability. For each \(x\in F\) choose distinct indices \(i(0,x),i(1,x)\) of two sets containing \(\rho f(x)\). Send \((b,x)\in\{0,1\}\times F\) to \(u_{i(b,x)}x\). Applying \(\rho f\) to equal outputs forces equality of the indices. Thus the lifts agree, giving the same \(x\) by cancellation and then the same \(b\). This injection into \(TF\) is impossible. In particular every \(Q_n\) is countable and amenable.

### 9.2. Towers with almost invariant classes

**Lemma 29.** Let a countable amenable group \(Q\) act continuously on a compact metrizable zero-dimensional space \(V\) such that \(\nu(\mathrm{Fix}(q))=0\) for all \(q\neq1\) and all invariant probabilities \(\nu\). Let \(K\subseteq Q\) be finite and \(\delta>0\). There is a \(Q\)-tower relation \(\bar F\) on \(V\) such that
\[
|\{v\in S:kv\notin S\}|\leq\delta|S|\qquad\text{for every class }S\text{ of }\bar F\text{ and every }k\in K .
\tag{21}
\]

For free actions this is the theorem that they are almost finite in the sense of Matui and Kerr [Ker20, Theorem 10.2]. It was proved for elementary amenable groups in [KN25] and for all amenable groups in [GL26, Corollary 7.1].

**Proof.** The empty space has the diagonal relation. Otherwise choose an integer \(n>1/\delta\). We shall obtain (21) with \(1/n\) in place of \(\delta\). If \(Q\) is finite, the invariant uniform probability on each orbit rules out every nontrivial stabilizer. The whole orbit relation is a \(Q\)-tower relation. It is a finite union of closed graphs, and each point has a neighborhood disjoint from all its nonidentity translates. No point of any class is lost.

*From counts to measures.* We use the following observation here and in Proposition 31. Let \(R\) be a closed equivalence relation whose pairs are covered by the graphs of finitely many group elements. If a probability \(\nu\) is invariant under Borel partial injections in \(R\), comparisons of counts in every class give the same comparisons of measures. We use two forms of this observation, for Borel sets \(A,B\) and a nonnegative integer \(l\). If \(|S\cap A|\leq l|S\cap B|\) in every class \(S\), then \(\nu(A)\leq l\nu(B)\). If \(l|S\cap A|\leq |S|\) in every class, then \(l\nu(A)\leq 1\).

Order the group elements and assign each pair to the first one giving it. This partitions \(R\) into graphs of Borel partial injections. Indeed the test for belonging to \(R\) is closed and the test for unequal images under two elements is open. The class size is the number of domains containing the point, so \(V_h=\{x:|R[x]|=h\}\) is Borel. Restrict the graphs to sources in \(A\cap V_h\). The sum of the measures of their domains equals that of their ranges. Each such source occurs \(h\) times, and each \(x\in V_h\) occurs as a target once for each member of \(R[x]\cap A\). No other target occurs. Hence
\[
h\nu(A\cap V_h)=\int_{V_h}|R[x]\cap A|\,d\nu(x).
\]
Apply the identity also to \(B\) in the first case and to the whole space in the second. Compare the integrands, cancel \(h>0\) and sum over \(h\).

For a \(Q\)-tower relation finitely many elements suffice. Around any related pair choose a local group move and a partial transversal about its target. Restrict the source neighborhood so that the move lands in this transversal. It then gives every related pair in the product of the two neighborhoods. The graph of the relation is compact, so finitely many choices cover it. Every \(Q\)-invariant probability is invariant under its Borel partial injections by partitioning into group moves as in Section 6.

*Finding a clopen error set.* Let \(Q\) be infinite and set
\[
r=2n,\qquad \varepsilon=\frac{1}{(1+2r)r}.
\]
Enlarge \(K\) by adjoining a set of \(r\) distinct elements of \(Q\), obtaining \(J\). The hypothesis implies (B) since fixed sets are closed and the identity has empty fixed-set boundary. By Lemma 17 there is a \(Q\)-tower relation \(\bar F_1\) capturing \(J\) except on a set of measure less than \(\varepsilon\) for every invariant probability. At a point with trivial stabilizer where \(J\) is captured, every local group move realizing \(v\mapsto jv\) must be \(j\) itself. Thus all of \(J\) is still captured nearby, and the \(r\) images stay distinct.

The complement of the interior of the set where \(K\) is captured and the class size is at least \(r\) is closed. It has measure less than \(\varepsilon\) for every invariant probability, since the nonfree points lie in a countable union of null fixed sets. For each such probability, regularity and zero-dimensionality give a clopen neighborhood of this closed set still of measure less than \(\varepsilon\). The inequality persists on an open neighborhood of the probability in the weak topology. Invariance is closed under weak limits because the action is continuous. By compactness of the invariant probabilities we can intersect finitely many of these clopen sets to obtain a single \(C\) with \(\nu(C)<\varepsilon\) for every invariant \(\nu\).

*Making room in the good classes.* Call a class \(S\) of \(\bar F_1\) good if \(r|S\cap C|\leq |S|\), and let \(A\) be the union of the other classes. Assign a different label to each piece of a finite clopen partition by partial transversals. The labels distinguish points in each class. The set of labels in the class of \(x\), and the subset coming from \(C\), are locally constant in \(x\). Indeed finitely many ambient tower charts cover all pairs by Section 4.3, and the label and membership in \(C\) of each image are locally constant. Thus \(A\) is clopen. For every set of \(h\) labels choose \(\lfloor h/r\rfloor\) of them. Use these choices in the good classes only to obtain a clopen set \(B\) disjoint from \(A\).

Each good class contains a point outside \(C\), since \(r>1\), and so has size \(h\geq r\). Thus \(r\lfloor h/r\rfloor\leq h\leq 2r\lfloor h/r\rfloor\). The count comparison gives
\[
\nu(A)\leq r\nu(C),\qquad \nu(V\setminus A)\leq 2r\nu(B).
\]
If \(\nu(B)\leq\nu(A)\), then \(1\leq(1+2r)r\nu(C)<1\). Hence \(\nu(A)<\nu(B)\) for every invariant probability.

*Attaching the remaining points.* By strict clopen comparison in Section 7 there is a packing of \(A\) into \(B\) by group moves. Extend its map by the identity off \(A\), calling the result \(f\). Put \(x\,\bar F\,y\) if \(f(x)\,\bar F_1\,f(y)\). This relation is closed by continuity, and pulling back a partial transversal on a neighborhood where \(f\) is a single group move gives local separation. For a related pair \(x,y\), write \(f(z)=jz\) near \(x\), \(f(w)=kw\) near \(y\), and let \(d\) be a local move from \(f(x)\) to \(f(y)\). Then \(k^{-1}dj\) takes \(x\) to \(y\) and moves locally inside \(\bar F\). By Section 4.3 this is a \(Q\)-tower relation.

Its classes are the good classes \(S\) enlarged by the points of \(A\) mapped into \(S\cap B\). At most \(|S|/r\) points are added by injectivity on \(A\). For any \(k\in K\), an old point leaving the enlarged class under \(k\) must be in \(S\cap C\), contributing at most another \(|S|/r\). Thus the number lost is at most \(|S|/n\), which gives (21). \(\square\)

### 9.3. Relations with controlled fixed points

For \(n\geq1\) let \(\mathcal C_n\) be the set of all equivalence relations \(R\) on \(X\) with the following properties.

* (C1) There is a finite set \(J\subseteq D_n\) with \(R[x]\subseteq Jx\) for all \(x\in X\), and \(R\) is closed in \(X\times X\).
* (C2) Each \((x,y)\in R\) admits \(d\in D_n\) with \(dx=y\) and \((z,dz)\in R\) for \(z\) near \(x\).
* (C3) Each point has a neighborhood \(U\) such that \(z,w\in U\) and \((z,w)\in R\) imply \(w\in N_nz\).
* (C4) If \(u\in N_n\) and \(ux=x\), then \((z,uz)\in R\) for all \(z\) near \(x\).

Equivalently, (C3) says that if two sequences of related points tend to a common limit then each corresponding pair lies in one \(N_n\)-orbit for all sufficiently large indices. Indeed a failure of the neighborhood condition gives counterexamples in shrinking balls. By (C1) and (C2) these relations are tame. Let \(\mathcal C_0\) contain only the diagonal, and let \(D_0=N_0=\{1\}\).

**Lemma 30.** (a) Let \(R\) be a tame relation on \(X\). The map \(s\) that takes \(x\) to the least point of \(R[x]\) is continuous.

(b) Let \(n\geq1\), \(R\in\mathcal C_{n-1}\), and let \(\bar F\) be a \(Q_n\)-tower relation on \(X_n\). Let \(\widehat F\) be the relation of all \((x,y)\) with \((\pi_n(x),\pi_n(y))\in\bar F\), and let \(s\) be as in (a). Then the relation
\[
R'=\{(x,y):(s(x),s(y))\in\widehat F\}
\tag{22}
\]
belongs to \(\mathcal C_n\) and contains \(R\).

**Proof.** (a) The least point has the least prefix of each length, and the prefixes determine it uniquely. The graph of \(s\) is closed. Indeed a pair outside \(R\) already has a neighborhood disjoint from \(R\). If \(y\in R[x]\) and \(y\ne s(x)\), some prefix of \(y\) strictly exceeds the corresponding prefix of \(s(x)\). Take an ambient move inside \(R\) sending \(x\) to \(s(x)\). For \(z\) near \(x\) and \(w\) near \(y\) this same prefix of the image of \(z\) is still smaller than that of \(w\). Thus \(s(z)\ne w\). For any closed set the preimage under \(s\) is now a projection of a compact subset of the graph, proving continuity.

(b) *Lifting the tower.* The relation \(\widehat F\) is closed and contains every \(N_n\)-orbit. Finitely many elements of \(Q_n\) cover the tower pairs as in Lemma 29. Choose lifts and multiply them on the left by all elements of \(N_n\) to obtain a finite set \(\widehat J\) covering \(\widehat F\). For any specified pair lift a local move in the same way, correcting the target by one element of \(N_n\). It remains a move near the source, giving (C2). A partial transversal about \(\pi_n(x)\) pulls back to a neighborhood as in (C3). Containment of all \(N_n\)-orbits gives (C4).

*Pulling back by the selector.* The relation \(R'\) contains \(R\) since \(s\) is constant on each old class. It is closed, and for \(J\) as in (C1) for \(R\) the finite set \(J^{-1}\widehat J J\) works for \(R'\). For each \(x\), choose \(j\in D_{n-1}\) with \(jx=s(x)\) moving locally inside \(R\) by (C2). Near \(x\) the points \(jz,s(z)\) are \(R\)-related and close to \(s(x)\). Hence
\[
s(z)\in N_{n-1}jz\subseteq N_n jz
\]
by (C3) for \(R\). The diagonal at stage zero has the same property.

For \((x,y)\in R'\) choose \(j,k\) this way at \(x,y\) and a local move \(d\) in \(\widehat F\) from \(s(x)\) to \(s(y)\). Then \(e=k^{-1}dj\) sends \(x\) to \(y\). Near \(x\), \(s(z)\) lies in \(N_n jz\) and \(s(ez)\) in \(N_n kez=N_n djz\). Since \(jz\,\widehat F\,djz\), this proves (C2) for \(R'\).

For \(z,w\) near \(x\) with \(z\,R'\,w\), (C3) for \(\widehat F\) gives \(s(w)\in N_n s(z)\). Thus \(jw\in N_n jz\) with the same choice \(j\) at \(x\) for both points. Normality gives \(w\in N_n z\). Finally if \(u\in N_n\) fixes \(x\), both \(z,uz\) are close to \(x\) for \(z\) close to \(x\). Their selected points lie in \(N_n jz\) and \(N_n juz\), the same orbit by normality. This gives (C4). \(\square\)

### 9.4. A large AF subrelation without condition (B)

**Proposition 31.** Let (N) be satisfied. There are a minimal AF relation \(R\subseteq E\) and a closed set \(Y\) that is thin for \(R\) such that \(E\setminus R\subseteq R[Y]\times R[Y]\).

**Proof.** Enumerate \(G\) and let \(I_n\) be the intersection of \(D_n\) with the first \(n\) terms of the enumeration. These finite sets increase to \(G\). Start with the diagonal \(R_0\). Given \(R_{n-1}\in\mathcal C_{n-1}\), take a finite set \(J\subseteq D_{n-1}\) as in (C1), with \(J=\{1\}\) at the first step. Put
\[
j=|J|,\qquad m=n(j^2+j+1)+j .
\]
Use the integer estimate in the proof of Lemma 29 with parameter \(m\) for the action on \(X_n\) and the images of \(I_n\cup J\). Section 9.1 supplies the hypotheses. Use the resulting tower in Lemma 30(b) to get \(R_n\in\mathcal C_n\) containing \(R_{n-1}\).

*All classes are almost invariant.* Write \(S=\widehat F[s(x)]\), \(S'=R_n[x]\) and \(B_g(S)=\{y\in S:gy\notin S\}\). Any two fibers of \(\pi_n\) over one quotient class have equal size. Indeed a lift in \(D_n\) of a move between their base points maps one fiber bijectively onto the other. The class \(S\) and each \(B_g(S)\) are preimages of the corresponding quotient sets. Thus the common fiber size multiplies both counts in (21), giving \(m|B_g(S)|\leq|S|\) for \(g\in I_n\cup J\).

Let \(W=\bigcup_{g\in J}B_g(S)\), so \(m|W|\leq j|S|\). If \(y\in S\setminus S'\), then \(s(y)\in Jy\) lies outside \(S\), giving \(y\in W\). If \(y\in S'\setminus S\), then \(s(y)\in S\) and \(y\in Js(y)\) by symmetry of \(R_{n-1}\), so \(s(y)\in W\). Thus \(S'\setminus S\subseteq JW\). For \(g\in I_n\),
\[
B_g(S')\subseteq JW\cup B_g(S)\cup g^{-1}W .
\]
It follows that \(m|B_g(S')|\leq(j^2+j+1)|S|\). Since \(|S|\leq |S'|+|W|\), we get
\[
nm|B_g(S')|\leq(m-j)|S|\leq m|S'|.
\]
Consequently
\[
|\{y\in R_n[x]:(y,gy)\notin R_n\}|\leq\tfrac1n|R_n[x]|\qquad(x\in X,\ g\in I_n).
\tag{23}
\]

*Minimality.* Put \(R=\bigcup_n R_n\). This is an AF relation by Proposition 8, and \(R\subseteq E\) by (C2). For any nonempty open \(U\), finitely many sets \(g^{-1}U\) with \(g\in K\) cover \(X\) by minimality and compactness. Take \(n>|K|\) with \(K\subseteq I_n\). If an \(R_n\)-class \(S\) missed \(U\), the sets \(B_g(S)\), \(g\in K\), would cover it. By (23) they contain in all at most \(|K||S|/n<|S|\) points. Thus every \(R\)-class meets \(U\).

*Measures.* Let \(\nu\) be an \(R\)-invariant probability. In particular every Borel partial injection in \(R_n\) preserves \(\nu\). Apply the count comparison of Lemma 29, using (C1) and (23), to the exceptional set \(\{x:(x,gx)\notin R_n\}\) and the whole space. This gives
\[
\nu(\{x:(x,gx)\notin R_n\})\leq\tfrac1n\qquad(g\in I_n).
\tag{24}
\]
For \(g\in G\), \(P_g=\{x:(x,gx)\in R\}\) is a countable union of closed sets. Since \(g\in I_n\) eventually, (24) gives \(\nu(P_g)=1\), and likewise \(\nu(P_{g^{-1}})=1\). The restriction of \(g\) maps \(g^{-1}B\cap P_g\) bijectively onto \(B\cap P_{g^{-1}}\) for every Borel \(B\), by symmetry of \(R\). Its graph lies in \(R\), so \(\nu(g^{-1}B)=\nu(B)\). Conversely, a \(G\)-invariant probability is invariant under \(R\) by partitioning any Borel partial injection into countably many group moves, as in Section 6.

*The exceptional sets.* Put
\[
Y_g=X\setminus\operatorname{int}P_g,\qquad
Z_n=\bigcup_{u\in D_n\setminus N_n}\mathrm{Fix}(u).
\]
Each \(Z_n\) is \(\nu\)-null by (N) and countability. Suppose \(x\in P_g\) lies outside all \(Z_n\). Take \(n\) large enough that \(g\in D_n\) and \((x,gx)\in R_n\). By (C2) choose \(d\in D_n\) with \(dx=gx\) moving locally inside \(R_n\). Then \(u=d^{-1}g\) fixes \(x\), so \(u\in N_n\). For \(z\) near \(x\), (C4) gives \(z\,R_n\,uz\), and \(uz\) is close enough to \(x\) that \(uz\,R_n\,duz=gz\). Thus \(x\) is interior to \(P_g\). It follows that \(Y_g\) is closed and thin for \(R\), since it lies in the union of \(X\setminus P_g\) and all \(Z_n\).

For \((x,gx)\in E\setminus R\) the endpoints lie in \(Y_g,Y_{g^{-1}}\) respectively. Apply Lemma 16 to this countable family of closed thin sets to obtain one closed thin \(Y\) with \(Y_g\subseteq R[Y]\) for every \(g\). \(\square\)

**Corollary 32.** In Theorem E condition (B) can be replaced by condition (N).

**Proof.** If \(E\) has a continuous embedding into \(E_0\), restrict it to the closed thin set of Proposition 31 and apply Proposition 14. The other implication is the part of Theorem E independent of (B). \(\square\)

### 9.5. Products with locally finite groups

**Lemma 33.** Let \(D\) be a virtually polycyclic group.

(a) \(D\) has a largest finite normal subgroup \(N\).

(b) If an element \(u\in D\) has finite order and commutes with all elements of a subgroup of finite index in \(D\), then \(u\in N\).

(c) Let \(D\) act continuously on a compact metrizable space \(X\), and let \(\nu\) be an invariant probability such that \(\nu\)-almost all points have finite stabilizers. Then \(\nu(\{x:gx\in Nx\})=0\) for all \(g\in D\setminus N\).

**Proof.** (a) We first give the argument of Dietzmann's lemma (compare [Rob96, 14.5.7]). A finite set \(S\) of elements of finite order, closed under conjugation, generates a finite subgroup. Indeed, inverses are positive powers, so use shortest words in \(S\). If a letter \(a\) occurs \(c\) times, the word can be written \(a^cw\) with \(w\) a word in \(S\) shorter by \(c\) letters. Work from right to left. When the next letter is \(a\) add it to the power, and otherwise use \(ba^k=a^k(a^{-k}ba^k)\). If \(c>\mathrm{ord}(a)\), we could remove \(\mathrm{ord}(a)\) copies of \(a\) and shorten the word. Thus every shortest word has length at most \(\sum_{a\in S}\mathrm{ord}(a)\), and there are only finitely many possibilities.

Let \(N\) consist of the elements of finite order having only finitely many conjugates in \(D\). This set contains the identity and is closed under inversion and conjugation. If \(u,v\in N\), the union of their conjugacy classes generates a finite subgroup by the argument above, so \(uv\) has finite order. Its conjugates are among the products of conjugates of \(u\) and \(v\). Thus \(N\) is a normal subgroup. Every subgroup of \(D\) is finitely generated. Apply the same argument to the union of the conjugacy classes of finitely many generators of \(N\) to see that \(N\) is finite. Every finite normal subgroup is contained in it.

(b) If the conjugates of \(u\) under a subgroup of finite index form a finite set, those under \(D\) lie in the union of finitely many conjugates of that set, by taking coset representatives. In particular an element of finite order commuting with this subgroup belongs to \(N\).

(c) Suppose \(\nu(\mathrm{Fix}(u))=c>0\). Some fixed point has finite stabilizer, so \(u\) has finite order. Every conjugate of \(u\) has a fixed set of mass \(c\). If there were infinitely many distinct conjugates, take a sequence of distinct ones, \(u_1,u_2,\ldots\). Each tail union \(\bigcup_{j\geq i}\mathrm{Fix}(u_j)\) has mass at least \(c\), and so does the intersection of these decreasing unions. Every point in that intersection has infinite stabilizer, a contradiction. Thus \(u\in N\). For \(g\notin N\), the set in (c) is the union over \(v\in N\) of the null fixed sets of \(v^{-1}g\). \(\square\)

*Passing to a clopen set.* We use the following argument in both parts of Theorem G. Suppose \(V\) is a nonempty clopen subset of \(X\) whose translates are equal or disjoint. By minimality and compactness there are finitely many distinct translates \(g_1V,\ldots,g_kV\) covering \(X\), with \(g_1=1\). The return group \(J=\{g:gV=V\}\) acts minimally on \(V\), since every element taking a point of \(V\) to another point of \(V\) lies in \(J\). Its orbits there are precisely the intersections with the original orbits. The clopen space \(V\) is again a Cantor space.

If \(T\) realizes the return orbits, send \(g_ix\) to \(g_{i+1}x\) for \(i<k\) and \(g_kx\) to \(Tx\), for \(x\in V\). The clopen pieces are permuted by homeomorphisms. Every step stays in the original orbit, and a full circuit on \(V\) applies \(T\). Thus the integer powers reach every point of the original orbit. We may also replace \(J\) on \(V\) by its image in the permutations of \(V\), since all these permutations are homeomorphisms and the orbit relation is unchanged.

**Proof of Theorem G(b).** Put \(H=P\times L\leq G\), of finite index. Since \(P\) is virtually polycyclic and \(L\) countable and locally finite, \(G\) is countable. Let
\[
P_0=\bigcap_{g\in G}gPg^{-1}.
\]
It is normal and virtually polycyclic. For every finitely generated subgroup \(D\) of \(G\),
\[
[D:D\cap P_0]<\infty .
\]
Indeed \(D\cap H\) has finite index in \(D\), so it is finitely generated. Its projection to \(L\) is finite, with kernel \(D\cap P\). Applying this to each conjugate of \(D\) gives the same index assertion with any conjugate of \(P\). Only finitely many conjugates are needed since \(P\) is normal in \(H\). Intersecting the corresponding subgroups proves the assertion. In particular every finitely generated subgroup of \(G\) is virtually polycyclic.

*Choosing the return action.* For \(A\leq P_0\) put
\[
Y_A=\{x:(P_0)_x=A\},\qquad V_A=\operatorname{int}\overline{Y_A}.
\]
Here \((P_0)_x\) denotes the stabilizer in \(P_0\). There are only countably many subgroups of \(P_0\), so by Baire's theorem some \(V_A\) is nonempty. Every point in \(V_A\) is fixed by \(A\), by closedness of the fixed sets. If \(V_A\) meets \(V_B\), the open intersection meets \(Y_B\), so \(A\leq B\), and likewise \(B\leq A\). Normality gives \(gV_A=V_{gAg^{-1}}\). The translates of \(V=V_A\) therefore cover \(X\) by minimality and are equal or disjoint. Their union apart from \(V\) is its open complement, so \(V\) is clopen. Choose \(x_0\in V\cap Y_A\).

Let \(J\) be the return group of \(V\) and let \(\pi:J\to Q\) be its permutation image on \(V\). Put \(M=J\cap P_0\), \(M'=\pi(M)\). These are normal subgroups of \(J,Q\) respectively, and are virtually polycyclic. An element of \(M\) fixing \(x_0\) lies in \(A\), so fixes every point of \(V\). Thus the stabilizer of \(x_0\) in \(M'\) is trivial. The group \(J\) is locally virtually polycyclic and hence amenable as in Section 8.5. Therefore \(Q\) is amenable by Section 9.1. By Theorem F(b) the original orbit relation embeds continuously into \(E_0\). The restriction to \(V\) embeds the orbit relation of \(Q\).

*Choosing the stages.* We need every conjugation on \(M\) by an element of \(J\) to occur already in one finitely generated subgroup of \(J\). Choose finitely many \(t\in J\) such that each element of \(J\) has the form \(at\), \(a\in J\cap H\). The projection of \(J\cap H\) to \(P\) is finitely generated. Take lifts in \(J\cap H\) of its generators. For any \(a\) choose a word \(b\) in these lifts and their inverses with the same projection to \(P\). Since \(tMt^{-1}\subseteq P\), conjugation by \(at\) on \(M\) agrees with conjugation by \(bt\).

Exhaust \(J\) by finitely generated subgroups, omitting enough initial terms that every remaining term contains these representatives, lifts and a finite generating set of \(M\). Let \(D_n\) be the successive images under \(\pi\). Each is virtually polycyclic, contains \(M'\) with finite index by the index assertion, and realizes every conjugation on \(M'\) by \(Q\). In particular \(D_n\) has finite index in \(D_{n+1}\). The largest finite normal subgroups \(N_n\) therefore increase. Each \(u\in N_n\) has finite order and only finitely many conjugates under \(D_n\), hence under \(D_{n+1}\) by the coset argument of Lemma 33(b).

*Condition (N).* Fix any \(D_n\)-invariant probability \(\nu\) on \(V\). The stabilizer in \(M'\) takes countably many values, with Borel level sets by the fixed-point tests for each element. Suppose the level for \(B\leq M'\) has positive mass. Every conjugate of \(B\) by \(Q\) occurs by conjugation by \(D_n\), so its level has that same mass. Only finitely many conjugates occur, by the tail-union argument of Lemma 33(c) applied to these disjoint levels. No point lies in infinitely many distinct levels. The union of their common fixed sets is closed and contains the \(Q\)-orbit of every point in the original level. By minimality it contains \(x_0\). Its trivial stabilizer in \(M'\) forces \(B=\{1\}\).

Thus for \(\nu\)-almost every point the stabilizer in \(D_n\) meets \(M'\) trivially. It injects into the finite coset space of \(M'\) in \(D_n\), so Lemma 33(c) proves (N). Corollary 32 now gives a homeomorphism on \(V\), and the return construction gives the required one on \(X\). \(\square\)

**Proof of Theorem G(c).** Let \(G\) be countable and let \(W\) be a subgroup of finite index such that \(W/Z(W)\) is locally finite. Let \(G\) act minimally on the Cantor space \(X\).

*The return action.* Put \(W_0=\bigcap_{g\in G}gWg^{-1}\), a normal subgroup of finite index. For each \(x\) put \(V_x=\overline{W_0x}\). Normality gives \(gV_x=V_{gx}\), and \(z\in V_x\) gives \(V_z\subseteq V_x\) by invariance and closedness. Finitely many translates of \(V_x\) cover \(X\), since their union contains \(Gx\) and is closed.

We verify that \(z\in V_x\) implies \(V_z=V_x\). First, if \(gx\in V_x\), then \(gV_x\subseteq V_x\). Thus \(g^jx\in V_x\) for all \(j\geq0\). Since \(g^m\in W_0\) for some \(m>0\), also \(g^{-1}x=g^{-m}g^{m-1}x\in V_x\). Now choose \(g\) with \(x\in gV_z\). Then \(g^{-1}x\in V_z\subseteq V_x\), so \(gx\in V_x\) by the preceding argument. Hence \(x\in g^{-1}V_x=V_{g^{-1}x}\subseteq V_z\), proving equality. Thus the finitely many distinct translates of \(V=V_x\) are disjoint and closed, so \(V\) is clopen. The group \(W_0\) acts minimally on it.

Take the return group \(J\) of \(V\), containing \(W_0\), and let \(\pi:J\to Q\) be the permutation image on \(V\). Set \(U=\pi(W_0)\) and \(P=\pi(Z(W_0))\). Then \(U\) has finite index, \(P\) is normal in \(Q\) since the center is characteristic, and \(P\leq Z(U)\). If \(p\in P\) fixes a point, it fixes its dense \(W_0\)-orbit and hence all of \(V\), so \(p=1\).

The quotient \(Q/P\) is locally finite. Lift any finite list of generators to \(J\) and let \(D\) be the subgroup they generate there. Then \(D\cap W_0\) has finite index in \(D\) and is finitely generated. Its image in \(W/Z(W)\) is finite, so \(D\cap W_0\cap Z(W)\) has finite index in \(D\). This subgroup lies in \(Z(W_0)\). Thus the image of \(D\) in \(Q/P\) is finite.

*The embedding.* Every finitely generated \(D\leq Q\) meets \(P\) in a finite-index subgroup, since its image in \(Q/P\) is finite. So \(D\cap P\) is finitely generated abelian and \(D\) is virtually polycyclic. Each stabilizer in \(D\) injects into \(D/(D\cap P)\) by freeness of \(P\). In particular every element with a fixed point has finite order.

Exhaust \(U\) by finitely generated subgroups \(D\). Every element of \(D\) commutes with \(D\cap P\). By Lemma 33(b), its elements with fixed points lie in its largest finite normal subgroup. The quotient by that subgroup is virtually polycyclic. Proposition 23 therefore gives (Q) for \(U\), and Corollary 24 gives maps satisfying (16). Since \(U\) has finite index in \(Q\), the end of Section 8.1 and Lemma 21 give a continuous embedding of the orbit relation of \(Q\).

*Condition (N).* For \(u\in Q\) and \(p\in P\) put
\[
\beta_u(p)=pup^{-1}u^{-1}\in P .
\]
There are only finitely many such functions on \(P\), since \(U\) has finite index. Indeed for \(w\in U\) we have \(\beta_{wu}(p)=\beta_u(p)\), since \(w\) commutes with \(up^{-1}u^{-1}\in P\). For each function having a value of infinite order choose one input witnessing it. Exhaust \(Q\) by finitely generated subgroups \(D_n\), discarding enough initial terms that all the witnesses lie in every \(D_n\).

Let \(N_n\) be the largest finite normal subgroup of \(D_n\). Suppose \(u\in N_n\). For \(p\in D_n\cap P\), \(\beta_u(p)\) belongs to \(N_n\), so has finite order. The choice of witnesses ensures that every value on \(P\) has finite order. For \(p\in D_{n+1}\cap P\), this value belongs to \(D_{n+1}\cap P\), so commutes with that finite-index abelian subgroup of \(D_{n+1}\). By Lemma 33(b) it belongs to \(N_{n+1}\). Consequently the conjugates \(pup^{-1}\) for \(p\in D_{n+1}\cap P\) lie in the finite set \(N_{n+1}u\). The coset argument gives finitely many conjugates under \(D_{n+1}\). As \(u\) has finite order, \(u\in N_{n+1}\).

All stabilizers in each \(D_n\) are finite, so (N) follows from Lemma 33(c). The countable group \(Q\) is locally virtually polycyclic and hence amenable. Apply Corollary 32 on \(V\) and then the return construction on \(X\). \(\square\)

**Remark.** The following variant needs no reduction. Let \(G\) be a countable locally virtually polycyclic group such that every finitely generated subgroup contains only finitely many elements of finite order. If \(G\) acts minimally on a Cantor space and no element of infinite order has a fixed point, then there is a homeomorphism with the same orbits. Exhaust \(G\) by finitely generated subgroups \(D_n\). Every element of finite order in \(D_n\) has finitely many conjugates there, so the set of such elements is exactly the subgroup \(N_n\) of Lemma 33. These subgroups increase. All stabilizers in \(D_n\) lie in \(N_n\) and are finite, giving (N) by Lemma 33(c). Proposition 23, Corollary 24 and Lemma 21 give the continuous embedding. Now use amenability and Corollary 32.

**Remark.** Condition (B) can fail in both Theorem G(b) and (c). Let \(L\) act on \(A\times B\) as in the example of Section 4.3, and let \(\mathbb Z\) act minimally on another Cantor space \(V\). The product action of \(\mathbb Z\times L\) is minimal because its orbits are products of dense sets. It falls under (b), and also under (c) since the quotient by the center is an image of \(L\). Take any invariant probability on \(V\), which exists by amenability. Its product with the probability of the example is invariant. The fixed set of \((0,g)\) has boundary \(V\times K\times B\), of the same positive mass as \(K\times B\). Nevertheless Theorem G(b) gives a homeomorphism with the same orbits.

### 9.6. Changing bits over open sets

There are also minimal actions that satisfy neither (B) nor (N) and have the orbits of one homeomorphism. In the following family another amenable group with the same orbits satisfies (B).

**Proposition 34.** Let a countable amenable group \(H\) act freely and minimally on a Cantor space \(Y\), and suppose that there are bounded continuous maps of \(Y\) into itself that satisfy (16) for its orbit relation. Let \(H\) act on a countable set \(I\), and let \(U_i\subseteq Y\), \(i\in I\), be open sets with \(U_{hi}=hU_i\) for all \(h\in H\). Let \(X\) be the space that we get from \(Y\times2^I\) if we identify \((y,z)\) and \((y,z')\) whenever \(z(i)=z'(i)\) for all \(i\) with \(y\in U_i\). The group \(\Gamma\) that is generated by the changes of single bits and by the maps \(h(y,z)=(hy,hz)\) with \((hz)(hi)=z(i)\), \(h\in H\), acts minimally on the Cantor space \(X\), and there is a homeomorphism of \(X\) with the same orbits.

For a free action of a countable locally virtually polycyclic group \(H\), the maps in (16) are supplied by the proof of Theorem F(a), since every stabilizer is trivial. Such a group is amenable. For \(x\in X\) let \(\pi(x)\) be its point in \(Y\). The bit \(i\) of \(x\) is defined if \(\pi(x)\in U_i\). Changing a bit that is undefined has no effect.

**Proof.** *The space.* Write \([y,z]\) for a point of the quotient. It is compact as the continuous image of a compact product. Distinct base points can be separated by preimages of clopen sets. For distinct points over \(y\) choose a coordinate \(i\) on which they differ with \(y\in U_i\), and a clopen \(D\) with \(y\in D\subseteq U_i\). The set over \(D\) with bit \(i\) equal to \(1\) is clopen, as its preimage under the quotient map is clopen. These separations give Hausdorffness and a clopen basis, by separating a point from a compact closed set with finitely many tests. Pullback injects the clopen sets of \(X\) into those of \(Y\times2^I\). The latter are countable in number, since each is a finite union of basic clopen sets. Thus \(X\) is second countable and metrizable. The projection \(\pi\) is open by openness of the product projection, so \(X\) has no isolated points.

A shift or a flip preserves the identifications, by \(hU_i=U_{hi}\) for a shift. The maps and their inverses descend continuously. In each fiber the finite changes of any representative are dense. Indeed, replacing the bits in a finite set by those of a target representative gives convergence to that representative as the finite set increases to \(I\). Given any nonempty open set in \(X\), first shift the base point into its open projection by minimality, then make a finite change in the fiber. This proves minimality for \(\Gamma\).

*Another group.* Write the bits additively modulo two. Let \(K\) consist of the pairs \((h,a)\) with \(h\in H\) and a locally constant function \(a:Y\to 2^I\) such that only finitely many coordinates are ever nonzero and \(a(y)_i=0\) if \(y\notin U_i\). Record the bits at the target of the shift, so the action and product are
\[
\begin{aligned}
(h,a)[y,z]&=[hy,a(hy)+hz],\\
(h,a)(g,b)&=(hg,a+hb),
\end{aligned}
\]
where \((hb)(v)_i=b(h^{-1}v)_{h^{-1}i}\). The restrictions on the functions are preserved by this action of \(H\) on functions. Thus \(K\) is a group with inverse \((h^{-1},-h^{-1}a)\), acting by homeomorphisms by the quotient property. A function is specified by finitely many indices and the clopen sets where their values are \(1\), so \(K\) is countable. Projection onto \(H\) has abelian kernel, hence \(K\) is amenable.

Each \(K\)-move is a shift followed, at the given point, by finitely many bit changes. Conversely shifts are in \(K\), and a flip of bit \(i\) at \(x\) is either trivial or realized by the function whose only possibly nonzero coordinate is \(i\), with value \(1\) on a clopen neighborhood of \(\pi(x)\) contained in \(U_i\) and \(0\) elsewhere. Thus \(K\) has the same orbits as \(\Gamma\). By freeness, a fixed point of \((h,a)\) requires \(h=1\). In that case the fixed set is \(\pi^{-1}\{y:a(y)=0\}\), since nonzero bits of \(a(y)\) are defined over \(y\). All fixed sets are clopen, so (B) holds for \(K\).

*Bounded maps.* Let \(t_m\) be the maps on \(Y\) from (16). Write \(t_m(y)=h_m(y)y\), where \(h_m\) has finite range \(\Delta_m\) by boundedness. Freeness gives uniqueness and local constancy, because the finitely many sets \(\{y:t_m(y)=hy\}\) for \(h\in\Delta_m\) are disjoint and closed.

Exhaust the countable set of pairs \((i,D)\), with \(D\) clopen in \(Y\) and contained in \(U_i\), by increasing finite sets. Let \(M_m(y)\) consist of the indices of the pairs in the \(m\)-th set with \(y\in D\). This is locally constant and finite, and every bit defined over \(y\) eventually belongs to \(M_m(y)\). Put
\[
L_m(v)=\bigcup_{h\in\Delta_m} h M_m(h^{-1}v).
\]
This is again locally constant, and all its bits are defined over \(v\). Define \(s_m(x)\) by first shifting \(x\) by \(h_m(\pi(x))\) and then setting the bits in \(L_m(v)\) to \(0\), where \(v=t_m(\pi(x))\).

The shift is continuous by local constancy of its label. Erasing the indicated bits gives a continuous map on the product, constant after projection on each equivalence class, so it induces a continuous map on \(X\). To check boundedness, let \(S\) be the finite union of the \(L_m(v)\) as \(v\) varies, finite by compactness and local constancy. For each assignment of bits to \(S\), take the function of \(v\) equal to their negatives on \(L_m(v)\) and zero elsewhere. These are allowed functions for \(K\). Choosing the assignment given by the shifted point realizes the erasure. Composing with the finitely many possible shifts proves boundedness for \(K\).

Let \(x=[y,z]\) and \(x'=(g,a)x\). For all large \(m\), \(t_m(gy)=t_m(y)\), so \(h_m(gy)g=h_m(y)\) by freeness. After the two shifts the points can differ only at indices \(h_m(gy)i\) where \(a(gy)_i\ne0\). For each such \(i\) we have \(y\in U_{g^{-1}i}\). Thus \(g^{-1}i\in M_m(y)\) eventually, simultaneously for these finitely many indices. Since \(h_m(gy)i=h_m(y)g^{-1}i\), all differences are erased by the same \(L_m(t_m(y))\). This proves (16) for \(K\). Lemma 21 gives the embedding and Theorem E for the minimal action of \(K\) gives the required homeomorphism. \(\square\)

**Example.** Let \(\mathbb Z\) act on a Cantor space \(Y\) by the powers of a minimal homeomorphism \(T\), and on \(I=\mathbb Z\) by translations. Take an invariant probability \(\nu\) on \(Y\), available by amenability. Every orbit is infinite, since a finite orbit would be closed and dense. Thus no nonzero power fixes a point and no singleton has positive mass. A countable dense set has an open neighborhood \(D\) of measure less than one. Put \(F=Y\setminus D\) and \(U_i=T^iD\). Proposition 34 applies.

The restricted wreath product \(C_2\wr\mathbb Z\) acts by a shift followed by addition of a finitely supported vector of bits. Indeed the shift translates the coordinates, giving the semidirect product law. Its image is \(\Gamma\), since the shifts and single flips generate all such moves. The action is faithful. The base detects the shift by freeness, and a nonzero lamp at \(i\) is detected above a point of the nonempty \(U_i\). Thus \(\Gamma\) is the lamplighter group. The shift generator and the flip at \(0\) generate it by conjugation. It has no nontrivial finite normal subgroup. The union of the lamp supports of its elements in such a subgroup would be finite and invariant under every shift, hence empty. Conjugating a nonidentity pure shift by the flip at \(0\) would produce a nonempty lamp support.

The fixed set of the flip at \(0\) is \(\pi^{-1}(F)\), a closed set with empty interior by openness of \(\pi\). Push forward the product of \(\nu\) and normalized Haar probability on the binary coordinates through the quotient. This probability is invariant, since bit changes are translations and coordinate shifts preserve normalized Haar probability by uniqueness. Its base marginal is \(\nu\), so the fixed-set boundary has mass \(\nu(F)>0\), violating (B).

If (N) held, take a stage containing the shift generator and the flip at \(0\). The probability just constructed is invariant under this stage. Since the fixed set has positive mass, the flip must belong to the stage's finite normal subgroup. Conjugation by powers of the shift puts every single flip in that subgroup, contradicting their distinctness. Thus (N) fails as well.

## 10. A universal case

**Proof of Theorem H.** Assume (1). For each countable amenable group \(G\) we construct one action which tests (2). Use the two-element group \(K\), written multiplicatively, and put
\[
 I=G\times\mathbb N\times\mathbb N,\qquad Y=K^I .
\]
The group \(G\) shifts just the first coordinate of \(I\). The acting group \(\Lambda\) consists of pairs \((h,a)\), with \(h\in G\) and \(a\in Y\) equal to \(1\) off a finite set. The finite change is applied before shifting. Thus
\[
 ((h,a)z)(hu)=a(u)z(u),\qquad
 (h,a)(g,b)=(hg,u\mapsto a(gu)b(u)).
\]
These are homeomorphisms. The product law follows by substitution, and inverses undo the shift and the finite change. There are only countably many pairs. The space \(Y\) is a Cantor space since a basic cylinder leaves infinitely many coordinates free. Finite changes alone meet every nonempty cylinder from every point, so the action is minimal.

*A Følner set.* Given a finite test set \(T\subseteq\Lambda\) containing the identity, write \(P\) for its projection to \(G\). For \(\epsilon>0\) choose a nonempty finite \(F\subseteq G\) with \(|PF|<(1+\epsilon)|F|\). Let \(S\) be the union of all \(g^{-1}\mathrm{supp}(a)\) for \(g\in F\) and \((h,a)\in T\), with support taken relative to \(1\). For a finite set \(D\subseteq G\) put
\[
 B(D)=\{(g,b):g\in D,\ \mathrm{supp}(b)\subseteq S\}.
\]
The product law gives \(TB(F)\subseteq B(PF)\). Both cardinalities \(|B(F)|,|B(PF)|\) have the same extra factor \(2^{|S|}\) over the corresponding sizes in \(G\). This proves amenability.

*The invariant probability.* Normalized Haar probability on \(Y\) is invariant under translations and also under the shifts, since a shift is a continuous group automorphism and preserves normalized Haar probability by uniqueness. Conversely, on a clopen set the inverse image by any translation agrees with the inverse image by a finite change. Indeed for a clopen set \(U\) and translation by \(a\), the condition \(bx\in U\iff ax\in U\) is open in \((b,x)\) and holds on \(\{a\}\times Y\). By compactness it holds on \(V\times Y\) for some neighborhood \(V\) of \(a\). Take a finite change in \(V\) by density. The clopen sets are closed under intersections and generate the Borel sets. Thus an invariant probability is invariant under all translations, proving uniqueness.

*Fixed points.* A nonidentity pure change has no fixed points. For \(h\ne1\) let \(S_0\) be the closed fixed set of \((h,a)\). For each \(n\) take its inverse image under a flip at \(u_n=(1,n,0)\). These sets are pairwise disjoint. If two distinct flips of a configuration gave fixed points, the results would differ at \(u_n\) but agree at \(hu_n\), contrary to the fixed point equation \(z(hu_n)=a(u_n)z(u_n)\). The inverse images all have the same mass, so \(S_0\) has mass zero. Countability gives trivial stabilizers almost everywhere.

By (1) this action has the orbits of a homeomorphism. The forward direction of Theorem E gives a continuous embedding of its orbit relation into \(E_0\).

*The code.* For a continuous \(G\)-action on a zero-dimensional second countable Hausdorff space \(W\), read a countable separating family of clopen sets as an injective continuous map \(d:W\to K^{\mathbb N}\). Repeat each bit infinitely often by putting
\[
 w_x(g,n,k)=d(g^{-1}x)(n).
\]
This map is continuous coordinate by coordinate and injective by reading \(g=1\). A pure shift by \(h\) takes \(w_x\) to \(w_{hx}\). Conversely suppose \((h,a)w_x=w_y\). For each \(n\) choose \(k\) outside the support of the change at \((h^{-1},n,k)\). Reading \((1,n,k)\) gives \(d(y)(n)=d(hx)(n)\). Thus \(y=hx\). Composition with the embedding for \(\Lambda\) proves (2).

Conversely assume (2) and consider an action as in (1). The identity has fixed set with empty boundary. For every other element the fixed set is closed and null for the unique invariant probability, so its boundary is null too. Thus (B) holds. Apply (2) and Theorem E to obtain (1).

*Borel actions.* Assuming (2), apply it to the continuous action of \(\Lambda\) on \(Y\). For a Borel action on a standard Borel space \(W\), use a countable family of separating Borel sets for \(d\). The same code is Borel and the same recovery argument holds. Composing gives a Borel injective reduction \(f\) to \(E_0\). Number the bits from zero and relate \(x,y\) at stage \(n\) when \(f(x),f(y)\) agree at all positions \(j\ge n\). The graphs are Borel by countable intersection. Each class injects into the \(2^n\) prefixes of length \(n\), since within a class the prefix determines the whole name. These equivalence relations increase to the orbit relation. \(\square\)

## 11. Open questions

**Question 1 (Melleray).** Does every minimal action of a countable amenable group on a Cantor space have the same orbits as one homeomorphism?

By Theorem H, a positive answer to Question 1 even for uniquely ergodic actions with trivial stabilizers almost everywhere would settle [KJ26, Question 2.10] positively. By Theorem E and Corollary 32 Question 1 has two parts. One needs a continuous embedding of the orbit relation into \(E_0\), at least on the closed null set supporting the missing pairs in Proposition 20 or 31, and one has to deal with the fixed points if both (B) and (N) are violated. In Proposition 34 this is done by a change of the group.

For free actions the answer is yes up to sets of measure zero. Elliott and Niu consider free minimal actions of countably infinite amenable groups on compact metrizable spaces with the small boundary property. All free minimal actions on Cantor spaces have this property. By [EN26, Corollary 6.23] there are a minimal homeomorphism of a Cantor space and a Borel bijection that takes orbits onto orbits, between invariant Borel sets that have full measure for all invariant probabilities. Question 1 asks for all points and for a homeomorphism of \(X\) itself.

RayjunWang's theorem [Wan26] does not answer Question 1. It shows that the orbit relation is hyperfinite. By Theorem E one homeomorphism with the same orbits requires a continuous embedding into \(E_0\).

**Question 2.** Let a countable group \(G\) have a locally finite normal subgroup \(L\) such that \(G/L\) is isomorphic to \(\mathbb Z\). Does every minimal action of \(G\) on a Cantor space have the same orbits as one homeomorphism?

For the direct products \(L\times\mathbb Z\) the answer is yes by Theorem G(b). Another example is the lamplighter group \(C_2\wr\mathbb Z\). For its free minimal actions the answer is yes. The lamp subgroup is abelian and the quotient is cyclic, so the group is amenable by the extension argument in Section 8. The interval calculation after Proposition 23 supplies the component covers for a free action. Take the same group at every stage in the row construction of that proposition. This gives (Q), hence the embedding by Corollary 24. Every fixed set is empty or the whole space by freeness, so Theorem E applies. Proposition 34 contains some actions of this group with fixed points.

**Question 3.** Is there a germ system on the orbit relation of every minimal action of a countable amenable group on a Cantor space?

A positive answer to Question 1 would imply this, by the converse after Theorem D. The compatible tower germs of an AF relation give the required system. Section 4 gives a positive answer for actions of countable locally finite groups. An orbit relation without a germ system would give a negative answer to Question 1.

## 12. Sources and scope

**What the proofs depend on.** Sections 2 and 3 prove comparison by a finite selection argument. Section 4 proves the realization theorem for minimal AF relations [GPS04, Theorem 4.8] in the form used here. Section 6 proves the extension result for sparse sets [MR23, Theorem 3.11]. For the scope of the corrections to other results of that paper see Melleray [Mel26, Appendix]. Section 7 derives strict clopen comparison from Theorem B(a). Section 8 proves the cases of [CJMST23, Theorem 10.7] used here. The proof of Theorem E uses Lemma 21 in its forward direction. The proof of Theorem G combines the tower and embedding arguments with the analysis of stabilizers. Theorem H uses Theorem E. We use standard results on compact spaces, probability measures and groups, including the Baire category theorem, Haar measure and finite generation at finite index.

**Relation to earlier arguments.** The papers [GL26], [LMW26], [KJ26], [BBW26] and [ET26] are recent preprints. Lemma 2 is a version of lemmas of Glasner and Liu. The conclusion of Lemma 4 is a special case of Elek and Timár's selection theorem. Our finite table argument also applies to clopen sets and uses the same selection as the comparison of labeled copies in the companion paper *Dynamical Comparison in Infinite Dimensions*. The splitting and absorption in Section 6 follow the work of Giordano, Matui, Putnam and Skau and of Matui. The embeddings in Section 8 follow the methods of Kang and Jackson. For locally finite groups whose elements have clopen sets of fixed points Theorem D is due to Krieger and to Giordano, Putnam and Skau. Searches of the literature and of formal proof collections up to 29 December 2026 concerned the main questions of Section 1. We do not claim priority.

**The question of Weiss in Lean.** The general theorem [Wan26] is in a public repository. We compiled its files with Lean 4.37.1. For this version ten of them needed changes, none in a statement. The kernel accepted the theorem with the three standard axioms of Lean. The proofs [Sol26] and [Hir26] of special cases are in the public export of Prove2Me. We read their statements and all definitions that the statements use. Hyperfinite means in all three that the orbit relation is an increasing union of Borel equivalence relations with finite classes, at every pair of points and without a measure. The two files in the export contain no `sorry` and no added axiom. We did not compile them. Another proof concerns metabelian groups and was accepted on 11 December 2026 [Met26]. A copy adapted to a newer version of Lean was compiled and replayed for this project. Nothing in this paper depends on these proofs.

**Checks.** The program `check_actions.py` tests finite instances of the reserve, the germ systems, the ordered subgroup products, the splitting labels, the sweep and the changes in class averages. It also tests the column construction, finite priority choices, finite normal subgroups, bit changes, the two boundary strips for the lamplighter group and the repeated coordinates of Section 10. The output distinguishes earlier finite examples from tests of the constructions used here. Such tests do not establish continuity, convergence, category or measure assertions.

## References

**[BBW26]** Anton Bernshteyn, Matt Bowen and Felix Weilacher, [*Measurable matchings in unbalanced graphs*](https://arxiv.org/abs/2606.11558), arXiv:2606.11558v2 (2026).

**[CJMST23]** Clinton T. Conley, Steve C. Jackson, Andrew S. Marks, Brandon Seward and Robin D. Tucker-Drob, [*Borel asymptotic dimension and hyperfinite equivalence relations*](https://doi.org/10.1215/00127094-2022-0100), Duke Mathematical Journal **172** (2023), no. 16, 3175-3226. The numbers of the theorems are those of [arXiv:2009.06721v3](https://arxiv.org/abs/2009.06721v3).

**[EN26]** George A. Elliott and Zhuang Niu, [*Classification of uniform tracial Cartan pairs for amenable group actions*](https://arxiv.org/abs/2611.40355), arXiv:2611.40355 (2026).

**[ET24]** Gábor Elek and Ádám Timár, [*Uniform Borel amenability*](https://arxiv.org/abs/2408.12565), arXiv:2408.12565 (2024).

**[ET26]** Gábor Elek and Ádám Timár, [*The almost finite-purely infinite dichotomy for minimal amenable ample groupoids*](https://arxiv.org/abs/2610.06713), arXiv:2610.06713v2 (2026).

**[GL26]** Eli Glasner and Chunlin Liu, [*Comparison and almost finiteness for actions of amenable groups*](https://arxiv.org/abs/2609.23702), arXiv:2609.23702v3 (2026).

**[GMPS10]** Thierry Giordano, Hiroki Matui, Ian F. Putnam and Christian F. Skau, [*Orbit equivalence for Cantor minimal \(\mathbb Z^d\)-systems*](https://doi.org/10.1007/s00222-009-0213-7), Inventiones mathematicae **179** (2010), no. 1, 119-158.

**[GPS95]** Thierry Giordano, Ian F. Putnam and Christian F. Skau, [*Topological orbit equivalence and C\*-crossed products*](https://doi.org/10.1515/crll.1995.469.51), Journal für die reine und angewandte Mathematik **469** (1995), 51-111.

**[GPS04]** Thierry Giordano, Ian F. Putnam and Christian F. Skau, [*Affable equivalence relations and orbit structure of Cantor dynamical systems*](https://doi.org/10.1017/S014338570300066X), Ergodic Theory and Dynamical Systems **24** (2004), no. 2, 441-475. See also the [authors' version](https://web.uvic.ca/~ifputnam/r/0202main.pdf) for Theorems 3.9, 4.8 and 4.16.

**[Hir26]** Prove2Me, [*Local finite Hirsch length implies hyperfiniteness*](https://prove2.me/theorems/e34e74ba-f65f-5e51-8599-4cd7a3dd658f), [Lean proof](https://prove2.me/submissions/0234569d-e379-4b48-aa4b-c9a7365ed6a6) accepted on 25 November 2026, namespace `LocalHirschHyperfinite`, [file in the public export](https://github.com/prove2me/formalpedia/blob/919d330fa98a790175cff0dde487f3b2602b875f/envs/c5ea003/Solutions/hex_e3/hex_4e/Sol_LocalHirschHyperfinite_theorem1_1.lean).

**[KJ26]** Hyung Mook Kang and Steve Jackson, [*Continuous hyperfiniteness*](https://arxiv.org/abs/2612.23502), arXiv:2612.23502v1 (2026).

**[Ker20]** David Kerr, [*Dimension, comparison, and almost finiteness*](https://doi.org/10.4171/JEMS/995), Journal of the European Mathematical Society **22** (2020), no. 11, 3697-3745.

**[KN25]** David Kerr and Petr Naryshkin, [*Elementary amenability and almost finiteness*](https://doi.org/10.1017/S0010437X26102899), Compositio Mathematica **161** (2025), no. 12, 3321-3337.

**[Kri80]** Wolfgang Krieger, [*On a dimension for a class of homeomorphism groups*](https://doi.org/10.1007/BF01420115), Mathematische Annalen **252** (1980), 87-95.

**[LMW26]** Chunlin Liu, Xin Ma and Jianchao Wu, [*Groupoid strict comparison for ample groupoids: fiberwise supramenability and topological amenability*](https://arxiv.org/abs/2610.08511), arXiv:2610.08511v1 (2026).

**[Mat08]** Hiroki Matui, [*An absorption theorem for minimal AF equivalence relations on Cantor sets*](https://doi.org/10.2969/jmsj/06041171), Journal of the Mathematical Society of Japan **60** (2008), no. 4, 1171-1185.

**[Mel25]** Julien Melleray, [*Clopen type semigroups of actions on 0-dimensional compact spaces*](https://doi.org/10.4171/GGD/844), Groups, Geometry, and Dynamics **19** (2025), no. 3, 957-987.

**[Mel26]** Julien Melleray, [*A dynamical proof of Matui's absorption theorem*](https://doi.org/10.5802/ahl.276), Annales Henri Lebesgue **9** (2026), 815-837. See also [arXiv:2501.17263](https://arxiv.org/abs/2501.17263).

**[Met26]** Prove2Me, [*Hyperfiniteness of metabelian actions*](https://prove2.me/theorems/c78c425f-4959-5ec1-a3ad-4a52a8561024), [Lean proof](https://prove2.me/submissions/626b6670-2676-4145-9482-32036bde0288) accepted on 11 December 2026, namespace `MetabelianHyperfinite`, [file in the public export](https://github.com/prove2me/formalpedia/blob/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a/Solutions/hex_c7/hex_8c/Sol_MetabelianHyperfinite_metabelianOrbit_hyperfinite.lean).

**[MR23]** Julien Melleray and Simon Robert, [*From invariant measures to orbit equivalence, via locally finite groups*](https://doi.org/10.5802/ahl.165), Annales Henri Lebesgue **6** (2023), 259-295.

**[Rob96]** Derek J. S. Robinson, [*A course in the theory of groups*](https://doi.org/10.1007/978-1-4419-8594-1), second edition, Graduate Texts in Mathematics **80**, Springer, 1996.

**[Rør04]** Mikael Rørdam, [*The stable and the real rank of \(\mathcal Z\)-absorbing C\*-algebras*](https://doi.org/10.1142/S0129167X04002661), International Journal of Mathematics **15** (2004), no. 10, 1065-1084.

**[Sol26]** Prove2Me, [*Hyperfiniteness of Borel actions of countable solvable groups*](https://prove2.me/theorems/14c52aea-c2bb-556c-b99e-fb92eb18b961), [Lean proof](https://prove2.me/submissions/04bc3957-98d6-476d-9afc-be9f4037141d) accepted on 14 December 2026, namespace `SolvableHyperfinite`, [file in the public export](https://github.com/prove2me/formalpedia/blob/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a/Solutions/hex_14/hex_c5/Sol_SolvableHyperfinite_solvableOrbit_hyperfinite.lean).

**[Wan26]** RayjunWang, [*The Weiss problem in Lean*](https://github.com/RayjunWang/weiss-problem/tree/783879fd5200cac5414be1d744ae9bbae8bfe975), Lean proof with an explanation (2026), theorem `Weiss.weiss`, [statement on Prove2Me](https://prove2.me/theorems/068ede02-a03f-5539-af26-e7e141904a1f).

**[Wei84]** Benjamin Weiss, [*Measurable dynamics*](https://doi.org/10.1090/conm/026/737417), in: Conference in modern analysis and probability, Contemporary Mathematics **26**, American Mathematical Society, 1984, 395-421.
