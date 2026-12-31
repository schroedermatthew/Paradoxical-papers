The goal is truth, not credit.

# Occasional bounds for increasing unions of hyperfinite relations

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

Let a countable Borel equivalence relation be the increasing union of hyperfinite subrelations. We construct one Borel sequence of waiting times at each point. The union is hyperfinite if and only if there are Borel choices of times agreeing eventually on each related pair which beat these waiting times infinitely often at least at one point in each class. In particular Borel non-domination suffices. Boykin and Jackson used the stronger property of Borel boundedness. The construction also works for families of finite partitions with bounded local overlap. The bound on the overlap can depend on the point. An application treats positive capture of orbit samples by a countable list of hyperfinite subrelations.

## 1. How often must a bound work?

Write \(V=\mathbb N^{\mathbb N}\) with coordinates numbered from one and entries starting at zero. Write \(v=^*w\) for equality at all sufficiently late coordinates and \(v\le^*w\) for the corresponding eventual inequality. Fix a countable Borel equivalence relation \(E\) on a standard Borel space \(X\). A Borel map \(b:X\to V\) is **coherent** if \(b(x)=^*b(y)\) whenever \(xEy\). Each pair may have its own cutoff.

A Borel equivalence relation is finite when its classes are finite. It is hyperfinite when it is the union of an increasing sequence of finite Borel equivalence relations. If
\[
                  E=\bigcup_{n\ge1}L_n,\qquad L_n\subseteq L_{n+1}
\]
with each \(L_n\) hyperfinite, how can we combine their exhaustions? Choosing a late enough level at each point risks making incompatible choices on a class. Boykin and Jackson's theorem as presented in [CS, Theorem 1.3] uses a coherent eventual bound. We ask whether a choice that works only occasionally can still force mergers that last.

**Theorem A.** For such an increasing union there is a Borel \(\lambda:X\to V\) such that for every coherent \(b\), the restriction of \(E\) to the saturation of
\[
                \{x:b(x)\not\le^*\lambda(x)\}                  \tag{1}
\]
is hyperfinite. In particular \(E\) is hyperfinite if and only if some coherent \(b\) satisfies (1) at one or more points of each class.

Here the saturation of a set consists of all classes meeting it. Only one point needs to witness success. We make no Borel choice of those points. The reverse construction when \(E\) is hyperfinite is immediate. For an increasing finite exhaustion \(H_n\), put
\[
              b(x)(n)=1+\max_{y\in H_n[x]}\lambda(y)(n).
\]
This dominates everywhere, and the maxima for a related pair agree after the pair has merged.

A relation has **Borel non-domination** [CS, Definition 4.6] if, whenever \(f_i:X\to V\) are Borel and the set \(\{f_i(x):i\ge1\}\) is constant on each class, there is a coherent \(b\) with \(b(x)\not\le^* f_i(x)\) for every \(x,i\).

**Corollary 1.** An increasing union of hyperfinite Borel equivalence relations is hyperfinite if and only if it has Borel non-domination.

**Proof.** List the values \(\lambda(y)\) for \(yEx\) by Borel enumeration. Non-domination gives a coherent \(b\) beating every entry infinitely often, so Theorem A applies. Conversely in the maximum above use all \(f_i(y)(n)\) for \(i\le n\) and \(y\in H_n[x]\). The result even dominates each listed function eventually. \(\square\)

**Comparison with Borel boundedness.** A relation is Borel bounded if for every Borel \(f:X\to V\) there is a coherent \(b\) with \(f(x)\le^*b(x)\) at every \(x\) [CS, Definition 1.2]. Boykin and Jackson [BJ] proved that an increasing union of hyperfinite relations is hyperfinite if it is Borel bounded [CS, Theorem 1.3]. They also observed that hyperfinite relations are Borel bounded [CS, p. 2]. Borel boundedness implies Borel non-domination [CS, p. 15], so Corollary 1 asks for less. For increasing unions the two properties are therefore equivalent. Coskey and Schneider look for properties that settle the union problem in this way without implying hyperfiniteness, and they know of none [CS, p. 16]. We do not know whether Borel non-domination is one.

We will prove a product statement. Frisch, Shinko and Vidnyánszky [FSV, proof of Theorem 2.2] use finite branching to control bad parameters for an increasing union, with equality of parameters. Passing to eventual equality permits us to restrict the result to the graph of an arbitrary coherent map. A merger at time \(n\) will compare finitely many possible pasts while leaving the current digit unused until we know the representatives to be merged.

**Formal verification.** Lean proofs accompany all the numbered results and the example in Section 6. They follow the merger construction in Sections 3 and 4 and also prove the Borel enumeration used in Section 2. Lean checks the formal statements and proofs. The comparison with the text is a separate task.

## 2. Three hypotheses for the product theorem

Use a Borel extended metric \(\rho\) with finite integer balls and finite-distance relation \(E\). Such a metric can be built by enumerating each class Borelly with repetitions allowed [K, Theorem 18.10]. For distinct related points let the cost of an edge be the maximum of the two first positive indices at which they name each other. Take the minimum total cost of a path. Only finitely many paths have bounded cost from any fixed point. Tests are Borel by enumeration. Write \(B(x,n)\) for the closed ball. We use the same enumeration for class minima in a fixed Borel linear order when the classes are finite, and for saturation of Borel sets.

We permit any one of the following hypotheses. In the last two, \(q(x)\) is a finite positive integer independent of the tested radius or finite set. A uniform bound is allowed. All partitions mentioned are Borel with cells contained in \(E\)-classes.

1. **Increasing union.** The hypothesis of Theorem A holds.
2. **Finite subsets.** There is a sequence \(P_t\) of partitions into finite cells such that, for every \(x\), each finite subset of its class meets at most \(q(x)\) cells for all sufficiently large \(t\).
3. **Balls.** For each integer \(r\ge1\) there are partitions \(P_{r,t}\) of finite integer diameter bound \(D(r,t)\) such that for every \(x\) the ball \(B(x,r)\) meets at most \(q(x)\) cells for all sufficiently large \(t\).

The sequences in conditions 2 and 3 need not increase. One can use the least admissible \(q(x)\), which is Borel by countably many tests. Under condition 1 put \(q(x)=1\).

**Theorem B.** Under any one of these hypotheses there is a Borel \(\lambda:X\to V\) such that
\[
          R=E\times {=^*}\quad\text{on }X\times V
\]
is hyperfinite on the saturation of
\[
                 U=\{(x,v):v\not\le^*\lambda(x)\}.
\]
For each \(x\) the complement of \(U_x\) is a countable union of compact sets in the product of the discrete topologies.

Theorem A follows by pulling back a finite exhaustion along the injection \(x\mapsto(x,b(x))\). Coherence and the first coordinate ensure that the inverse image of \(R\) is exactly \(E\). The saturation of (1) maps into the saturation of \(U\). The same proof therefore gives Corollary 1 under either partition condition.

## 3. Merging without looking ahead

Let \(J_j\) be the following finite relation on \(V\). Require equality past coordinate \(j\). In the first \(j\) coordinates identify values at most \(j\) with one another in each coordinate and keep larger values separate. These relations increase from equality to \(=^*\). Indeed any finitely many differences eventually lie within the tested prefix and below its cutoff.

Start with equality \(F_0\) on \(X\times V\). At step \(n\), the old finite class of \((x,v)\) is described by a finite set of pairs consisting of a point and a prefix of length \(n-1\). The unchanged tail of \(v\) is attached to each prefix. The set depends only on \(x\) and the original prefix. This assertion holds initially and will be preserved by the construction. Choose the least pair in a fixed Borel linear order and write \(p(x,v)\) for its point.

Let \(s=v|_{n-1}\). Denote by \(C\) the finite class of \(s\) under the prefix part of \(J_{n-1}\). For each \(n,C\) choose below a sequence \(Q_{n,C,t}\) of partitions into finite cells, indexed by \(t\ge0\). Define
\[
 \begin{aligned}
   (x,v)\ F_n\ (y,w)\quad\Longleftrightarrow\quad&
        v\,J_{n-1}\,w\ \text{ and }\\
   &p(x,v),p(y,w)\text{ share a cell of }Q_{n,C,v(n)} .
 \end{aligned}                                                   \tag{2}
\]
The first test makes both \(C\) and the digit \(v(n)\) common. Equality of cells within a parameter class defines an equivalence relation. Members of an old class share the representative and remain together. The new relation lies inside \(E\times J_{n-1}\).

A new class uses finitely many parameters and finitely many possible representative points. Each representative point together with a full representative parameter identifies a unique old class. Hence every new class is finite. The same rule on prefixes of length \(n\) describes it with the remaining tail merely attached. All choices are Borel by enumeration of \(E\)-classes and finite parameter changes. This proves the induction and ensures that the representatives at the next step can be computed before reading its new digit.

For each \(x,s\) form the finite set
\[
       A(x,s)=\{p(y,w):y\in B(x,n),\ w|_{n-1}\in C\}.             \tag{3}
\]
Under condition 1 restrict \(y\) further to \(L_n[x]\). Zero continuations suffice in (3). We need a Borel threshold \(h_x(s)\) such that
\[
 t>h_x(s)\ \Longrightarrow\
 A(x,s)\text{ meets at most }q(x)\text{ cells of }Q_{n,C,t}.     \tag{4}
\]

**Increasing union.** Use for \(Q_{n,C,t}\) the \(t\)-th partition of a finite exhaustion of \(L_n\) starting with equality. The projection of every \(F_n\)-class stays in one \(L_n\)-class. The old points are related to their representatives inside \(L_{n-1}\) or by equality at the first step. The new pairs of representatives are in \(L_n\). Thus the modified set (3) lies in \(L_n[x]\) and a sufficiently late level captures all of it.

**Finite subsets.** Use \(Q_{n,C,t}=P_t\). The set (3) is a finite subset of \([x]_E\) fixed before the choice of \(t\). The hypothesis applies directly.

**Balls.** Inductively bound the diameter of the projection of each old class by a number depending only on its starting prefix, beginning with zero. Let \(M\) be the maximum of these bounds over prefixes in \(C\). Use \(Q_{n,C,t}=P_{n+M,t}\). The set (3) lies in \(B(x,n+M)\), since the representatives are within \(M\) of the original points. A new diameter bound at the extended prefix is \(2M+D(n+M,t)\), by traveling through the representatives. In particular the radius \(n+M\) is fixed before reading \(t\).

In every case take the least nonnegative threshold in (4), a Borel integer by the countable tests.

## 4. Removing dependence on the past

**Lemma 2.** For the thresholds above there is a single Borel \(\lambda:X\to V\) such that \(v\not\le^*\lambda(x)\) implies
\[
                  v(n)>h_x(v|_{n-1})\quad\text{infinitely often}.
\]

**Proof.** Enumerate all finite prefixes as \(s_1,s_2,\ldots\). Starting with \(s_i\), allow a continuation at a node \(s\) only by digits \(0,\ldots,h_x(s)\). Every level is finite and nonempty. Let \(a_i(x,n)\) be the maximum possible digit at coordinate \(n\) in this tree, using the prescribed digit within \(s_i\). The maxima are Borel by finite recursion. Put
\[
                   \lambda(x)(n)=\max_{1\le i\le n}a_i(x,n).
\]
A sequence staying below its successive thresholds from some stage onward is a branch of one of the trees. If that tree has index \(i\), its digits are bounded by \(\lambda(x)(n)\) for every \(n\ge i\). This proves the contrapositive. \(\square\)

**Proof of Theorem B.** Set \(F=\bigcup_nF_n\). For \((x,v)\in U\) take any \(q(x)+1\) points \((y_i,w_i)\) in its \(R\)-class. Eventually all the \(y_i\) are in \(B(x,n)\), also in \(L_n[x]\) under condition 1. All the parameters eventually agree with \(v\) under \(J_{n-1}\). Choose one such late stage satisfying Lemma 2. The representatives in (3) meet at most \(q(x)\) cells by (4), so two of the given points merge by (2) and stay together. Thus this whole \(R\)-class contains only finitely many \(F\)-classes. No bound uniform across classes was used.

On the saturation of \(U\), enumerate the \(R\)-class of \(z\) starting with \(z\) and keep the first point of each \(F\)-class. Call the resulting finite set \(T(z)\). At level \(j\) relate two points by equality of the sets
\[
                         \bigcup_{a\in T(z)}F_j[a].
\]
These are Borel tests. The sets contain their base points and are finite subsets of one \(R\)-class. Equality therefore has finite classes. The next set is the \(F_{j+1}\)-saturation of the current one, so equality persists. For related points, the two finite lists pair off in \(F\). Once all those pairs have merged in \(F_j\), the sets agree. This exhausts the required restriction of \(R\).

Finally \(V\setminus U_x\) is the union, over all finite prefixes, of the compact sets prescribing that prefix and bounding each later digit by \(\lambda(x)\). \(\square\)

## 5. Capturing a positive part of a sample

Let a countable group \(G\) act by Borel automorphisms with orbit relation \(E\). Use the orbit metric from a proper integer length on \(G\), giving the \(i\)-th element of an enumeration and its inverse cost \(i\) and minimizing word cost. Group balls are finite. Let \(\mu_j\) be finitely supported probabilities on \(G\) with
\[
             \sup_{A\subseteq G}|\mu_j(Ah^{-1})-\mu_j(A)|
                     \longrightarrow0\quad\text{for each }h\in G.
\]
These are right Reiter probabilities. Write \(m_{j,x}\) for the image of \(\mu_j\) under \(g\mapsto gx\) on the full action. For example one can use uniform probabilities on right Følner sets in a countable amenable group.

**Corollary 3.** Suppose there are countably many hyperfinite Borel subrelations \(K_i\subseteq E\) such that on each orbit, for at least one \(i\),
\[
               \liminf_j\ \max_{C\in X/K_i}m_{j,x}(C)>0.            \tag{5}
\]
Then the conclusion of Theorem B holds. In particular Borel non-domination suffices for hyperfiniteness in this case.

**Proof.** Here are the details of the passage from (5) to condition 3 on countably many pieces, following Bounding, Section 2.1. For each \(i\), positive rational \(\beta\) and positive integer \(N\), let \(Y\) consist of the points where the maximum in (5) is at least \(\beta\) for every \(j\ge N\). These sets are Borel by finite sample tests and cover \(X\). The lower limit in (5) is constant on an orbit, since changing \(x\) to \(hx\) changes every class mass by at most the displayed translation error.

Fix a nonempty piece \(Y\) and choose an integer \(q\ge1\) with \(1/(q+1)<\beta\). For radius \(r\), choose \(j\ge N\) so late that the error for every \(h\) of length at most \(r\) is strictly less than \(\beta-1/(q+1)\). At \(y\in Y\) take \(p(y)=gy\) from the first sample address \(g\) naming a maximizing \(K_i\)-class. This is Borel and has finite fibers since only finitely many group moves are used.

Relate points of \(Y\) if their images under \(p\) are \(K_i\)-related. The resulting subrelation of \(E|Y\) is hyperfinite by pulling back a finite exhaustion, since the fibers are finite. For each \(x\in Y\) and \(y\in B(x,r)\cap Y\), the class named at \(y\) has mass greater than \(1/(q+1)\) under \(m_{j,x}\). At most \(q\) such classes exist. At time \(t\), use the last level at most \(t\) of the pulled-back exhaustion at which the class of the given point has diameter at most \(t\), starting with equality. All members of the chosen class agree on that level and every later class, so this is a partition. These partitions increase and exhaust the relation because every particular finite class eventually fits. The finitely many pairs in the ball therefore eventually see the same decisions as in the pulled-back relation. This proves condition 3 on \(Y\).

To combine the pieces, assign an orbit to the first \(Y\) it meets, a Borel test by enumeration. Apply Theorem B to each piece with its inherited metric. For \(x\) assigned to \(Y\), let \(a(x)\) be its first translate into \(Y\), and use \(\lambda_x=\lambda^Y_{a(x)}\). Any pair \((x,v)\) in \(U\) lies in the saturation of a successful pair \((a(x),v)\) from its assigned piece. Hyperfiniteness on that piece extends to its saturation. Indeed map \((x,v)\) to \((a(x),v)\), pull back the level-\(n\) finite relation on points using one of the first \(n\) moves and leave the rest singleton. Each fiber in use has size at most \(n\), and every related pair eventually joins. Combine these exhaustions on the disjoint assigned domains. This proves the claim. \(\square\)

## 6. Limits

The argument supplies one waiting function. It does not construct a coherent choice for every increasing union. Its compactness step requires a finite bound on bad next digits at each node. Even a small fraction of bad digits would not suffice for that step. For example, sequences whose \(n\)-th digit is always a multiple of \(2^n\) escape any prescribed countable union of compact sets by choosing the \(n\)-th digit outside the finite \(n\)-th projection of the \(n\)-th compact set.

The finite-index argument in Section 4 explains why a point-dependent finite overlap bound suffices. The application concerns a positive lower limit for fixed hyperfinite relations. The separate [finite deadline paper](../finite-deadlines/PAPER.md) asks for optimal capture by sequences of uniformly finite partitions.

## References

**[BJ]** Charles M. Boykin and Steve Jackson. [*Borel boundedness and the lattice rounding property*](https://doi.org/10.1090/conm/425/08121). Advances in Logic, Contemporary Mathematics **425** (2007), 113–126. Quoted from [CS].

**[CS]** Samuel Coskey and Scott Schneider. [*Cardinal characteristics and countable Borel equivalence relations*](https://arxiv.org/pdf/1103.2312v4#page=13). Definitions 1.2 and 4.6, Theorem 1.3 and pp. 2, 15 and 16.

**[FSV]** Joshua Frisch, Forte Shinko and Zoltán Vidnyánszky. [*Hyper-hyperfiniteness and complexity*](https://arxiv.org/pdf/2409.16445v2#page=4). Proof of Theorem 2.2.

**[K]** Alexander S. Kechris. [*Classical descriptive set theory*](https://doi.org/10.1007/978-1-4612-4190-4). Springer, 1995, Theorem 18.10.
