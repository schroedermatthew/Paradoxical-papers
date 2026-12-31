The goal is truth, not credit.

# Random increasing partitions of Borel graphs

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

We characterize strict Borel amenability of a bounded-degree Borel graph by increasing random Borel partitions into finite classes. At every vertex the probability that the class at stage \(n\) misses part of the ball of radius \(n\) is at most \(2^{-n}\). The partitions are Borel jointly in the outcome and the vertices. With this convention the result answers the first part of Question 7.2 of Elek and Timár. The proof replaces each possible center by copies indexed by distance, so that only finitely many vertices can use any one copy.

Under strict Borel amenability we also show that requiring Borel probability rows leaves the optimal variation unchanged at every prescribed support radius. An analogous finite optimization formula holds for random partitions of prescribed diameter. For the pointwise version of the question we give a necessary and sufficient condition in terms of a random bound on the convergence times of a single sequence of probability rows.

## 1. Introduction

Suppose that each vertex of an infinite path puts all its mass at the origin. Neighboring probability distributions agree perfectly. If we ask each vertex to select a point from its support and group vertices by their selections, we get one infinite class. The difficulty persists when every individual support is finite.

Here is one way around it. Replace the origin, as seen from a vertex \(x\), by \(L\) equally likely copies. Number them by the consecutive integers starting at the distance from \(x\) to the origin. Neighbors have at least \(L-1\) copies in common. A vertex using copy \(h\) lies within distance \(h\) of the origin, so the class selecting that copy is finite. We will apply this construction to every possible center and coordinate the choices across vertices.

Let \(G\) be a bounded-degree Borel graph on a nonempty standard Borel space \(X\). We write \(d\) for its path metric, taking the value \(\infty\) between components, \(B(x,r)\) for a closed ball and \(E\) for the relation of belonging to the same component. A **kernel** is a nonnegative Borel function \(p\) on \(E\) whose row \(p_x\) at \(x\) is a probability distribution on \([x]_E\). For \(xEy\) put

\[
 \partial p(x,y)=\sum_{z\in[x]_E}|p_x(z)-p_y(z)|.
\]

We use the terminology of Elek and Timár [ET, Definitions 1.1 and 7.1]. The graph is **strictly Borel amenable** if for every \(\epsilon>0\) there is a kernel with defect \(\partial p(x,y)<\epsilon\) on every edge. **Uniform Borel amenability** requires in addition that there be one finite radius \(S\), depending on \(\epsilon\), such that every \(p_x\) is supported in \(B(x,S)\). **Borel amenability** of \(E\) asks for a sequence of kernels whose defects tend to zero at each fixed pair in \(E\).

We identify a partition with its equivalence relation. A **finite relation** is a Borel subequivalence relation of \(E\) with finite classes. We never require the number of classes to be finite. A **random finite relation** \(J\) on a standard Borel probability space \((\Omega,\mathbb P)\) is a Borel subset of \(\Omega\times X\times X\) such that every section \(J^\omega\) is a finite relation. We often omit the superscript. Random sequences use a single probability space. An increasing sequence satisfies \(F_n^\omega\subseteq F_{n+1}^\omega\) for every outcome and every \(n\). We can always intersect the given equivalence relations with \(E\) without changing tests on related pairs.

**Theorem A.** The following conditions on \(G\) are equivalent.

1. The graph is strictly Borel amenable.
2. For every \(\epsilon>0\) there is a random finite relation that separates each edge with probability at most \(\epsilon\).
3. There are increasing random finite relations \(F_n\) such that for every \(x\in X\) and \(n\ge1\),
\[
             \mathbb P[B(x,n)\not\subseteq F_n[x]]\le 2^{-n}.
\]

In condition 2 one may ask for the whole ball of any prescribed radius to lie in one class with probability at least \(1-\epsilon\) at each vertex. The relation can be sampled with fair bits so that the class of a fixed vertex is determined by finitely many bits chosen before the outcome is known. In condition 3 one can arrange that for each \(n,x\) there is a finite set containing \(F_n^\omega[x]\) for every \(\omega\).

Elek and Timár define randomized hyperfiniteness by requiring increasing finite relations with uniformly bounded class diameters at each stage and separation probability at most \(1/n\) on every edge [ET, Definition 1.3]. Their Theorem 1 relates this to uniform Borel amenability. The first relaxation in their Question 7.2 drops the diameter bounds. Theorem A answers this part affirmatively with the joint measurability convention above. Indeed condition 3 implies the requested edge estimates, which in turn give condition 2. The probability-one set of outcomes exhausting a fixed component can depend on the component.

The equivalence of 1 and 2 is stated in [ET, Proposition 7.2]. Once one has jointly Borel partitions at separate scales, an intersection over all later scales makes the partitions increase. We include the details and give a direct proof of the single-scale statement. Besides the finite-class issue illustrated by the path, there is a sampling issue in the proof sketch in [ET, pp. 21–22]. Ordering a finite set by a random automorphism of the rooted binary tree need not make its maximum uniform. If one root branch contains one point and the other contains two, the lone point wins exactly when its branch is placed last. A fair exchange of the two branches gives this event probability \(1/2\). We obtain the disagreement bound of Angel and Spinka [AS, Proposition 6] by ordering finite sets of labels with multiplicities. A coloring reduces the family of probability rows used for this purpose to a countable family.

Section 3 compares finite and Borel optimization at fixed radii. In particular, strict Borel amenability together with Property A gives uniform Borel amenability. Section 4 treats the second relaxation of Question 7.2, in which the probabilities need only tend to zero separately on each edge. Section 5 shows how the conclusion can change under a weaker measurability convention.

**Formal verification.** The companion Lean project proves Theorems A–C, Lemma 1, Corollary 2, Propositions 3 and 4 and Example 5. The proofs use the finite orderings and compactness argument in Section 2 and the count of edges toward representatives in Section 5. The discussion of the unchecked claim in Section 4 is outside the verification. Lean checks the formal statements and does not read this text.

## 2. From probability rows to increasing partitions

### 2.1. The metric and Borel choices

We prove Theorem A in a form also useful for countable Borel equivalence relations. Let \(d\) be any Borel extended metric on \(X\) whose finite distances are integers and such that

\[
             M_r=\sup_{x\in X}|B(x,r)|<\infty
             \qquad (r\in\mathbb N).
\]

Here \(\mathbb N=\{0,1,\ldots\}\) and \(E=\{(x,y):d(x,y)<\infty\}\). We call \(E\) **u-amenable for \(d\)** if for every positive integer \(r\) and every \(\epsilon>0\) there is a kernel with defect below \(\epsilon\) on all pairs at distance at most \(r\) [NV, Definition 3.1]. For a graph as in Section 1 this is strict Borel amenability. Summing defects along a shortest path multiplies the edge bound by at most \(r\).

For this metric version of Theorem A, replace condition 1 by u-amenability for \(d\). In condition 2 require the separation bound for pairs at distance at most \(r\), for each prescribed \(r\) and \(\epsilon\).

We use the Lusin–Novikov theorem [K, Theorem 18.10]. A Borel relation between standard Borel spaces with countable sections admits a countable enumeration of each section by Borel partial functions. In particular its projection is Borel. This gives the Borel tests for finite paths in a locally finite graph and shows that the graph metric above is Borel. We can perform countable searches, take sums over classes by skipping repetitions, and take the least member of each nonempty finite set in a fixed Borel linear order. A Borel injection into the real line gives such an order. We also use a Borel binary code for the finite coloring tests. These arguments work in a product with any standard Borel parameter space, keeping the parameter fixed in a section.

### 2.2. A single partition

For \(t\ge0\) put

\[
                 \Phi(t)=\frac{t}{1+t/2}.
\]

For \(u,v\ge0\) we have \(\Phi(u)-\Phi(v)=(u-v)/((1+u/2)(1+v/2))\). Thus this increasing function is at most the identity and is 1-Lipschitz.

**Lemma 1.** Given a kernel \(p\), a positive integer \(r\) and \(\eta>0\), there is a random finite relation \(J\) such that

\[
   \mathbb P[(x,y)\notin J]
       \le \Phi(\partial p(x,y))+\eta
                       \qquad(d(x,y)\le r).
   \tag{1}
\]

For each \(x\), a fixed finite set contains all its possible classes in the sense that \(J^\omega[x]\) is a subset of that set for every \(\omega\). The class is determined by finitely many fair bits, with the positions of the bits depending only on \(x\). If \(p\) depends Borelly on an extra standard Borel parameter, the construction is jointly Borel in that parameter as well.

**Proof.** Put \(\delta=\min(1,\eta/12)\). Choose a positive integer \(k\) with \(2r\le\delta k\), and set \(L=k+2r\). We first spread each weight over several heights so that every possible choice can be shared by only finitely many vertices.

**Copies and colors.** For each nonnegative integer \(h\) give the vertices countably many Borel colors \(c_h\) separating distinct points at distance at most \(2h+r\). Indeed give each vertex the first finite specification of bits in a fixed enumeration satisfied by its binary code and by no other code in the ball. The search is Borel and terminates since the ball is finite.

For each \(z\) in the class of \(x\) assign the mass

\[
              \frac{p_x(z)}{L}
       \quad\text{to each }(h,c_h(z)),\qquad d(x,z)\le h<d(x,z)+L .
       \tag{2}
\]

At \(x\) a pair of height and color identifies at most one such center \(z\). For \(d(x,y)\le r\) a shared pair also identifies the same center at \(x\) and \(y\), by the choice of colors. The resulting countable probability row \(q_x\) is Borel. The center of a positive entry can be recovered by searching the finite ball of radius \(h\).

Write \(O(u,v)=\sum_i\min(u_i,v_i)=1-\|u-v\|_1/2\) for the overlap of probability rows. For each center the middle \(k\) heights used at \(x\) are also used at \(y\) whenever \(d(x,y)\le r\). Consequently

\[
  O(q_x,q_y)\ge\frac{k}{L}O(p_x,p_y)
               \ge 1-\partial p(x,y)/2-\delta .
  \tag{3}
\]

**Finite rational rows.** Choose a finitely supported rational probability row \(u_x\) supported on positive entries of \(q_x\) with \(O(u_x,q_x)\ge1-\delta\). Indeed keep a finite set carrying mass greater than \(1-\delta/2\), round its entries down to sufficiently fine multiples of a common fraction and normalize. Before normalization the retained mass exceeds \(1-\delta\), and normalization only increases the retained entries. Taking the first suitable rational row in a fixed enumeration makes the choice Borel. By (3) and the triangle inequality,
\(\|u_x-u_y\|_1\le\partial p(x,y)+6\delta\).

**A common choice.** For any finite family of these rational rows take a common denominator \(H\). Give row \(u\) the tickets \((i,j)\) with \(1\le j\le H u_i\), and order the union of all tickets uniformly. The row chooses the index of its first ticket. For rows \(u,v\) put \(D=\|u-v\|_1\). The first ticket of their union is uniform there. If it lies in the intersection the choices agree, so

\[
 \mathbb P[\text{different choices}]\le
  1-\frac{1-D/2}{1+D/2}=\Phi(D).
 \tag{4}
\]

This works simultaneously for the countable family as well. Form the compact metrizable product of the finite supports, one coordinate per rational row. In its compact space of probability laws each inequality (4) is closed because the event is clopen. Every finite collection holds under one law by the ticket argument, with remaining coordinates filled arbitrarily. Compactness gives a common law.

**Using finitely many bits.** Realize this law by a Borel function of one uniform number in the unit interval. For each row separately approximate its finite-valued coordinate by a function of a finite binary prefix, with error probability at most \(\eta/4\). To see this, take disjoint compact subsets of the coordinate fibers inside \([0,1)\) whose union misses measure less than \(\eta/4\). At a sufficiently fine dyadic level no interval meets two such compact sets. Give each interval the prescribed value when it meets one and any value in the support otherwise. Use the terminating binary expansion at dyadic points and give the endpoint 1 the bits of 0. These bits have the fair product law.

Decode the chosen index to its height and center. Define \(J\) by equality of these decoded labels. For the pairs under consideration, equality of indices implies equality of labels. The two approximations cost at most \(\eta/2\) in probability. Since \(\Phi\) is 1-Lipschitz and \(6\delta\le\eta/2\), (4) gives (1).

For each possible label at \(x\) all other vertices using that label lie in the finite ball about its center of the indicated height. The finitely many resulting balls contain all possible members of the class. Reading the choices throughout their union determines the entire class and uses only finitely many bits. All searches defining the rows and decoding the labels are Borel also with the extra parameter. The common law and prefix choices are fixed for the countable collection of rational rows. \(\square\)

### 2.3. Intersecting the tails

**Proof of Theorem A.** Assume u-amenability for \(d\). For given \(r\) and \(\epsilon\), take a kernel with defect less than \(\epsilon/(2M_r)\) at distance at most \(r\), and use Lemma 1 with \(\eta=\epsilon/(2M_r)\). Since \(\Phi(t)\le t\), summing (1) over \(y\in B(x,r)\) bounds the probability that the ball fails to lie in one class by \(\epsilon\). This gives condition 2 in the stronger form about balls, including the assertion about fair bits.

The pair estimates in condition 2 alone suffice to obtain the ball estimate by using error \(\epsilon/M_r\). Even edge estimates suffice. Use edge error \(\epsilon/(rM_r)\). If a pair at distance at most \(r\) is separated, at least one edge of a path of length at most \(r\) joining it is cut. Summing along that path gives the required pair bound. For each \(j\ge1\) choose a random finite relation \(J_j\) with

\[
        \mathbb P[B(x,j)\not\subseteq J_j[x]]
                          \le 2^{-j-1} \quad (x\in X).
\]

Use the countable product of the probability spaces and set

\[
                    F_n=\bigcap_{j\ge n}J_j .
 \tag{5}
\]

The relations are jointly Borel. They increase because one constraint is removed at each step. Each class of \(F_n\) is finite since it lies in a class of \(J_n\). If \(B(x,n)\) fails to lie in \(F_n[x]\), some \(j\ge n\) fails its ball test at \(x\). The sum of the error bounds is \(2^{-n}\). Independence is unnecessary for this estimate. Choosing the \(J_j\) by Lemma 1 gives the stated finite set of possible members at \(n,x\) from \(J_n\) alone. Membership in (5) can require infinitely many bits.

For the converse let \(R_n(\omega,x)\) be the least element of \(F_n^\omega[x]\) in the fixed Borel order. This is a jointly Borel function by finite selection. Let \(p_{n,x}\) be its law. Integrating the indicator of \(R_n(\omega,x)=z\) shows that the rows form a Borel kernel. At related \(x,y\) the representatives are equal whenever the points are together. Hence

\[
      \partial p_n(x,y)
              \le 2\mathbb P[(x,y)\notin F_n].
 \tag{6}
\]

Indeed the two point masses have distance either zero or two, and averaging cannot increase the bound. For \(d(x,y)\le r\) and \(n\ge r\) the right side is at most \(2^{1-n}\). This proves u-amenability for \(d\). For a single tolerance \(\epsilon\), the same representative argument applied to a partition with pairwise separation at most \(\epsilon/3\) gives defect at most \(2\epsilon/3\). \(\square\)

For a fixed \(x\), summability gives \(B(x,n)\subseteq F_n[x]\) eventually, almost surely. The union of its classes is then \([x]_E\). This argument allows a countable intersection over one component. An uncountable intersection over all \(x\) would require a separate argument.

## 3. Keeping the radius fixed

When the vertices have no measurability constraint, it can be easier to construct nearly invariant probability rows. We compare the two problems without enlarging the radius of support. We retain the metric assumptions of Section 2.

Fix positive integers \(r,S\). Let \(a(r,S)\) be the infimum of

\[
                   \sup_{d(x,y)\le r}\partial p(x,y)
\]

over all assignments of probability rows supported in \(B(x,S)\). Let \(a_B(r,S)\) use Borel assignments. For a finite nonempty set \(Y\subseteq X\), define \(a_Y(r,S)\) by taking only rows at \(x\in Y\) and testing only pairs from \(Y\). The row at \(x\) can still use the entire ambient ball \(B(x,S)\). This is a finite optimization problem.

There is a parallel problem for partitions. Let \(b_B(r,D)\) be the infimum, over jointly Borel random finite relations of class diameter at most \(D\), of

\[
              \sup_{d(x,y)\le r}\mathbb P[(x,y)\notin J].
\]

For a finite nonempty \(Y\), let \(b_Y(r,D)\) be the corresponding minimum over probability distributions on partitions of \(Y\) into sets of diameter at most \(D\). All distances are measured in \(X\). The extrema in the finite problems exist by compactness of finite products of probability simplices.

**Theorem B.** If \(E\) is u-amenable for \(d\), then for all positive integers \(r,S,D\),

\[
 \begin{aligned}
        a_B(r,S)&=a(r,S)=\sup_Y a_Y(r,S),\\
        b_B(r,D)&=\sup_Y b_Y(r,D),
 \end{aligned}
 \tag{7}
\]

where \(Y\) ranges over the finite nonempty subsets of \(X\).

**Proof.** Restricting a global assignment or a global random partition to \(Y\) gives the lower bounds by the corresponding finite optima. For the other direction choose \(\epsilon>0\). Use Theorem A to partition \(X\) by a random finite relation \(J\) that separates each pair of distance at most \(r\) with probability at most \(\epsilon\). We will use this auxiliary partition for both problems. Its own classes can have arbitrarily large diameters.

**Rows.** Fix \(t>\sup_Y a_Y(r,S)\). On each class \(C\) of \(J^\omega\) assign probability rows on the ambient balls \(B(x,S)\), \(x\in C\), so that every tested pair in \(C\) has defect below \(t\). Such a solution exists by the definition of the finite optimum.

Use the least member of \(C\) to enumerate the ambient component. Record the indices of the rows, the tested pairs of indices and the allowed column indices in each row. These finite lists are jointly Borel in the outcome and the point, and constant on \(C\). There are only countably many such finite problems. Choose one solution for each feasible problem and use it wherever that problem occurs. Reading back the solution gives jointly Borel rows \(p_x^\omega\). This coding allows columns outside \(C\).

The expected rows \(p_x=\mathbb E p_x^\omega\) are Borel and supported in \(B(x,S)\). For \(d(x,y)\le r\) use defect at most two on the event that \(J\) separates the pair. Thus

\[
       \partial p(x,y)
       \le\mathbb E\|p_x^\omega-p_y^\omega\|_1
       \le t+2\epsilon .
\]

Letting \(\epsilon\) tend to zero and then \(t\) decrease to the supremum proves the first line of (7).

**Partitions.** Now fix \(t>\sup_Y b_Y(r,D)\). For each class record the tested pairs and the pairs at distance at most \(D\), using the same enumeration. For each feasible finite problem fix a law on its admissible partitions giving separation probability below \(t\) to each tested pair. Such a law exists for every problem encountered here.

Take the countable product of these laws independently of \(J\). For each class use the coordinate indexed by its finite problem. This gives a jointly Borel refinement of \(J\). Conditional on the auxiliary outcome, a tested pair within one class has separation probability below \(t\). A tested pair in different classes stays separated. For every tested pair, averaging therefore gives separation probability at most \(t+\epsilon\). This proves the second line of (7) by the same limits. \(\square\)

### 3.1. Property A

For bounded-degree graphs we use the probability-row formulation of combinatorial Property A, namely \(\inf_S a(1,S)=0\). Summing along paths gives the corresponding assertion at every fixed test radius. By definition \(\inf_S a_B(1,S)=0\) means uniform Borel amenability.

**Corollary 2.** A bounded-degree Borel graph is uniformly Borel amenable if and only if it is strictly Borel amenable and has Property A.

**Proof.** Uniform Borel amenability gives both conditions by dropping, respectively, the support constraint and the measurability constraint. Under strict Borel amenability, Theorem B gives equality of the two infima at each support radius. Property A makes their infimum over the radii zero. \(\square\)

Compare [ET, Proposition 7.1], where finitely many Borel packings give a covering hypothesis. The argument for (7) works with an arbitrary jointly Borel law of finite partitions having sufficiently small separation probabilities. It preserves the ambient support balls even if the auxiliary classes are disconnected. For graphs with Property A, Question 7.3 of [ET] therefore reduces to whether Borel amenability implies strict Borel amenability in this class.

### 3.2. Quantitative comparison with bounded partitions

The following inequalities do not require amenability. They also give a finite sampling version when a common support radius is available.

**Proposition 3.** Under the metric assumptions of Section 2,

\[
 \begin{aligned}
        a_B(r,D)&\le 2b_B(r,D),\\
        b_B(r,2S)&\le \Phi(a_B(r,S)).
 \end{aligned}
 \tag{8}
\]

The second bound holds even if the infimum on its left is restricted to uniform draws from finite lists of Borel partitions.

**Proof.** For the first inequality take representative laws as in (6). The representative lies within distance \(D\) of the starting point.

For the second, fix \(\epsilon>0\) and take Borel rows \(p_x\) supported in \(B(x,S)\) with defect at most \(a_B(r,S)+\epsilon/2\) at distance at most \(r\). Put \(\delta=\min(1,\epsilon/8)\).

Color \(X\) with finitely many colors so distinct points at distance at most \(2S+r\) have different colors. Start with the countable coloring of Lemma 1 and a temporary color zero everywhere. Process the countable color classes in order, giving each vertex the least of \(M_{2S+r}+1\) colors currently absent from its ball of radius \(2S+r\). Each step is Borel, and at most \(M_{2S+r}\) colors occur on the ball. The later of two nearby vertices avoids the final color of the earlier one.

Record the row \(p_x\) by the colors of its support points. Each color identifies a unique such point. On this finite alphabet of size \(C\), choose a rational row supported on positive entries and having overlap at least \(1-\delta\) with the recorded row. As in Lemma 1 one can use denominator at most a fixed \(m>2C/\delta\) by rounding down to multiples of \(1/m\) and normalizing. Select the first suitable row in a fixed enumeration. Only finitely many rational rows can occur. Let \(H\) be the product of their denominators. Write \(u_x\) for the resulting row on colors. The two recorded rows at \(x,y\) have overlap at least that of \(p_x,p_y\), since combining columns cannot decrease overlap. Applying the triangle inequality twice, once for each rational approximation, gives \(2(1-O(u_x,u_y))\le \partial p(x,y)+4\delta\).

For every color \(c\) with \(u_x(c)>0\), give \(x\) the labels

\[
             (c,i),
                 \qquad 1\le i\le H u_x(c).
\]

There are \(H\) labels at \(x\). Choose a uniform ordering of the common finite alphabet and let \(x\) select the unique point of its support whose color occurs on its first label. Partition by equality of selected points. Each partition is Borel, and each class has diameter at most \(2S\).

When \(d(x,y)\le r\), the union of the support balls has diameter at most \(2S+r\). Shared labels thus come from identical points. Put \(\partial u(x,y)=2(1-O(u_x,u_y))\). The first label of the union lies in the symmetric difference with probability

\[
       \frac{H\,\partial u(x,y)}
            {H(1+\partial u(x,y)/2)}
       =\Phi(\partial u(x,y)).
\]

If it lies in the intersection, the two points select the same center. By the triangle inequality \(\partial u(x,y)\le a_B(r,S)+\epsilon/2+4\delta\le a_B(r,S)+\epsilon\). The 1-Lipschitz estimate for \(\Phi\) gives the desired bound as \(\epsilon\) decreases to zero. \(\square\)

## 4. When the convergence is pointwise

Let \(E\) now be any countable Borel equivalence relation on a nonempty standard Borel space \(X\). For a graph, convergence of the separation probabilities to zero on every edge implies the same convergence on every fixed pair in \(E\), by summing over one finite path. We may therefore formulate the pointwise question entirely in terms of \(E\).

Choose a metric \(d\) as in Section 2 with finite-distance relation \(E\). By Lusin–Novikov list the class of each point Borelly, allowing repetitions and filling missing entries with the point itself. Charge a move from \(x\) to a distinct class member \(y\) the larger of the first positive index at which \(x\) lists \(y\) and the first at which \(y\) lists \(x\). Use minimum total path cost, with the empty path allowed and infinite distance between classes. The cost is symmetric. For each bound the path test is Borel by searching over finite strings of indices. Radius-zero balls have size one. If radius-\(n\) balls have size at most \(M\), a radius-\((n+1)\) ball is contained in the union of the radius-\(n\) ball at its center and those at the first \(n+1\) listed points. Indeed every first step costs at least one. Thus \((n+2)M\) is a uniform bound at the next radius.

**Proposition 4.** Borel amenability of \(E\) is equivalent to the existence of a sequence of random finite relations \(J_n\) with

\[
                 \mathbb P[(x,y)\notin J_n]\longrightarrow 0
                           \qquad(xEy).
 \tag{9}
\]

Here the partitions may change freely between stages.

**Proof.** Given witnessing kernels \(p_n\), apply Lemma 1 at stage \(n\) with \(r=n\) and \(\eta=2^{-n}\), putting all stages on a common product space. For any fixed related pair the estimate applies for all sufficiently large \(n\), and its right side tends to zero. Conversely (6) applied separately at each stage gives witnessing kernels. \(\square\)

Passing to (5) requires more care now. An event at stage \(n\) of probability \(1/n\) can occur infinitely often almost surely, for example if the events are independent. To obtain increasing relations we will choose the kernel index at each vertex. The choice must be large enough for the row estimates and agree eventually at the two endpoints of each fixed pair.

### 4.1. A single function of waiting times

Let \(\mathcal N\) be the space of sequences of nonnegative integers indexed by \(n\ge1\), with its product Borel structure. Write \(u\le^*v\) for eventual coordinatewise domination and \(u=^*v\) for eventual equality. Say that \(f:X\to\mathcal N\) admits a **random bound** if there is a jointly Borel function \(g:\Omega\times X\to\mathcal N\) on a standard Borel probability space of outcomes satisfying

\[
 \begin{aligned}
  \mathbb P[f(x)\le^*g(\omega,x)]&=1 &&(x\in X),\\
  \mathbb P[g(\omega,x)=^*g(\omega,y)]&=1 &&(xEy).
 \end{aligned}
 \tag{10}
\]

The exceptional outcomes in these assertions may depend on \(x\) or on the pair \(x,y\). Requiring a deterministic Borel bound for every Borel \(f\) is the Borel boundedness condition of Boykin and Jackson. See [CS, Definition 1.2] for the explicit Borel requirement on the bound and [NV, Definition 3.11 and Proposition 3.12] for its use in hyperfiniteness.

Given a sequence \(p_j\), \(j\ge1\), witnessing Borel amenability, define \(f_p(x)(n)\) to be the least integer \(k\ge1\) such that

\[
   \partial p_j(x,y)\le 2^{-n}
        \quad\text{for all }j\ge k,\ y\in B(x,n).
 \tag{11}
\]

This is finite since the ball is finite, and Borel by countable tests.

**Theorem C.** The following statements are equivalent.

1. There exist increasing random finite relations \(F_n\) satisfying (9) in place of \(J_n\).
2. The relation \(E\) is Borel amenable and every Borel \(f:X\to\mathcal N\) admits a random bound.
3. Some sequence \(p_j\) witnessing Borel amenability has a random bound for the single function \(f_p\) of (11).

**Proof.** Assume 1. Proposition 4 gives Borel amenability. For any Borel \(f\) put

\[
        g(\omega,x)(n)=\max_{z\in F_n^\omega[x]}f(z)(n).
\]

The maxima are jointly Borel and dominate at every coordinate, since the classes contain their starting points. For a fixed pair in \(E\), increase and (9) imply that the two classes eventually agree almost surely. Thus (10) holds. This proves 2, which implies 3 by the preceding observation about \(f_p\).

Assume 3 and let \(g\) be the random bound. At stage \(n\), use at \(x\) the row of \(p_j\) with

\[
                    j=\max(1,g(\omega,x)(n)).
\]

These rows form a kernel depending Borelly on \(\omega\). Apply Lemma 1 with \(r=n\) and \(\eta=2^{-n}\) using extra fair bits. Call the resulting relation \(J_n\). Use a single product of the original probability space and the spaces of extra bits over all stages.

Fix \(xEy\). For almost every original outcome \(\omega\), at every sufficiently large \(n\) the chosen indices at \(x,y\) agree, their common value is at least \(f_p(x)(n)\), and \(d(x,y)\le n\). For each such \(\omega\), (11) and Lemma 1 bound the separation probability in the extra bits by \(2^{1-n}\) at all those stages. The sum of these probabilities is finite, including the finitely many earlier terms. Therefore the extra bits almost surely produce only finitely many separations of \(x,y\). Integration over \(\omega\) gives the same conclusion in the product space. This order of the argument allows the first good stage to depend on \(\omega\).

Use (5) for these \(J_n\). The increasing finite relations obtained in this way eventually contain the fixed pair almost surely. Thus they satisfy 1. \(\square\)

The criterion is independent of the auxiliary metric, by condition 1. Under u-amenability for the chosen metric the kernels may be chosen in advance with defect at most \(2^{-j}\) on pairs at distance at most \(j\), so \(f_p(x)(n)\le n\). In general the missing implication for the second part of [ET, Question 7.2] is whether Borel amenability alone supplies the random bound in condition 3 for connectedness relations of bounded-degree Borel graphs.

**An unchecked claim.** By the theorem of Connes, Feldman and Weiss, a Borel amenable relation is hyperfinite on a conull Borel set for every Borel probability [ET, p. 5]. A preprint of Slutsky [Sl, Theorem 1.1] claims the converse. If this is right, the second part of Question 7.2 concerns exactly the bounded-degree Borel graphs whose connectedness relation has this property. The deposit record of the preprint describes its text as primarily AI-generated and says that no human has checked it. We do not use the claim.

## 5. The role of joint measurability

The converse from partitions to kernels uses joint measurability in (6). The following example also shows why the hypothesis of Theorem B matters. We first construct a gap between finite and Borel optimization. Then we show what can go wrong if one allows an arbitrary probability space, Borel relations at each outcome and measurable events for individual pairs.

**Example 5.** There is a four-regular Borel forest for which, for every \(n\ge1\),

\[
   \sup_Y b_Y(1,2^{n+1})\le 2^{-n},
   \qquad b_B(1,2^{n+1})\ge 1/2.
 \tag{12}
\]

Under the weaker convention just described, the same forest admits increasing finite relations of diameters at most \(2^{n+1}\) cutting each fixed edge with probability \(2^{-n}\) at stage \(n\).

**Proof.** Let \(\Gamma\) be the free group on two generators and \(S\) the set of these generators and their inverses. Give \([0,1]^\Gamma\) the product \(\mu\) of Lebesgue probabilities and use the action \((gx)(v)=x(vg)\). Its free part \(X\) is Borel and conull. Indeed a fixed point of \(g\ne1\) has equal coordinates at \(1\) and \(g\), a null event. The graph of the four moves on \(X\) consists of trees.

**The Borel lower bound.** Given a jointly Borel random finite relation \(J\) inside the orbit relation, choose the least representative of each class. For \(s\in S\) let \(A_s\) be the event in the product of the random space and \(X\) that \(sx\) is closer than \(x\) to the representative of \(x\). This event is Borel, since distances are Borel. At most one neighbor of a vertex can be closer to a given point of a tree. Thus \(\sum_s\mathbb P(A_s)\le1\), where the probability includes \(x\) with law \(\mu\).

If \(x\) and \(sx\) are joined, they have the same representative. One endpoint of this edge is closer to it than the other. Invariance of \(\mu\) therefore gives

\[
 1\le\int_X\mathbb P[(x,sx)\notin J]\,d\mu(x)
                     +\mathbb P(A_s)+\mathbb P(A_{s^{-1}}).
 \tag{13}
\]

Summing over the four moves gives total integrated cut probability at least two. This proves the lower bound in (12) for every diameter bound. It also rules out pointwise amenability, since the relations in Proposition 4 would make all four integrals tend to zero by bounded convergence.

**The finite upper bound.** Choose one root in every component by ordinary choice. Take independent fair bits \(\xi_j\), \(j\ge0\), and put \(U_n=\sum_{j=0}^{n-1}2^j\xi_j\). In each tree delete an edge when its deeper endpoint has depth congruent to \(U_n\) modulo \(2^n\). The retained components increase with \(n\), since \(U_{n+1}\) reduces to \(U_n\). Each component has a shallowest vertex and extends fewer than \(2^n\) levels below it. Its diameter is at most \(2^{n+1}\), and it is finite. An edge is cut with probability \(2^{-n}\). Restrict these partitions to any fixed finite \(Y\). Their laws are well defined since only finitely many depths and residues are tested there. This proves the other inequality in (12).

**Measurability for individual pairs.** Let \(\mathcal D\) consist of the countable subsets of \(X\). For each countable \(A\subseteq X\) set

\[
                    T_A=\{D\in\mathcal D:A\subseteq D\}.
\]

Give probability one to sets containing some \(T_A\) and probability zero to sets disjoint from some \(T_A\). These alternatives are disjoint, since \(T_A\cap T_B=T_{A\cup B}\) is nonempty. They define a countably additive probability on the resulting sigma algebra. Indeed the zero sets are closed under countable unions by taking a countable union of the indexing sets, and the one sets are their complements.

Take the product with the fair bits above. For an outcome \(D\), restrict each of the rooted partitions to \(D\) and put each remaining vertex in a singleton. Each outcome gives Borel relations since all nonsingleton classes are confined to a countable vertex set. For distinct vertices of the same tree the pair event tests membership of both vertices in \(D\) and the finitely many depths along their connecting path against \(U_n\). Vertices of different trees never join. Each fixed pair belongs to \(D\) with probability one, so the cut probability for each edge is still \(2^{-n}\). The relations increase and the diameter bounds persist under restriction. \(\square\)

The example concerns a change in the measurability hypotheses. In Theorem A one probability space and jointly Borel relations suffice even when no common bound on the class diameters is available.

## 6. Sources and scope

The proofs use Lusin–Novikov enumeration, finite random orderings and compactness of probability laws. The bound in Section 2 also follows for a finite family from the coupling in [AS]. The pointwise argument takes its choice of convergence times from the deterministic argument in [NV, Proposition 3.12]. Theorem A is proved here without assuming the one-scale assertion of [ET, Proposition 7.2].

## References

**[AS]** Omer Angel and Yinon Spinka, [*Pairwise optimal coupling of multiple random variables*](https://arxiv.org/abs/1903.00632v2), arXiv:1903.00632v2 (2021), Section 2.2, Proposition 6.

**[CS]** Samuel Coskey and Scott Schneider, [*Cardinal characteristics and countable Borel equivalence relations*](https://arxiv.org/abs/1103.2312v4), arXiv:1103.2312v4 (2016), Definition 1.2.

**[ET]** Gábor Elek and Ádám Timár, [*Uniform Borel amenability*](https://arxiv.org/abs/2408.12565v5), arXiv:2408.12565v5 (2026), Definitions 1.1, 1.3 and 7.1, Propositions 7.1 and 7.2, Questions 7.2 and 7.3.

**[K]** Alexander S. Kechris, [*Classical descriptive set theory*](https://doi.org/10.1007/978-1-4612-4190-4), Graduate Texts in Mathematics **156**, Springer, 1995, Theorem 18.10.

**[NV]** Petr Naryshkin and Andrea Vaccaro, [*Hyper-u-amenability and hyperfiniteness of treeable equivalence relations*](https://doi.org/10.1017/fms.2026.10171), Forum of Mathematics, Sigma **14** (2026), e29, 1–18.

**[Sl]** Konstantin Slutsky, [*Measure-hyperfiniteness and Borel amenability of countable Borel equivalence relations*](https://hexagonmath.org/2612.00062v1), Hexagon 2612.00062v1, 1 December 2026, Theorem 1.1.
