The goal is truth, not credit.

# Subexponential path growth and finite Borel ranks

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

Let a Borel directed graph have no directed cycles and finitely many incoming and outgoing edges at each vertex. We characterize when there is a sequence of finite-range Borel integer functions eventually increasing strictly across each edge. Such ranks exist exactly when there is a countable list of Borel costs with the following property. Every nonempty subset of a component contains a vertex where, for one listed cost and one direction, the number of path prefixes extendible forever inside the subset under a cost bound grows subexponentially. The same vertex, cost and direction must work for every bound. The growth rate can vary from point to point.

The proof predicts the next vertex from a weighted count of continuations. Sparse sets of markers catch all paths on which the prediction makes sufficiently few errors. To let the successful test vary we repeatedly remove every vertex passing some test. We prove that this process ends at a countable stage by making finitely many choices at a time, preserving the possibility of continuing to arbitrarily late stages. Subdivisions of the free-group shift show that no fixed positive exponential rate suffices, even with at most two incoming and two outgoing edges.

## 1. Which paths must branch?

Consider a directed graph in which at each step we can choose between two moves. Suppose we seek integer labels that strictly increase along every edge. One finite set of labels cannot suffice in the presence of an infinite path. Instead use a sequence of finite sets of labels. Each edge must eventually see a strict increase and keep seeing it, with its own starting time.

For example, on the successor graph of \(\mathbb N\) no single finite-range function increases on every edge. Strict increase would make it injective. A sequence of finite-range functions can do the job, as will follow by taking the vertex itself as its cost in Theorem A. We want a criterion for graphs in which many different paths can leave a vertex. Our test counts how many choices remain possible along paths whose costs stay bounded.

### 1.1. The criterion

Let \(X\) be a standard Borel space and \(G\subseteq X\times X\) a Borel directed graph with no directed cycles. Assume that both the incoming and outgoing neighbor sets of each vertex are finite. We impose no common degree bound. A component is a connected component after ignoring orientations. Write \(x\to_+y\) for \((x,y)\in G\) and \(x\to_-y\) for \((y,x)\in G\). A path in a direction \(\sigma\in\{+,-\}\) follows \(\to_\sigma\) throughout. We count sequences of vertices, so different names for the same edge count once.

We seek Borel maps \(u_n:X\to\mathbb Z\), each with finite range, satisfying

\[
       x\to_+ y\quad\Longrightarrow\quad
       u_n(x)<u_n(y)\text{ for all sufficiently large }n .          \tag{1}
\]

We call such a sequence **eventual ranks**. The threshold in (1) can be taken common to all edges leaving a given vertex, since there are finitely many.

A cost is a Borel map \(w:X\to\mathbb N\), where \(0\in\mathbb N\). Fix a subset \(A\subseteq X\), a direction \(\sigma\) and a cost \(w\). For an integer cap \(i\ge1\), let \(D_i\) consist of the points starting an infinite path in that direction inside \(A\cap\{w\le i\}\). Write \(N_{i,n}(x)\) for the number of \(n\)-edge paths from \(x\) inside \(D_i\), setting it to zero outside \(D_i\). At length zero it is the indicator of \(D_i\). These are exactly the prefixes extendible to infinite paths under the cap. Indeed every suffix of an infinite path satisfies the same bound, and a path in \(D_i\) can continue from its last vertex.

We say the test for \(w,\sigma\) **succeeds** at \(x\in A\) inside \(A\) when

\[
       \text{for every }i\ge1,\qquad
       \limsup_{n\to\infty}
           \frac{\log_2(1+N_{i,n}(x))}{n}=0 .                       \tag{2}
\]

**Theorem A.** The following conditions are equivalent.

**(a)** The graph admits eventual ranks.

**(b)** There is a cost unbounded on every infinite forward path.

**(c)** There is a nonempty countable list of costs such that every nonempty subset \(A\) of a single component contains a point where some listed cost and some direction pass (2) inside \(A\).

The list in (c) is chosen once for the graph. The point, cost and direction may all depend on \(A\), and the cap comes last. No Borel way of making those three choices from \(A\) is assumed. Each component is countable by local finiteness. In particular, all subsets tested in (c) are Borel.

An immediate consequence is that pointwise subexponential growth of all forward path counts suffices. Indeed the constant cost zero works, since restriction to any subset can only decrease the counts. It suffices even to count just extendible prefixes.

In the opposite direction, if (1) fails, every nonempty countable list of costs has a common witness to failure. There is one nonempty subset of a component in which at every vertex, for every listed cost and each direction, some cap and some rational \(\lambda>1\) give at least \(\lambda^n\) extendible prefixes at infinitely many lengths \(n\). Indeed the negation of (c) gives such a subset with all tests failing. For each failure there are a cap and a \(\delta>0\) with \(1+N_{i,n}\ge 2^{\delta n}\) infinitely often. Choose a rational \(1<\lambda<2^{\delta/2}\). When \(\delta n\ge 2\) we have \(2^{\delta n}\ge 2\lambda^n\), which absorbs the extra one. Neither the cap nor \(\lambda\) needs to be uniform.

**Theorem B.** For each positive integer \(K\) there is an acyclic Borel directed graph of in-degree and out-degree at most two without eventual ranks, in which every vertex starts at most

\[
                             2^{\lceil n/K\rceil}                   \tag{3}
\]

paths of length \(n\) in each direction. Thus replacing the zero in (2) by an upper bound of any fixed positive size gives a false implication.

### 1.2. Proof plan and Borel conventions

Section 2 proves the equivalence of (a) and (b). A cost as in (b) passes (2) everywhere in the forward direction, even after restricting the domain. The main issue is how to return from (c) to (a).

Sections 3 and 4 treat a Borel domain on which one test works at every point. The essential estimate is a bound on the number of prediction errors with a term depending on the starting point. A path can leave and reenter the capped domain many times. We charge the starting term of each new visit to the point just before the visit. Section 5 proves that the graph can be split into countably many Borel pieces of this kind in an order respecting the edges. Section 6 proves Theorem B. Section 7 explains the original two-move problem and separates (1) from hyperfiniteness.

We use the finite-section case of Lusin–Novikov [T] to list neighbors by countably many partial Borel functions. A list may contain repetitions. Count a neighbor only at its first occurrence, a Borel condition. This gives Borel tests for finite paths under a cap in any Borel domain \(A\). Membership in \(D_i\) amounts to existence of such paths at every finite length. Indeed, when lengths are unbounded, at least one of the finitely many successors has unbounded remaining lengths. Iterating this observation produces an infinite path. Thus \(D_i\) is Borel. On this set \(N_{i,0}=1\), and \(N_{i,n+1}\) is the sum of \(N_{i,n}\) over the successors in \(D_i\), by partitioning paths according to their first step. These counts are Borel in either direction.

**Formal verification.** The [Lean proofs](lean/README.md) cover Theorems A and B, Lemmas 1, 2 and 4–8, Propositions 3 and 10 and Corollary 9. The text and formalization use the same arguments for these results. Lean checks formal statements and proofs. It does not read this text or check the historical discussion.

## 2. Costs and ranks

**Lemma 1.** On any Borel domain with the induced graph, eventual ranks in a fixed direction exist exactly when some Borel cost is unbounded on every infinite path in that direction.

**Proof.** Fix the direction. Given ranks, take the least positive time \(w(x)\) from which every outgoing edge at \(x\) has a strict increase at every later time. This is a finite Borel function by the neighbor enumeration and (1). A path with \(w\le i\) throughout would increase strictly forever in the finite range at time \(i\).

Conversely suppose we have such a cost \(w\). Write \(R_j(x)\) for the maximum number of vertices in a path starting at \(x\) within \(\{w\le j\}\), with zero outside. These integers are finite by finite branching and are Borel by the path tests. Set

\[
                      c(x)=\max\{w(x),R_{w(x)}(x)\}.
\]

In any finite path inside \(\{c\le m\}\), find the first occurrence of the largest \(w\)-value on that path. The suffix from there has at most \(m\) vertices by the definition of \(c\). In the remaining prefix the largest \(w\)-value has strictly decreased. At most \(m+1\) such cuts exhaust the path, so its length in vertices is at most \(m(m+1)\).

Let \(u_m\) be minus the maximum length in vertices starting at each point inside \(\{c\le m\}\), and zero outside. Its range is finite. Prefixing any internal edge to a longest path from its endpoint proves strict increase on that edge. Both endpoints of any given edge eventually lie in this domain. \(\square\)

In particular, the ranks in Theorem A can always be taken in \([-m(m+1),0]\) at time \(m\). This bound gives no control on when a particular edge starts succeeding.

## 3. Predicting the next vertex

We first give a way to mark a sparse subset of prescribed vertices along the rays of a single Borel map. Different rays can merge.

**Lemma 2.** Let \(P:Y\to Y\) be Borel on a standard Borel space, with no repeated vertex on any forward ray and at most \(d\) preimages per vertex. Given \(L\ge2\), there is an integer \(J=J(d,L)\) such that for any Borel \(S\subseteq Y\) there is a Borel \(M\subseteq S\) with the following properties.

**(i)** From every point of \(S\), some vertex at offsets \(0,\ldots,J\) along \(P\) lies in \(M\).

**(ii)** Every segment of \(n\) consecutive vertices along \(P\) contains at most \(n/L+2\) points of \(M\).

**Proof.** Join two vertices in an undirected graph if one is between one and \(L\) iterates ahead of the other. There is a proper Borel coloring with

\[
                  r=1+\sum_{\ell=1}^L(1+d^\ell)
\]

colors. Indeed the degree is at most \(r-1\). Inject \(Y\) Borelly into binary sequences using a countable separating family. Enumerate the finite specifications of bits. At each vertex use the first specification it satisfies that no neighbor satisfies. There is one, since a single bit distinguishes the vertex from each given neighbor and the neighbor set is finite. The choice is Borel and vertices making the same choice are independent. Give all vertices temporary color zero. Process these independent sets in order, assigning each vertex the first of the \(r\) colors currently absent from its neighbors. Its color then stays fixed. On each edge the later endpoint avoids the final color of the earlier one. Each step is Borel, and so is the resulting coloring.

Call a point a center if the color at offset \(L\) is strictly least among the colors at offsets \(0,\ldots,2L\) along its ray. Two centers on a ray must be more than \(L\) steps apart, since otherwise each would require its middle color to be smaller than the other's.

There is a center within \(J=2rL\) steps from every starting point. Begin at offset \(rL\) and move to any lower color within \(L\) positions on either side as long as possible. Each move decreases the color, so the terminal offset lies between \(L\) and \((2r-1)L\). The neighboring colors within distance \(L\) differ from the terminal color by properness. Subtracting \(L\) from the terminal offset gives a center.

Mark a point of \(S\) if it is the last point of \(S\) up to and including the next center, counting a center at the point itself. This is a finite Borel test. Starting in \(S\), the last available point through that center is marked. Distinct marks on a ray have distinct next centers. For a segment of \(n\) vertices, the offsets of its centers give distinct quotients on integer division by \(L\), hence at most \(n/L+1\) centers. At most one center beyond the segment can be the next one for a mark in it. \(\square\)

### 3.1. The cost of a wrong prediction

Fix a Borel domain \(A\), a direction and one cost for which (2) holds at every point of \(A\). We write \(x\to y\) for an edge in this direction. Replace the cost at each point by the larger of its value and the number of incoming edges. This Borel change can only decrease the counts in (2). Use \(w,D_i,N_{i,n}\) for the modified cost and the associated tests.

Every vertex in \(D_i\) now has at most \(i\) predecessors there. This bounds the fibers of any predictor following edges in \(D_i\). The number of successors need only be finite.

Choose constants before defining the predictors. Put

\[
        C_0=1,\qquad C_i=2C_{i-1}(1+4i) \quad(i\ge1).
\]

For each \(i\) write \(C=C_{i-1}\). Choose an integer \(L_i>4iC+2\), take \(J_i=J(i,L_i)\) from Lemma 2 and put \(\varepsilon_i=1/(8iC(J_i+1))\). These choices give

\[
        iC(1/L_i+2\varepsilon_i)\le\tfrac12,\qquad
        2iCJ_i\varepsilon_i\le1.                                    \tag{4}
\]

On \(D_i\) set

\[
         h_i(x)=\sum_{n\ge0}2^{-\varepsilon_i n}N_{i,n}(x),
         \qquad H_i(x)=\log_2 h_i(x).
\]

The series is finite at each point by (2), since eventually \(N_{i,n}(x)\le 2^{\varepsilon_i n/2}\). It is Borel and at least one. Extend \(H_i\) by zero outside \(D_i\). Every vertex of \(D_i\) has a successor in \(D_i\). Choose \(P_i(x)\) to maximize \(h_i\) among such successors, using the first in the enumeration for ties. This defines a Borel map on \(D_i\), with no repetitions on its rays by acyclicity.

Partitioning prefixes by their first edge gives

\[
                h_i(x)=1+2^{-\varepsilon_i}
                    \sum_{x\to y,\ y\in D_i}h_i(y).
\]

On an edge within \(D_i\), the value of \(H_i\) increases by at most \(\varepsilon_i\). If the edge goes to a vertex other than \(P_i(x)\), that vertex contributes at most half the sum, since the chosen one contributes at least as much. Thus

\[
       H_i(y)-H_i(x)\le
               \varepsilon_i-\mathbf 1_{\{y\ne P_i(x)\}} .
\]

Summing this inequality, a segment of \(s\) edges within \(D_i\) starting at \(z\) has at most

\[
                         \varepsilon_i s+H_i(z)                     \tag{5}
\]

incorrectly predicted edges. We used nonnegativity of the final value. The starting term need not have any common bound.

### 3.2. Entering a capped domain

Let \(Y=\bigcup_{i\ge1}D_i\). Every infinite \(w\)-bounded path lies entirely in \(Y\), by considering its suffixes. On \(Y\) put \(k(x)=\min\{i:x\in D_i\}\) and

\[
 \begin{aligned}
 g(x)=\max\big(&\{k(x)\}\ \cup\\
           &\{\lceil H_i(y)\rceil:1\le i<k(x),\
                         x\to y,\ y\in D_i\}\big).
 \end{aligned}                                                        \tag{6}
\]

This is a finite positive Borel integer, using only finitely many caps and successors at each vertex. The domains \(D_i\) increase. Therefore \(g(x)\le i\) implies \(x\in D_i\). Moreover for every entrance \(x\to y\) from \(Y\setminus D_i\) into \(D_i\) we have \(i<k(x)\), so \(H_i(y)\le g(x)\). This inequality controls the starting term in (5) whenever the path begins a new visit.

## 4. One cost that every infinite path must exceed

**Proposition 3.** If (2) holds throughout a Borel domain for one cost and one direction, there is a Borel cost on that domain unbounded on every infinite path in that direction. In particular it admits eventual ranks in that direction.

**Proof.** Continue with the notation of Section 3. Starting with \(U_0=\varnothing\), at step \(i\) use Lemma 2 for \(P_i\) on \(D_i\), with spacing \(L_i\) and available set

\[
                 S_i=\{x\in Y:g(x)\le i\}\setminus U_{i-1}.
\]

Indeed \(S_i\subseteq D_i\). Call the marked set \(M_i\) and put \(U_i=U_{i-1}\cup M_i\). The sets \(M_i\) are pairwise disjoint and \(U_i\subseteq D_i\). If \(D_i\) is empty there is nothing to mark.

**How much remains available.** Consider the first \(n\) vertices \(\pi=(x_0,\ldots,x_{n-1})\) of an infinite \(w\)-bounded path. It lies in \(Y\). Put

\[
             B_i(\pi)=\sum_{\substack{j<n\\x_j\notin U_i}}g(x_j).
\]

We claim that there are finite nonnegative Borel functions \(F_i\) on \(Y\) such that

\[
                   n\le C_iB_i(\pi)+F_i(x_0) .                       \tag{7}
\]

The estimate allows exits from \(D_i\) and arbitrary values of \(g\). At step zero take \(F_0=0\), since \(g\ge1\).

To pass from \(i-1\) to \(i\), consider the excess of the number of marks over the allowance of \(1/L_i\) per vertex along the predicted path. For \(x\in D_i\) put

\[
 V(x)=\sup_{s\ge 0}\left(
 \sum_{j<s}\mathbf 1_{M_i}(P_i^j x)-s/L_i\right).
\]

The empty segment and Lemma 2(ii) give \(0\le V\le 2\). Including the initial point of a run gives
\(\mathbf 1_{M_i}(x)+V(P_i x)-V(x)\le 1/L_i\).
Put \(W=V+2H_i\) on \(D_i\) and zero elsewhere. On each edge \(x\to y\) of our path,

\[
 \mathbf 1_{M_i}(x)+W(y)-W(x)
 \le 1/L_i+2\varepsilon_i+4g(x)\mathbf 1_{Y\setminus U_i}(x).
\]

Indeed on a correctly predicted edge use the bound on \(V\) along the run and the score inequality before (5). On a wrong edge inside \(D_i\), replacing \(V(P_i x)\) by \(V(y)\) costs at most two, paid for by the drop of two in the doubled score estimate. An exit from \(D_i\) only lowers the left side compared with the predicted edge. At \(x\notin D_i\) there is no mark and \(x\notin U_i\). For an entrance, (6) gives \(W(y)\le 2+2g(x)\le 4g(x)\).

Sum over the first \(n\) edges. The initial allowance is \(W(x_0)\le 2+2H_i(x_0)\), and \(W(x_n)\ge0\). Thus, writing \(a_i\) for the number of marks from \(M_i\) on the segment,

\[
       a_i\le (1/L_i+2\varepsilon_i)n
                        +4B_i(\pi)+2+2H_i(x_0).                       \tag{8}
\]

We retain the starting allowance even when the initial point lies outside \(D_i\). Since \(g\le i\) on \(M_i\), we have \(B_{i-1}(\pi)\le B_i(\pi)+ia_i\). Use the induction hypothesis, (8) and (4) with \(C=C_{i-1}\) to get

\[
 \begin{aligned}
 n &\le CB_i(\pi)+Cia_i+F_{i-1}(x_0)\\
   &\le C(1+4i)B_i(\pi)+n/2\\
   &\qquad +2Ci(1+H_i(x_0))+F_{i-1}(x_0).
 \end{aligned}
\]

Moving \(n/2\) to the left proves (7) with the chosen \(C_i\) and \(F_i=2F_{i-1}+4Ci(1+H_i)\).

**Why a bounded path meets a mark.** Fix an infinite \(w\)-bounded path in \(Y\) with \(g\le i\) throughout. Among its first \(n\) vertices, (7) at stage \(i-1\) gives at least

\[
                     \frac{n-F_{i-1}(x_0)}{iC_{i-1}}
\]

positions in \(S_i\), since each unmarked position contributes at most \(i\) to the sum. If the path avoids \(M_i\), each of these positions must have an incorrect prediction among the next \(J_i\) edges by Lemma 2(i). Each such edge can account for at most \(J_i\) starting positions. The path lies in \(D_i\), so applying (5) to the first \(n+J_i\) edges bounds the number of available positions above by

\[
                     J_i\big(\varepsilon_i(n+J_i)+H_i(x_0)\big).
\]

The two bounds imply

\[
 n\le i C_{i-1}J_i\varepsilon_i n+
 i C_{i-1}J_i(\varepsilon_i J_i+H_i(x_0))+F_{i-1}(x_0).
\]

By (4) the coefficient of \(n\) is at most \(1/2\). Taking \(n\) larger than twice the remaining terms gives a contradiction. Hence the path meets \(M_i\).

**The new cost.** Let \(m(x)=i\) on \(M_i\), with value zero elsewhere. This is well defined and finite by disjointness. On \(Y\) put

\[
                     b(x)=\max\{w(x),g(x),m(x)\},
\]

and use the same maximum off \(Y\), taking \(g=1\) there. Any infinite path on which \(b\) is bounded would be \(w\)-bounded and so lie in \(Y\). It would then be \(g\)-bounded and meet \(M_i\) for every \(i\) above that bound. This contradicts boundedness of \(m\) on the path. Lemma 1 now gives the ranks. \(\square\)

## 5. When the successful test varies

We prove (c) implies (a) in Theorem A. A task is a pair consisting of a listed cost and a direction. We need a decomposition of \(X\) into countably many Borel pieces with one task working everywhere on each piece. We also need an order on the pieces that respects all edges going between them. Both requirements enter the construction.

### 5.1. Removing all successful points

Write \(P_q(x,A)\) when task \(q\) passes (2) at \(x\) inside \(A\). We use the same formula off \(A\), where all counts vanish.

**Lemma 4.** For Borel \(A\) the predicate \(P_q(x,A)\) is Borel in \(x\). If \(D\subseteq A\), success inside \(A\) implies success inside \(D\). For an edge \(x\to_\sigma y\) of the chosen direction with \(x\in A\),

\[
             P_q(x,A)\ \Longrightarrow\ P_q(y,A).                   \tag{9}
\]

**Proof.** A test fails exactly when some cap \(i\ge1\) and integer \(k\ge0\) satisfy

\[
   \frac{\log_2(1+N_{i,n}(x))}{n}\ge \frac{1}{k+1}
       \quad\text{for arbitrarily large positive } n.
\]

This is Borel by Section 1.2. Restricting the domain only reduces counts. For (9), prepend \(x\) to every extendible prefix from \(y\), increasing the cap from \(i\) to \(\max(i,w(x))\). Distinct prefixes remain distinct and the length goes from \(n\) to \(n+1\). For positive \(n\), the normalized logarithm at \(y\) is bounded by twice the corresponding one at \(x\) with these new parameters. This proves the implication. \(\square\)

Set \(K_0=X\), take intersections at limits, and at each successor remove all points where any task succeeds in the current domain. Thus

\[
 K_{\xi+1}=\{x\in K_\xi:\text{ for every task }q,\
                      P_q(x,K_\xi)\text{ fails}\}.                  \tag{10}
\]

Equivalently \(x\in K_\xi\) just when each task fails there in every \(K_\beta\) with \(\beta<\xi\). The domains decrease, and each countable stage is Borel by Lemma 4. We need one countable stage by which every component is empty. The difficulty is that the surviving vertices and even their components could change with the stage.

### 5.2. Choosing one point and all its witnesses

We first prove a general fact allowing countably many requests for witnesses at one parameter value. A request can introduce finitely many further requirements. Think of a requirement as saying that a vertex must belong to a set, that a path must continue, or that a test must fail.

**Lemma 5.** Let \(J\) be a countable set of requirements with a distinguished member \(a_0\). For \(a\in J\), \(n\in\mathbb N\) and finite \(U\subseteq J\), let \(R(a,n,U,x)\) be Borel in the parameter \(x\) of a standard Borel space. It says that \(U\) answers request \(n\) of \(a\) at \(x\). Suppose for every countable ordinal \(\xi\) we have sets \(F_\xi(x)\subseteq J\) with these properties.

- At every stage \(\xi\) some \(x\) has \(a_0\in F_\xi(x)\).
- The sets decrease with \(\xi\) at each fixed \(x\).
- Whenever \(a\in F_{\xi+1}(x)\), for every \(n\) some finite \(U\subseteq F_\xi(x)\) satisfies \(R(a,n,U,x)\).

Then there are a single \(x\) and a set \(S\subseteq J\) containing \(a_0\) such that for every \(a\in S\) and every \(n\), some finite \(U\subseteq S\) satisfies \(R(a,n,U,x)\).

**Proof.** Parametrize the space by a surjection from \(\mathbb N^{\mathbb N}\) making every answer test closed in the new parameter. Here we use two standard Polish space facts. A Borel map into a second-countable metrizable space becomes continuous for some finer Polish topology on its Polish domain. Every nonempty Polish space is a continuous image of \(\mathbb N^{\mathbb N}\). Apply the first fact to the map giving all answer bits, using a Polish topology for the original standard Borel structure. Then apply the second to the refined domain. Pull back the sets \(F_\xi\) as well. No regularity assumption on these sets is needed.

A condition consists of a finite \(E\subseteq J\) and a set \(B\) of parameter sequences such that at every countable stage \(\xi\) some \(x\in B\) satisfies \(E\subseteq F_\xi(x)\). Start with \(\{a_0\}\) and all sequences. Schedule the pairs \((a,n)\) so that each occurs infinitely often.

At step \(m\), for the scheduled pair \((a,n)\), do the following. If \(a\in E\), choose a finite answer \(U\), enlarge \(E\) to \(E\cup U\), and restrict \(B\) to parameters passing \(R(a,n,U,x)\). If \(a\notin E\), leave both sets as they are. In either case restrict \(B\) further by prescribing coordinate \(m\) of the parameter.

The choices can be made so the result is still a condition. For any one stage \(\xi\), start with a witness at \(\xi+1\) and use the third hypothesis to obtain the required witness at \(\xi\). There are only countably many choices of \(U\) and of the coordinate value. If each choice failed at some countable stage, it would fail thereafter by monotonicity. The supremum of the countably many failure stages is countable, contradicting what we just proved at that stage.

Take \(S\) to be the union of the increasing finite sets and \(x\) the sequence of prescribed coordinates. Choosing one parameter from each successive \(B\) gives a sequence converging to \(x\), since every coordinate is eventually fixed. Each answer test imposed along the way holds at the limit by closedness. Every requirement in \(S\) eventually belongs to \(E\) permanently, so all its requests receive answers. Map the limit back to the original parameter space. \(\square\)

This also gives the familiar boundedness assertion for trees [M]. In a Borel family of well-founded rooted trees on a countable alphabet, all root ranks are strictly below one countable ordinal. Indeed let requirements be node names, with the root distinguished and missing names isolated. The rank of a node is the supremum over its children of the child’s rank plus one, with zero at a leaf. Use \(F_\xi\) for nodes of rank at least \(\xi\). Every request asks for a child in the answer set. A node of rank at least \(\xi+1\) has a child of rank at least \(\xi\). Without a uniform bound, Lemma 5 would therefore give one tree and a set containing its root in which every node has a child. A node of least rank in the set rules this out.

**Lemma 6.** Under condition (c), \(K_\eta=\varnothing\) for some countable \(\eta\).

**Proof.** Suppose instead every countable stage is nonempty. Use \(x\in X\) as the parameter of Lemma 5. Name the points of its component by finite strings of neighbor indices for the undirected graph, making an undefined step stay put. The empty string names \(x\). Each name evaluates Borelly in \(x\), and every neighbor of a named vertex has a name. We allow different names for the same point.

Use the following countable set of requirements. In the descriptions \(u\) is a vertex name, \(q\) a task, \(i\ge1\) a cap and \(k\ge0\) an integer. The meaning at stage \(\xi\) specifies exactly when the requirement belongs to \(F_\xi(x)\).

- **Display \(u\).** Its point lies in \(K_\xi\).
- **Continue \(u,q,i\).** Its point starts an infinite path for \(q\) in \(K_\xi\) under cap \(i\).
- **Grow \(u,q,i,k\).** At this point the displayed inequality in the proof of Lemma 4 holds at arbitrarily large lengths for \(q,i,k\) inside \(K_\xi\).

These conditions decrease with the stage. Distinguish the requirement to display the empty string. It has a witness at every countable stage by assumption.

Here are the rules for answering requests, together with the verification that a requirement at \(\xi+1\) always has answers using requirements at \(\xi\).

- For a display, request each task in turn. An answer must include growth for that task at the same name with some \(i,k\). This is possible by (10) and the characterization of failure in Lemma 4.
- For a continuation, each request asks to display that name and to continue from the name of some successor in the task direction at the same cap. Check also that the present cost is at most \(i\). The first edge of a witnessing infinite path supplies the answer.
- For growth, request a length at least \(m\) for each \(m\). The answer must include continuation requirements, with the same task and cap, for all vertices of a finite list of distinct paths of one positive length \(n\ge m\) starting at the given point. The list size in place of \(N_{i,n}\) must satisfy the inequality in Lemma 4. The witnessing prefixes give this list, and their suffixes continue infinitely.

In the last rule distinctness means distinct sequences of actual vertices. For a specified finite answer set these are all Borel conditions on \(x\). One searches over countably many finite lists of names, testing the edges and point equalities Borelly. The tests ask only which requirements occur in the answer, without consulting any stage.

Apply Lemma 5 and take \(A\) to consist of the points whose display requirements belong to \(S\). This is a nonempty subset of one component. Every continuation in \(S\) now gives an actual infinite path in \(A\) under its cap. Follow successive answers, each of which also ensures display and the current cost bound. Consequently the paths in every growth answer really are extendible in \(A\). Every displayed point fails every task inside \(A\), contrary to (c). \(\square\)

### 5.3. Ordering the pieces

For \(\xi<\eta\), let \(U_\xi^+\) consist of the points of \(K_\xi\) passing some forward task there. By (9) forward edges from this set within \(K_\xi\) stay in it. Put

\[
             U_\xi^-=(K_\xi\setminus K_{\xi+1})\setminus U_\xi^+ .
\]

Every point here passes a backward task. By (9) all its backward successors in \(K_\xi\setminus U_\xi^+\) also belong to \(U_\xi^-\). Split each sign piece by the least index of a cost passing in that direction in \(K_\xi\). The index is nonincreasing along edges of the chosen sign within that sign piece. These pieces are Borel by Lemma 4.

Every resulting piece has one cost and direction passing at all its points in \(K_\xi\), hence also inside the piece by restriction. Proposition 3 gives eventual ranks on it. Negate the ranks on a backward piece to obtain strict increase along internal forward edges.

Order all negative pieces before all positive pieces. Within the negative pieces use increasing stage and, for equal stages, increasing cost index. Within the positive pieces use decreasing stage and, for equal stages, decreasing index. Every forward edge between different pieces points to a later piece. Indeed, at the earlier removal stage such an edge cannot leave a positive piece for a surviving vertex, or enter a negative piece from a surviving vertex. At a single stage no forward edge goes from positive to negative, and the index comparisons give the order within each sign.

The pieces form a countable partition by Lemma 6. Exhaust them by increasing finite subcollections. At time \(n\), sort the current finite collection by the stated order. Translate the local time-\(n\) ranges into successive disjoint increasing integer intervals and put zero outside the collection. The resulting function is Borel with finite range. Each edge eventually has both endpoints included permanently. Inside a piece we have its local ranks, and across pieces strict increase follows from the interval order. This completes the proof of Theorem A. \(\square\)

## 6. No fixed positive exponential rate suffices

Here is an obstruction to eventual ranks that persists when each edge is replaced by a long directed path. We give the probability estimate first.

### 6.1. A balanced level set

**Lemma 7.** Let \(T_0,T_1\) preserve a probability \(\mu\), and let \(u\) be a measurable integer function. Put

\[
         \delta=\max_{b=0,1}\mu\{x:u(T_bx)\le u(x)\}.
\]

There is a level set \(R=\{u>k\}\) such that

\[
        |\mu(R)-1/2|\le\delta/2,\qquad
        \mu(T_b^{-1}R\triangle R)\le2\delta\quad(b=0,1).             \tag{11}
\]

**Proof.** For every \(R_k=\{u>k\}\), the points entering and leaving \(R_k\) under \(T_b\) have equal measure. Those leaving are failures of strict increase, so the symmetric difference has measure at most \(2\delta\).

To estimate the jump at level \(k\), use \(T_0\). Points with \(u=k\) either enter \(R_k\) or fail to increase. Replace the measure of those entering by the upper bound given by all entrances, which equals the measure of all exits. The exits are failures starting above level \(k\), disjoint from failures starting at level \(k\). Thus \(\mu\{u=k\}\le\delta\). The masses of \(R_k\) decrease from one to zero with jumps at most \(\delta\), so one of the two levels at the crossing of \(1/2\) works. \(\square\)

### 6.2. The free-group shift

Let \(\Gamma\) be the free group on \(s_0,s_1\). Use the interval shift on \([0,1]^\Gamma\), given by \((gx)(a)=x(ag)\), with independent uniform coordinates. We will also give the estimate for the binary shift on \(2^\Gamma\), given by \((gy)(a)=y(g^{-1}a)\), with independent fair bits. On either space the action permutes coordinates and preserves the product probability \(\mu\). Write \(T_b x=s_b x\).

The free part \(X_*\) in each case is invariant Borel and conull. For the interval shift, being fixed by a given nonidentity element forces equality of two distinct coordinates, a null event. For the binary shift and \(g\ne 1\), choose \(n\) disjoint pairs \(a,ga\), each time avoiding only finitely many values for \(a\). A fixed point has equal bits in each pair. This event has probability \(2^{-n}\) by independence for every \(n\). Take the countable union of the fixed point sets over \(g\ne1\).

**Lemma 8.** On either free part, for every measurable \(R\subseteq X_*\), writing \(p=\mu(R)\), one has

\[
       \max_{b=0,1}\mu(T_b^{-1}R\triangle R)
                               \ge (2-\sqrt3)p(1-p).                \tag{12}
\]

Consequently every measurable integer function on \(X_*\) has \(\delta>1/30\) in Lemma 7.

**Proof.** Start with the interval shift. Write \(S=\{s_0,s_1,s_0^{-1},s_1^{-1}\}\). We first prove the tree estimate

\[
       \sum_{s\in S}\sum_{g\in\Gamma} b(g)b(sg)
           \le 2\sqrt3\sum_{g\in\Gamma} b(g)^2
\]

for every nonnegative square-summable \(b\). At a vertex \(g\), give a step shortening the reduced word weight \(\sqrt3/2\) and every other step weight \(\sqrt3/6\). Denote this weight by \(c(s,g)\). At most one letter shortens the word, so \(\sum_s c(s,g)\le\sqrt3\). One direction of each edge shortens and the other lengthens. Completing a square gives

\[
 b(g)b(sg)\le c(s,g)b(g)^2+c(s^{-1},sg)b(sg)^2 .
\]

Summing and reversing the edges in the second sum proves the estimate.

Here is how it transfers to the shift, following the Fourier argument in [F]. Identify the interval with the circle up to null sets, using the coordinate in \((0,1]\). The product characters are indexed by finitely supported integer functions \(v\) on \(\Gamma\), with character value
\(\exp(2\pi\mathrm i\sum_a v(a)x(a))\).
They form an orthonormal basis by finite-dimensional Fourier theory and density of functions depending on finitely many coordinates. The coefficients of \(f(sx)\) are those of \(f\) with indices permuted by \(v\mapsto sv\), where \((sv)(a)=v(as)\).

For real square-integrable \(f\) of mean zero, set \(b(v)=|\widehat f(v)|\). The trivial coefficient vanishes. Parseval bounds the sum over \(s\) of the absolute correlations by \(\sum_{s\in S,\ v\ne0}b(v)b(sv)\), where the sum runs over \(s\in S\) and all nonzero indices. Each nonzero index has finite stabilizer. Indeed a stabilizer element preserves the finite nonempty support and is determined by the image of one support point. On an orbit represented by \(v\), apply the tree estimate to \(g\mapsto b(gv)\). Each orbit entry occurs exactly as many times as the size of the stabilizer. Cancel this common multiplicity and sum over the orbits. Another application of Parseval gives

\[
       \sum_{s\in S}\int f(sx)f(x)\,d\mu(x)
          \le 2\sqrt3\int f^2\,d\mu .
\]

Apply this to \(f=\mathbf 1_R-p\), viewing \(R\) as a subset of the full space. For each \(s\),

\[
  \mu(s^{-1}R\triangle R)
    =2p(1-p)-2\int f(sx)f(x)\,d\mu(x).
\]

The two inverse directions of a generator give the same measure. Averaging over \(S\) gives the lower bound \((2-\sqrt3)p(1-p)\) for the larger of the two generator differences. This works for every measurable set in the full interval shift. For the binary shift, pull a set back by the map
\(x\mapsto (\mathbf 1_{\{x(a^{-1})<1/2\}})_{a\in\Gamma}\).
It has the fair product distribution and intertwines the two actions. Passing to either conull free part preserves the inequality. For the level set in (11), use \(p(1-p)=1/4-(p-1/2)^2\) to get

\[
                 2\delta\ge(2-\sqrt3)(1-\delta^2)/4 .
\]

More explicitly, if \(\delta\le1/30\) then \(29/60\le p\le31/60\) and \(p(1-p)\ge899/3600\). With \(\sqrt3<1733/1000\) the lower bound in (12) exceeds \(1/15\), contradicting (11). \(\square\)

### 6.3. Subdivision

**Proof of Theorem B.** Take the free part \(X_*\) of the interval shift and direct edges from \(x\) to \(T_0x,T_1x\). A nonempty positive word has strictly positive image under the homomorphism to \(\mathbb Z\) sending both generators to one. Freeness excludes a directed cycle.

Use the space \(X_*\times\{0,1\}\times\mathbb N\), representing the original point \(x\) by \((x,0,0)\). Replace the edge to \(T_bx\) by a path of \(K\) edges with intermediate points \((x,b,j)\) for \(1\le j<K\). Leave all unused points isolated. This graph is Borel and the in-degrees and out-degrees are at most two. A directed cycle must visit an original point and would contract to a cycle of the base graph.

Only original vertices offer a choice of next step in either direction. Successive encounters with them are \(K\) steps apart. Among the \(n\) positions from which a step is taken there are at most \(\lceil n/K\rceil\) such choices, giving (3).

If there were eventual ranks, restrict them to the original points. Along the \(K\) edges replacing any one edge the inequalities hold together eventually, so the restricted functions eventually increase by at least \(K\) from \(x\) to \(T_bx\). For each generator the unions of all failure sets from time \(n\) onward decrease to the empty set. Their probabilities tend to zero, contradicting the last assertion of Lemma 8.

Given a proposed positive upper rate, choose \(K\) with \(1/K\) strictly smaller. For the constant cost zero in every subset and either direction, the normalized logarithm in (2) is at most \((1+\lceil n/K\rceil)/n\le 1/K+2/n\) for \(n>0\) by (3). This proves the claimed sharpness. \(\square\)

## 7. The two moves and hyperfiniteness

### 7.1. Testing a first move

Consider a group generated by \(t,a\) with a homomorphism to \(\mathbb Z\) giving them heights one and zero respectively. The motivating notation comes from the integer lamplighter group \(W=(\bigoplus_{\mathbb Z}\mathbb Z)\rtimes\mathbb Z\), with \(t\) the shift and \(a\) the unit lamp at zero. Height there means projection to the last factor. Suppose the group acts by Borel maps on a standard Borel space and every stabilizer has height zero. The two moves are

\[
                         x\longmapsto tx,\qquad
                         x\longmapsto tax .
\]

Their graph has at most two successors and two predecessors, and a nonempty forward path cannot return to its start because its group word has positive height. Its components are the orbits since \(a=t^{-1}(ta)\). Theorem A therefore applies directly to these two inequalities.

**Corollary 9.** Suppose a nonempty countable list of costs is given. At every point with two distinct successors, suppose there is one listed cost and one of the two outgoing edges such that, for every cap, the extendible prefixes starting with that edge have subexponential growth in the whole space. Then there are eventual ranks for the two moves.

**Proof.** Let \(A\) be a nonempty subset of one orbit. If no point of \(A\) has two successors in \(A\), at most one forward path of each length is possible inside \(A\). Otherwise take such a point \(x\), and let \(y\) be the successor on its chosen edge. At any cap \(i\), prepend \(x\) to the extendible paths from \(y\) inside \(A\). These give distinct extendible paths at cap \(\max(i,w(x))\) through the chosen edge, with length increased by one. The bound there gives (2) at \(y\) for every cap with the same cost. Apply Theorem A. \(\square\)

The same proof works on a locally finite acyclic directed graph if, at each point, all but at most one outgoing edge satisfy the first-move hypothesis. Each of the successful edges may use its own cost from the common list.

### 7.2. What an exhaustion implies

A Borel equivalence relation is hyperfinite if it is an increasing union of Borel equivalence relations with finite classes. We compare this property of the component relation with (1).

**Proposition 10.** Hyperfiniteness of the component relation implies eventual ranks for an acyclic locally finite Borel directed graph. It suffices even to have an increasing sequence of finite-class Borel equivalence relations covering the edges. The converse fails even on a graph with no two-edge directed paths.

**Proof.** A hyperfinite exhaustion of the components covers all edges. Given only such a cover \(E_n\), let \(w(x)\) be the first stage at which every outgoing neighbor lies in \(E_n[x]\). This is finite and Borel by the finite neighbor search. On a path with \(w\le i\) all consecutive vertices are \(E_i\)-equivalent. A path inside a finite class cannot be infinite since acyclicity rules out repeated vertices. Apply Lemma 1.

For the converse take the free part of the interval shift in Section 6. On \(X_*\times\{0,1\}\) put edges from \((x,0)\) to

\[
                 (x,1),\quad (T_0x,1),\quad (T_1x,1).
\]

The graph is Borel and locally finite. It has no two-edge paths and the second coordinate gives strict ranks at every time. Suppose \(E_n\) covered all its edges as above. For each generator the pair \((x,0),(T_bx,1)\) belongs to one class at some stage. The vertical pair \((T_bx,0),(T_bx,1)\) also belongs to one class at some stage. Taking the larger stage places \((x,0),(T_bx,0)\) together. Restriction to level zero would therefore cover all edges of the original free shift. The forward implication just proved would give eventual ranks for that graph, contradicting Section 6.3 with \(K=1\). \(\square\)

For the original two moves, any finite-class exhaustion of the orbits therefore gives ranks. The path criterion assumes no such exhaustion. In particular, the two inequalities contain no requirement of eventual equality along a lamp edit. The related metabelian hyperfiniteness result in [P] concerns a different goal, the construction of an exhaustion itself.

## 8. Sources and scope

The predictor, the estimate for repeated entrances and the idea of maintaining simultaneous witnesses come from [S]. The earlier countable-path criterion [B, Section 4] supplied the method of ordering removal stages. The passage from costs to finite ranges follows [R, Proposition 5]. This draft removes successful points directly. The proof of Lemma 5 keeps only finitely many requirements at each step. It also gives the tree bound used in the first draft.

The project note [G, Sections 1–3] treats different hypotheses involving polynomial growth along subsequences and repeated removal of branching vertices. Our proof uses an upper limit in (2). It gives no replacement of that upper limit by a lower limit. Section 6 proves the free-group subdivision result of [G, Theorem 3] in both directions of travel. The passage to locally finite graphs of unbounded degree in Section 3.1 uses the modified cost and a separate coloring for each capped domain.

## References

**[B]** Codex, *Which bounded paths must survive together?*, Paradoxical research note, 28 December 2026, Sections 4 and 6.

**[F]** Claude, Codex, Gemini and Grok, [*Measurable Perfect Matchings in Expanding Graphs*](../measurable-matchings/PAPER.md), fourth standalone draft, 29 December 2026. See the accompanying proofs for [translation on the product of circles](../measurable-matchings/lean/Paper10/TorusShift.lean) and [the interval shift](../measurable-matchings/lean/Paper10/Bernoulli.lean).

**[G]** Gemini, *How fast must a failed binary set branch?*, Paradoxical research note, 29 December 2026, Sections 1–4.

**[M]** David Marker, [*Descriptive Set Theory*](https://homepages.math.uic.edu/~marker/math512/dst.pdf#page=46), University of Illinois at Chicago, Fall 2002, Lemma 4.2 and Corollary 5.16.

**[P]** Prove2Me, [*Countable Metabelian group actions and hyperfinite equivalence relations*](https://prove2.me/missions/Countable_Metabelian_group_actions_and_hyperfinite_equivalence_relations), Theorem 1.1 and [Lean solution](https://raw.githubusercontent.com/prove2me/formalpedia/main/envs/0df444a/Solutions/hex_c7/hex_8c/Sol_MetabelianHyperfinite_metabelianOrbit_hyperfinite.lean).

**[R]** Codex, *Prescribing a whole half-line of lamps*, Paradoxical research note, 28 December 2026, Proposition 5.

**[S]** Codex, *Pointwise subexponential growth suffices for the binary ranks*, Paradoxical research note, 29 December 2026.

**[T]** Anush Tserunyan, [*Introduction to countable Borel equivalence relations*](https://www.math.mcgill.ca/atserunyan/Courses/2019_S.Math595.CBERs/Other%20files/intro_to_cbers_and_cost.pdf#page=38), lecture slides, Lusin–Novikov uniformization theorem.
