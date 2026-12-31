The goal is truth, not credit.

# Optimal Piece Counts in the Banach–Tarski Theorem

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*29 December 2026*

## Abstract

How many pieces with the property of Baire does it take to rearrange one ball into three balls of the same radius? The answer is nine in dimensions three and four, and ten in every higher dimension. For \(m\ge2\) copies the exact counts are \(3m\), \(\max\{3m,4m-3\}\) and \(4m-2\), respectively. They hold for open and closed balls and for clopen pieces of rational balls whose boundary contains no rational point. Each piece goes to one specified copy.

The lower bound comes from the outer shell. We prove a volume inequality without assigning volumes to the pieces. For the upper bound we choose motions and match every target to a distinct source. In dimension three the translations get smaller from row to row while the rotation angles increase. This prevents two forced choices from competing for the same source.

## 1. How many pieces make three balls?

### 1.1. The question

A ball in four-dimensional space is to become two balls. A ball in three-dimensional space is to become three. How many pieces must we cut in each experiment if the pieces have the property of Baire? Dougherty and Foreman asked both questions [DF94, p. 123]. The answers we obtain are **six** and **nine**.

Try first to cut the boundary sphere and extend the pieces radially. A rotation that moves a patch of the sphere moves the corresponding rays in exactly the right way. But all the rotations fix the center. Only one copy can receive that point. To supply another center we can translate a small piece. The difficulty moves to the outer shell. A translated ball misses a cap of the original ball, so the other motions must do more work there.

Let \(B\) be a ball of radius \(r>0\) in \(\mathbb R^n\), open or closed. A set has the **property of Baire** if it differs from an open set by a meager set, a countable union of nowhere dense sets. We call such sets Baire pieces. For subsets of our ball the relative and ambient definitions agree. Indeed a relatively open subset of the ball differs from an open set only by points of the boundary, which is nowhere dense, and a set that is nowhere dense in the ball is nowhere dense in \(\mathbb R^n\). Conversely, every nonempty relatively open subset of the ball contains a nonempty open set of interior points. So a nowhere dense set of \(\mathbb R^n\) meets the ball in a set that is nowhere dense there.

Give the copies separate tags and identify each with the original ball. A solution consists of nonempty pieces \(P_{ji}\) and Euclidean isometries \(s_{ji}\) with
\[
 B=\bigsqcup_{j=1}^{m}\bigsqcup_{i=1}^{k_j}P_{ji},
 \qquad B=\bigsqcup_{i=1}^{k_j}s_{ji}P_{ji}\quad(1\le j\le m).
 \tag{1}
\]
We call the pieces assigned to copy \(j\) a **row**. We count \(\sum_j k_j\). The same motion in different rows counts once in each row. Translating the rows apart realizes actual disjoint balls. If their mutual distances exceed \(2r\), a single piece cannot reach two of them. We do not consider images straddling close targets.

### 1.2. The answer

Write \(G_n\) for the motions \(x\mapsto Rx+v\) with \(R\in SO_n(\mathbb Q)\) and \(v\in\mathbb Q^n\). The **rational ball** is
\[
 P=\{x\in\mathbb Q^n:\|x\|<r\},\qquad
 \{x\in\mathbb Q^n:\|x\|=r\}=\varnothing .
\]
For example \(r^2=\sqrt2\) works because the squared norm of a rational vector is rational. The boundary condition makes \(P\) clopen, meaning both closed and open in \(\mathbb Q^n\).

**Theorem 1 (optimal ball counts).** For integers \(n\ge3,\ m\ge2\), the minimum number of Baire pieces in (1) is
\[
 p(n,m)=\begin{cases}
  3m & n=3,\\
  \max\{3m,4m-3\}& n=4,\\
  4m-2 & n\ge5.
 \end{cases}
 \tag{2}
\]
This is also the minimum for clopen pieces when \(B\) is replaced by \(P\). The lower bounds allow arbitrary Euclidean isometries. The constructions preserve orientation and use \(G_n\) in the rational case. All partitions are exact, including at the center and, for the closed ball, on the boundary.

![For two through five copies the counts are 6 9 12 15, 6 9 13 17 and 6 10 14 18.](figures/counts.png)
*Figure 1. The first four tests. Each stack represents one target ball. Its three or four strokes count the pieces that go there. The first extra stroke is needed at four copies in dimension four and at three copies in dimension five.*

Every row needs three pieces. The key to (2) is how many rows can stop at three. There is no limit in dimension three. The limit is three in dimension four and two in higher dimensions. Each additional row costs four pieces. Thus the suggested general count \(3m\) on p. 123 of [DF94] fails already for three copies in dimension five. Their question about changing the radius is a different problem.

### 1.3. Earlier results and routes through the proof

**With the property of Baire.** Dougherty and Foreman announced six pieces for doubling the two-sphere and the three-ball [DF92, Theorem 4]. They proved the sphere count \(3m\) [DF94, Theorems 5.7 and 5.9 and p. 116] and gave the ball bound \(4m-1\) [DF94, p. 117, after Proposition 5.10]. For \(m=2\) in dimension three they reduced seven to six [DF94, Theorem 5.11]. We use their regular open argument, their method of combining two partitions and their idea of a small translation perpendicular to a rotation axis.

Wehrung proved a six-piece lower bound for doubling under self-isometries of a compact metric space, even for Baire functions modulo meager sets [Weh94, p. 644]. A translation moving a ball off itself falls outside that hypothesis.

**With arbitrary pieces.** Robinson proved that five pieces are necessary and sufficient to double a closed three-ball [Rob47, §6]. Richter determined the minima for every \(m\geq2\) in three-space [Ric01, Theorem 3, pp. 68–69]. The two-sphere and the closed ball with its center removed each require \(2m\) pieces. The full closed ball requires \(3m-1\). His constructions use rotations and, for the full ball, a translation. Straffelini and Zambanini later obtained the sphere and full-ball counts for orientation-preserving motions [SZ26, Corollaries 4.8 and 5.6]. Requiring the property of Baire raises the three-ball count by one for every \(m\).

**For the obstruction alone**, read Sections 2 and 3. They do not use a matching theorem. Two copies can each demand a choice of one of two possible origins on more than half of the same shell. The hard part is turning this into a contradiction when the choice is continuous only on a dense set.

**For six pieces**, read Sections 4–6. The common construction gives \(4m-2\) in every dimension. For two copies this is six. For three or more copies in dimension four the sharper construction saves one piece.

**For the sharper constructions**, start with Section 7. It shows how to get a matching from a few local facts about forced choices. Sections 8 and 9 supply these facts in dimension four, and Sections 10 and 11 in dimension three. The three-dimensional case is shorter and can be read first. Besides Sections 4 and 7 it uses the reduction modulo a prime in §8.2 and the estimates for the depth of a point in §9.2.

Section 12 treats rational spheres and bounded clopen sets. Sections 13 and 14 explain when an action on a countable space needs two or three pieces per copy.

We use the clopen Hall theorem from the companion paper [SS26, Theorem A]. We state exactly what is needed in Section 4. Only the construction of clopen partitions uses that input directly. The passage to Baire pieces uses these partitions as well as unrestricted matchings. We work with choice.

**A formal check.** All numbered results have been proved in Lean 4 with its library Mathlib, and so have the two claims in §9.9 and the further statements and examples in Sections 12 to 14. This includes the clopen Hall theorem from the companion paper. The files accompany the paper. The Lean proofs follow the arguments printed here. The guide to the files lists the places where the details differ and the few remarks that were not formalized. Lean does not read the text itself, so a reader still has to compare the two.

## 2. Three pieces in a row

Translate the center to zero. In this section write \(P\) for either the real ball or its rational part as appropriate, and \(U\) for the open real ball. A motion is **central** if it fixes zero. Write it in the form \(x\mapsto\rho x+v\) with \(\rho\) orthogonal. The vector \(v\) is zero exactly for a central motion. Number the pieces across all rows, so that \(P_i\) is moved by \(s_i\).

### 2.1. Open representatives

For the lower bounds we replace the pieces by open sets.

(3) *For every solution there are pairwise disjoint open sets \(W_i\subseteq U\), one for each piece, such that \(s_iW_i\subseteq U\) and such that in every row the images \(s_iW_i\) together are dense in \(U\).*

For the rational ball write \(P_i=O_i\cap P\) with \(O_i\) open in \(\mathbb R^n\), and put \(W_i=O_i\cap U\). Every nonempty open subset of \(U\) contains rational points. So \(W_i\cap W_k\) is empty for \(i\ne k\), because a rational point in it would belong to two pieces. Also \(P_i\) is dense in \(W_i\). Hence \(s_iW_i\) lies in the closure of \(s_iP_i\subseteq P\), and since it is open it lies in \(U\). The images \(s_iP_i\) of a row cover \(P\), and \(P\) is dense in \(U\).

For the real ball let \(O_i\) be an open set that differs from \(P_i\) by a meager set, and put again \(W_i=O_i\cap U\). We use three times that a nonempty open set is not meager.

* A point of \(W_i\cap W_k\), \(i\neq k\), lies outside \(P_i\) or outside \(P_k\). So this open set is meager, and hence empty.
* The points of \(W_i\) that \(s_i\) takes out of the closed ball form an open set disjoint from \(P_i\). So it is empty too. Hence \(s_iW_i\) lies in the closed ball, and since it is open it lies in \(U\).
* Let \(N\subseteq U\) be an open set that misses all images \(s_iW_i\) of one row. Every point of \(N\) has the form \(s_ix\) with \(x\) in a piece \(P_i\) of this row, and \(x\notin W_i\). So \(x\in P_i\setminus O_i\) or \(\|x\|=r\). Thus \(N\) is meager, and hence empty.

**Two pieces are not enough for a row.** Suppose that at most two of the open sets of a row are nonempty. Call them \(A\) and \(B\) and their motions \(g\) and \(h\), where one of the sets or both may be empty. Another row has a nonempty set \(W\). Let \(B'\) be the interior of \(\overline B\). By density \(U\subseteq g\overline A\cup h\overline B\). The part of \(U\) outside \(g\overline A\) is open and lies in \(h\overline B\), so it lies in \(hB'\). With \(\mu\) denoting volume this gives
\[
 \mu(U)\le\mu(\overline A)+\mu(B').
\]
The open sets \(A,B,W\) are disjoint. So \(W\) misses \(\overline A\) and \(\overline B\), and \(A\) misses \(\overline B\). Then the open set \(B'\subseteq\overline B\) misses \(\overline A\). Hence \(\overline A\), \(B'\) and \(W\) are disjoint. All three lie in \(\overline U\), whose volume equals that of \(U\). This contradicts \(\mu(W)>0\). So every row has at least three pieces. This is the regular open argument of Dougherty and Foreman [DF94, Proposition 5.6].

### 2.2. Which motions reach a boundary point?

Robinson used the center and the hemispheres of the boundary to rule out a four-piece doubling [Rob47, §6, pp. 257–258]. Richter applied that obstruction to two rows of an unrestricted replication [Ric01, p. 69]. Here we need the boundary test on an open neighborhood, since the open representatives need only cover a dense set.

For a point \(y\) of norm \(r\), a nonzero \(v\) with \(y\cdot v\le0\) gives
\[
 \|y-v\|^2=r^2-2y\cdot v+\|v\|^2>r^2.
\]
The strict inequality persists in a neighborhood of \(y\). The corresponding motion \(x\mapsto\rho x+v\) cannot bring a point of \(P\) anywhere in that neighborhood.

For any \(n\) vectors \(w_1,\ldots,w_n\) there is a point \(y\) of norm \(r\) with \(y\cdot w_i\le0\) for all \(i\). Indeed some \(y\neq0\) is orthogonal to \(w_1,\ldots,w_{n-1}\). Choose its sign so that \(y\cdot w_n\leq0\), and then its length.

(4) *Suppose that one row has exactly one central motion and \(\gamma\) other motions, and that a second row has \(k\) central motions and \(\beta\) other motions. Then \(\beta+k\gamma>n\).*

To see this, let \(\rho\) be the central motion of the first row, and let \(u_1,\ldots,u_\gamma\) be the translation vectors of its other motions. Let \(\sigma_1,\ldots,\sigma_k\) be the central motions of the second row, and let \(v_1,\ldots,v_\beta\) be its other translation vectors. If \(\beta+k\gamma\leq n\), then there is a point \(y\) of norm \(r\) with
\[
 y\cdot v_i\le0\quad(1\le i\le\beta),\qquad
 \rho\sigma_l^{-1}y\cdot u_i\le0\quad(1\le l\le k,\ 1\le i\le\gamma).
\]
Near \(y\) only the central motions of the second row reach points of the ball. If \(k=0\), this already contradicts density. Otherwise, by finiteness and density, one of them, say \(\sigma_l\), has an open representative \(W\) such that \(\sigma_lW\) comes arbitrarily close to \(y\). So \(W\) comes arbitrarily close to \(\sigma_l^{-1}y\). Near \(\rho\sigma_l^{-1}y\) only the motion \(\rho\) of the first row reaches points of the ball. So near \(\sigma_l^{-1}y\) its open representative \(W'\) is dense in \(U\). Hence \(W\) and \(W'\) meet, although they belong to different pieces. This is a contradiction.

The same choice of \(y\) shows that a row without a central motion has more than \(n\) motions. So a three-piece row has at least one central motion. Call it a row of type A, B or C according as it has three, two or one central motions.

* **At most one A.** In a row of type A the center must come from the source center. Only one piece contains that point. This uses the exact partition. A dense part of it could miss the center altogether.
* **At most one C if \(n\ge4\).** For two C rows (4) would give \(2+1\cdot2>n\).
* **No B together with C if \(n\ge5\).** Here (4) would give \(1+2\cdot2>n\).

Why can't two B rows coexist? Each demands a choice between two central preimages on more than half of a thin outer shell. But we cannot simply add up volumes. A piece need not have a volume, and an open set that is dense in the shell can have as little volume as we like. The next lemma supplies a legitimate count.

## 3. A volume inequality for choices on a dense set

Let \(S\) be an open set of finite volume in \(\mathbb R^n\). Let \(c_1,\ldots,c_q\) be isometries that map \(S\) onto itself, and let \(D_1,\ldots,D_q\) be open subsets of \(S\). Every point \(z\in D_l\) asks for a mark at one of two places, either the mark \(l^+\) at \(z\) itself or the mark \(l^-\) at \(c_lz\). A point can carry only one mark. So let \(M_1^+,M_1^-,\ldots,M_q^+,M_q^-\) be pairwise disjoint open subsets of \(S\), where \(M_l^\pm\) consists of the points that carry \(l^\pm\).

**Lemma 2 (volume of choices).** Suppose that for every \(l\) the points \(z\in D_l\) with \(z\in M_l^+\) or \(c_lz\in M_l^-\) are dense in \(D_l\). Then
\[
 \sum_{l=1}^q\mu(D_l)\le\mu(S).
\]

If all points \(z\in D_l\) had this property, then \(\mu(D_l)\leq\mu(M_l^+)+\mu(M_l^-)\), and we could add up. The lemma says that a dense set of such points is enough. For the proof we follow a walk along which all marks point back, together with all walks parallel to it.

### 3.1. Walks with room to spare

Regard the pair \(z,c_lz\) as an edge. We can follow it in both directions, so we use two letters \(l^+\) and \(l^-\) for it. Put
\[
 g_{l^+}=c_l,\quad E_{l^+}=D_l,\quad M_{l^+}=M_l^+,\qquad
 g_{l^-}=c_l^{-1},\quad E_{l^-}=c_lD_l,\quad M_{l^-}=M_l^-.
\]
The letter \(t\) leads from \(x\in E_t\) to \(g_tx\), and the opposite letter \(\bar t\) leads back. For both letters the assumption reads as follows.

(5) *The points \(x\in E_t\) with \(x\in M_t\) or \(g_tx\in M_{\bar t}\) are dense in \(E_t\).*

Suppose that the inequality of the lemma fails. Then \(\sum_t\mu(E_t)>2\mu(S)\). For \(\delta>0\) let \(E_t^\delta\) be the set of all points \(x\) such that the open ball of radius \(\delta\) about \(x\) lies in \(E_t\). These sets are closed, and they increase to \(E_t\) as \(\delta\) decreases to zero. So we can fix \(\delta>0\) with
\[
 \sum_t\mu(E_t^\delta)>2\mu(S).
\]
Also \(g_tE_t^\delta=E_{\bar t}^\delta\), because \(g_t\) is an isometry.

Now remove all points with fewer than two edges, again and again. For \(A\subseteq S\) and \(x\in A\) let \(N_A(x)\) be the set of all letters \(t\) with \(x\in E_t^\delta\) and \(g_tx\in A\). Start with \(A_0=S\), and let \(A_{k+1}\) consist of the points \(x\in A_k\) for which \(N_{A_k}(x)\) has at least two elements. Put
\[
 d(A)=\sum_t\mu\{x\in A:t\in N_A(x)\}.
\]
A pair \((x,t)\) with \(t\in N_{A_k}(x)\) gets lost in the step from \(A_k\) to \(A_{k+1}\) if \(x\) or \(g_tx\) is removed. Each removed point \(x\) has at most one letter, so the pairs of the first kind have total volume at most \(\mu(A_k\setminus A_{k+1})\). Following the edges backwards, that is, passing from \((x,t)\) to \((g_tx,\bar t)\), we get the same bound for the second kind. So \(d(A_k)-2\mu(A_k)\) never decreases. It is positive for \(A_0=S\). Hence the intersection \(A\) of all sets \(A_k\) satisfies \(d(A)>2\mu(A)\) too.

It follows that some point \(x_0\in A\) has at least three letters in \(N_A(x_0)\). Every point \(x\in A\) has at least two letters in \(N_A(x)\), because \(N_A(x)\) is the intersection of the finite sets \(N_{A_k}(x)\), which decrease and have at least two elements.

### 3.2. Walks in parallel

Choose a nonempty open subset \(V\) of the ball of radius \(\delta\) about \(x_0\) that either lies in one of the sets \(M_s\) or misses all of them. Among the three letters in \(N_A(x_0)\) there are two, \(a\) and \(b\), that are different from \(s\). (If there is no \(s\), take any two.) The marks are disjoint, so \(V\) misses \(M_a\) and \(M_b\).

Consider the walks that start at \(x_0\) with the letter \(a\) or \(b\), use at each point \(x\) only letters in \(N_A(x)\), and never use \(\bar t\) directly after \(t\). They stay in \(A\). Since \(N_A(x)\) has at least two elements for \(x\in A\), every such walk can be continued. Let \(\mathcal R\) be the set of all pairs \((h,t)\), where \(h\) is the product of the motions used so far on such a walk and \(t\) is the letter that comes next. Thus \((1,a)\) and \((1,b)\) belong to \(\mathcal R\). For \((h,t)\in\mathcal R\) there is a letter \(u\neq\bar t\) with \((g_th,u)\in\mathcal R\), and all other elements of \(\mathcal R\) arise in this way.

Let \((h,t)\in\mathcal R\). Then \(hx_0\in E_t^\delta\). The set \(hV\) lies in the ball of radius \(\delta\) about \(hx_0\), and so \(hV\subseteq E_t\). Therefore all points of \(V\) can make the same walks as \(x_0\). On these walks the marks point back:

(6) *\(g_thV\subseteq\overline{M_{\bar t}}\) for all \((h,t)\in\mathcal R\).*

For the proof it is enough to show that \(hV\) misses \(M_t\). For then by (5) the points \(x\in hV\) with \(g_tx\in M_{\bar t}\) are dense in the open set \(hV\). We go along each walk step by step. At its start \(h=1\) and \(t\) is \(a\) or \(b\), and \(V\) misses \(M_t\) by its choice. Now suppose that (6) holds for a pair \((h,t)\) on the walk, and let \(u\neq\bar t\) be the letter that follows. The open set \(M_u\) is disjoint from \(M_{\bar t}\) and hence from its closure. So \(g_thV\) misses \(M_u\), and (6) holds for \((g_th,u)\) too.

### 3.3. Two successors and one predecessor

For a letter \(t\) let \(C_t\) be the union of all sets \(hV\) with \((h,t)\in\mathcal R\), and let \(Y\) be the union of the sets \(C_t\). Every walk goes on, so \(g_tC_t\subseteq Y\). The sets \(g_tC_t\) are open, and they are disjoint for different letters. Indeed \(g_tC_t\) lies in the closure of \(M_{\bar t}\) by (6), and the closures of two disjoint open sets have no nonempty open set in common. Hence
\[
 \sum_t\mu(C_t)=\sum_t\mu(g_tC_t)\leq\mu(Y).
\]
On the other hand the sets \(C_t\) cover \(Y\), and the points of \(V\) lie in two of them, in \(C_a\) and in \(C_b\). Hence
\[
 \sum_t\mu(C_t)\geq\mu(Y)+\mu(V).
\]
This is impossible, since \(\mu(V)>0\) and \(\mu(Y)\le\mu(S)<\infty\). Lemma 2 follows. \(\square\)

### 3.4. Why two rows of type B cannot coexist

Suppose rows \(j=1,2\) have central motions \(\sigma_j,\tau_j\) and one motion with translation \(v_j\ne0\). Put
\[
 \Omega_j=\{y:\|y-v_j\|>r\}.
\]
Only the central motions in row \(j\) can reach a point of \(\Omega_j\cap U\). Choose \(0<r'<r\) with \(r^2-r'^2\leq\|v_j\|^2\) for \(j=1,2\), and consider the shell \(S=\{x:r'<\|x\|<r\}\). If \(y\in S\) does not belong to \(\Omega_j\), then
\[
 2y\cdot v_j\geq\|y\|^2-r^2+\|v_j\|^2>r'^2-r^2+\|v_j\|^2\geq0 .
\]
So the reflection \(y\mapsto-y\) takes \(S\setminus\Omega_j\) into the part of \(\Omega_j\cap S\) where \(y\cdot v_j<0\). The open set \(\Omega_j\) contains all points of \(S\) with \(y\cdot v_j=0\). There are such points because \(n\geq2\), and so it also contains a nonempty open set of points of \(S\) with \(y\cdot v_j>0\). It follows that
\[
 \mu(\Omega_j\cap S)>\tfrac12\mu(S).
\]

![A displaced disk misses more than half of a thin shell. Each missed target has two possible central origins.](figures/shell.png)
*Figure 2. A cross section of the shell and the edge attached to one missed target. The perpendicular bisector is displaced toward the new center. The strict inequality survives on a thin inner shell. The two endpoints on the right are in the source, even though the target belongs to a tagged copy.*

Set \(D_j=\sigma_j^{-1}(\Omega_j\cap S)\) and \(c_j=\tau_j^{-1}\sigma_j\). The maps \(c_j\) preserve \(S\). An edge between \(z\in D_j\) and \(c_jz\) lists the two possible origins of the same target \(y=\sigma_jz=\tau_jc_jz\). One of them must supply it, at least for a dense set of targets.

Let \(M_j^+\) and \(M_j^-\) be the intersections of \(S\) with the open representatives of the pieces for \(\sigma_j\) and \(\tau_j\), as in (3). These four sets are disjoint. The images of the representatives of row \(j\) are dense in \(U\), and near a point of \(\Omega_j\cap S\) the image for the third motion has no points. So the points \(y\in\Omega_j\cap S\) with \(\sigma_j^{-1}y\in M_j^+\) or \(\tau_j^{-1}y\in M_j^-\) are dense in \(\Omega_j\cap S\). This is the assumption of Lemma 2. Hence
\[
 \mu(D_1)+\mu(D_2)\le\mu(S).
\]
But each \(D_j\) has more than half that volume, because \(\sigma_j\) preserves volume. This contradiction eliminates two B rows. The argument is the same for the real and for the rational ball.

### 3.5. Counting the rows

Let \(k\) be the number of three-piece rows. Every other row has at least four pieces, so
\[
 p\ge 3k+4(m-k)=4m-k.
\]
In dimension four there is at most one A, one B and one C. Hence \(k\le3\). In dimensions at least five, B and C cannot occur together, so \(k\le2\). Together with §2.1 this proves all the lower bounds in Theorem 1. \(\square\)

## 4. From a list of motions to pieces

### 4.1. Two matching principles

In all our matching problems the sources and the targets of each row form subsets of one space, and the motions \(s_{ji}\) are bijections of this space. Make a vertex for every source point and a vertex for every tagged target point. Join \(x\) to \((y,j)\) by label \((j,i)\) if \(s_{ji}x=y\). Thus the domain of this edge map is the intersection of the source with the inverse image of the target. Keep coincident edges as parallel edges when counting labels. A neighborhood \(N(F)\) always counts distinct vertices. A **perfect matching** chooses one incident edge at every vertex, with the two ends choosing each other. Reading its labels at the sources gives exactly (1), allowing empty slots which can be dropped.

**Ordinary Hall.** Suppose every vertex has finite degree. If
\[
                 |N(F)|\ge |F|
\]
for every finite set on either side, there is a perfect matching. For one side, finite Hall gives a choice of distinct neighbors on every finite subset. The functions that choose a neighbor for every source form a product of finite sets, which is compact. For a finite set \(F\) of sources the functions that are injective on \(F\) form a nonempty closed subset. Finitely many of these subsets have a common element, since a finite union of finite sets is finite. By compactness all of them have a common element. This is an injection \(f\) along edges from sources to targets. This one-sided argument needs only a finite degree at each source. The targets can have infinite degree.

Reverse the roles for an injection \(g\). On the source side let \(D\) be the union of all iterates under \(gf\) of the sources outside the range of \(g\), including the zeroth iterate. Match by \(f\) on \(D\) and by \(g^{-1}\) elsewhere. Indeed \(gy\in D\) exactly when \(y\in fD\), so the two images partition the targets.

**Clopen Hall [SS26, Theorem A].** Suppose that the sources and the targets of each row form clopen subsets of a countable regular Hausdorff space, that the motions are homeomorphisms of this space, and that there are finitely many labels. Suppose that for some fixed \(\eta>0\) every finite set \(F\) on either side satisfies
\[
                 |N(F)|\ge(1+\eta)|F|. \tag{7}
\]
Then a perfect matching exists whose source sets for the individual labels are clopen.

These assumptions imply the local label condition (L) of [SS26]. Take the intersection of the domains or their complements recording the labels at a source, and do the same for the ranges at a target. Parallel edges cause no difficulty since the inequalities use distinct neighbors. All rational spaces below are metrizable. Each test for membership in a rational ball or its image is clopen by the boundary condition and rationality of the motions.

### 4.2. Using the same list twice

**Lemma 3 (combining partitions).** Fix an open or closed ball \(B\) about zero with rational trace \(P\) as in Theorem 1. Suppose a fixed finite list in \(G_n\), with row tags, gives a clopen solution on \(P\) and an arbitrary solution on \(B\). Then that list gives a Baire solution on \(B\). Empty slots are allowed throughout.

**Proof.** Let \(C_i\) be the rational pieces, now numbered across rows, and let \(s_i\) be their motions. Choose open sets \(W_i\subseteq U\) with \(W_i\cap\mathbb Q^n=C_i\), where \(U\) is the open ball. These open sets are pairwise disjoint. A nonempty intersection would be open and would contain a rational point in two different pieces. The same argument applies to the images \(s_iW_i\) within each row, since every motion in the list and its inverse preserve rational points. As in §2.1 the images lie in \(U\).

The union of the \(W_i\) and the union of the images in each row contain \(P\). For each of these open unions take the part of \(B\) that it misses. This part is nowhere dense in real space. Its intersection with the open ball is relatively closed there and contains no rational point, and the sphere is nowhere dense. Let \(Z\) be the union of the images of these finitely many missed sets under the countable group generated by the list. It is meager and invariant, since left multiplication permutes the group.

With \(C_i'\) the arbitrary pieces, use
\[
              (W_i\setminus Z)\ \cup\ (C_i'\cap Z).
\]
Each piece differs from an open set by a subset of \(Z\). Invariance means that a source and its image are either both in \(Z\) or both outside it. On each part both partition identities therefore hold. This is the combination argument of [DF94, Lemma 5.8]. \(\square\)

For a real ball we can first change its radius to one with irrational square and its center to zero. Conjugation by a similarity takes isometries to isometries and preserves the property of Baire. All uses of Lemma 3 include an unrestricted matching for the *same* list on the entire real ball.

### 4.3. Counting edges in an orbit

Let \(\Phi\) be a free group with free generators \(g_i\) that acts on a set \(X\). For all \(x\in X\) and all \(i\) join \(x\) to \(g_ix\) by an edge with label \(i\). Edges with different labels or different starting points are different edges, even if they have the same ends. How many edges can a finite part of this graph have?

**Lemma 4 (edges in an orbit).** Let \(Y\) be a finite nonempty set of points in one orbit of \(\Phi\), and let \(K\) be a finite set of edges with both ends in \(Y\). If the stabilizer of a point of \(Y\) is generated by \(r\) elements, then
\[
 |K|+1\le|Y|+r .
\]
In particular, if all stabilizers of points in a finite set \(Y\subseteq X\) are cyclic, possibly trivial, then every finite set \(K\) of edges with both ends in \(Y\) satisfies
\[
           |K|\le|Y|. \tag{8}
\]

**Proof.** The second statement follows from the first one with \(r=1\), applied in each orbit. For the first statement we compare two numbers of possibilities. Put a bit, 0 or 1, on every edge in \(K\), and the bit 0 on all other edges. There are \(2^{|K|}\) ways to do this. For \(g\in\Phi\) and \(x\in X\) write \(g\) as a word in the generators and their inverses, and follow the corresponding edges from \(x\) to \(gx\). Let \(\beta_g(x)\) be the sum modulo two of the bits on this walk. It does not depend on the word, because a step and its immediate reversal have the same bit. So
\[
 \beta_{gh}(x)=\beta_g(hx)+\beta_h(x)\qquad(g,h\in\Phi). \tag{9}
\]
Let \(h_1,\ldots,h_r\) generate the stabilizer of \(x_0\in Y\). For every \(y\in Y\) choose \(\gamma_y\in\Phi\) with \(\gamma_yx_0=y\), and take \(\gamma_{x_0}=1\). We show that the bits
\[
 \beta_{h_1}(x_0),\ldots,\beta_{h_r}(x_0)\quad\text{and}\quad\beta_{\gamma_y}(x_0),\ y\in Y\setminus\{x_0\},
\]
determine all bits on \(K\). By (9) the map \(g\mapsto\beta_g(x_0)\) is a homomorphism on the stabilizer of \(x_0\). So the first \(r\) bits determine it there. For an edge in \(K\) from \(x\) to \(y=g_ix\) the element \(\gamma_y^{-1}g_i\gamma_x\) fixes \(x_0\), and by (9) its value at \(x_0\) is the sum of \(\beta_{\gamma_x}(x_0)\), the bit on the edge and \(\beta_{\gamma_y}(x_0)\). So the bit on the edge is determined. Therefore \(2^{|K|}\leq2^{r+|Y|-1}\). \(\square\)

**Lemma 5 (two directions).** In the situation of (8) let \(\Phi\) have the free generators \(g_1,g_2\), and let all stabilizers be cyclic. Then for any finite sets \(Y_1,Y_2\subseteq X\)
\[
 |Y_1\cap Y_2|\le\#\{x\in Y_1:g_1x\notin Y_1\}+\#\{x\in Y_2:g_2x\notin Y_2\}.
\]

**Proof.** For \(i=1,2\) take the edges from \(x\) to \(g_ix\) with \(x\in Y_i\) and \(g_ix\in Y_i\). Their number is \(|Y_1|+|Y_2|\) minus the right side of the claim. All their ends lie in \(Y_1\cup Y_2\). So by (8) their number is at most \(|Y_1\cup Y_2|=|Y_1|+|Y_2|-|Y_1\cap Y_2|\). \(\square\)

We will also use three elementary facts about a free group.

* A commutative subgroup is cyclic. Indeed subgroups of free groups are free, and a free group with two free generators is not commutative.
* If \(g\) commutes with \(b^i\), where \(b\) is one of the free generators and \(i\neq0\), then \(g\) is a power of \(b\). Otherwise \(g=b^{s}wb^{s'}\) with a nonempty reduced word \(w\) that neither begins nor ends with a power of \(b\). Then \(b^ig\) and \(gb^i\) are different reduced words.
* Counting the exponents of one free generator in a word gives a homomorphism to \(\mathbb Z\).

## 5. A construction in every dimension

### 5.1. Why one translated motion can save a piece

We now construct \(4m-2\) slots. Use row numbers \(0,\ldots,m-1\). The list for row zero consists of the identity, a rotation \(b\) and a motion \(t\) moving the origin. Every other row gets three rotations. Rotations alone cannot bring a new point to the center. So in all rows but one the center must come from a different source. In row zero \(t\) takes care of that, and in row one the center is its own source. Only the remaining \(m-2\) rows need a fourth motion. For clopen pieces we have to treat small balls about the center in the same way.

The danger lies in row zero. A set of targets with very few extra neighbors would give long strings of sources along \(b\)-orbits. Many points \(y\) in those strings must also have \(t^{-1}y\) in the same finite source set. Lemma 5 bounds this overlap by looking at the two motions \(b\) and \(t^{-1}bt\) at once. They share a fixed point \(c\). We exclude it from that count and deal separately with the possibility that only one point on the axis of \(b\) remains.

### 5.2. Building the rotations

We need cyclic stabilizers and also some control of the positions of a few small balls. Satô proved the cyclic stabilizer result for nonzero rational vectors [Sat02, Corollary 0, p. 390]. See also [Rev34, §8]. Here we give the details for the additional requirements, including stabilizers at real vectors.

**Lemma 6 (the rotations).** For every \(n\geq3\) there are rotations \(b,\sigma\in SO_n(\mathbb Q)\) and a vector \(e\in\mathbb Q^n\) with \(be=e\) and the following properties. Put \(E=\{x\in\mathbb R^n:bx=x\}\), and let \(v=\operatorname{pr}(\sigma e)-\sigma e\), where \(\operatorname{pr}\) is the orthogonal projection of \(\mathbb R^n\) onto \(E\).

(i) \(b\) and \(\sigma\) freely generate a free group \(\Phi\), and the stabilizer in \(\Phi\) of every nonzero vector of \(\mathbb R^n\) is cyclic.

(ii) For \(j\neq0\) the rotation \(b^j\) fixes no vector outside \(E\).

(iii) The vectors \(b^jv\), \(j\in\mathbb Z\), span the orthogonal complement \(E^\perp\) of \(E\).

(iv) The vectors \(z_0=-\sigma^{-1}v\), \(z_1=\sigma^{-1}(z_0-v)\) and \(z_2=\sigma^{-1}(bz_0-v)\) do not lie in \(E\), and \(\|z_0\|<\|z_1\|<\|z_2\|\).

The vector \(v\) is rational, because \(E\) is spanned by rational vectors, and it is orthogonal to \(E\).

**Proof.** We first look at blocks of dimension three, four and five, and then we add blocks.

*Two quaternions.* We use two rational quaternions of norm one,
\[
u=\frac{-3+4\mathbf i}5\qquad\text{and}\qquad s=\frac{-3+4\mathbf k}5.
\]
Here \(\mathbf i^2=\mathbf j^2=\mathbf k^2=\mathbf i\mathbf j\mathbf k=-1\), and the quaternion norm is the sum of the coordinate squares. Both \(u\) and \(s\) are squares of quaternions of norm one, namely of \((1+2\mathbf i)/\sqrt5\) and \((1+2\mathbf k)/\sqrt5\). Call \(u,s\) and their inverses *letters*. For a letter \(q\) the quaternion \(5q\) has integral coordinates, its real part is \(-3\) and its norm is 25.

(10) *If \(q_1q_2\cdots q_l\), \(l\geq1\), is a reduced word in the letters, then the integral quaternion \(5^lq_1\cdots q_l\) is not divisible by 5.*

This is the case \(p=5\) of the factorization in [LPS88, Lemma 3.1] applied to doubled letters. Indeed each \(5q\) is the square of one of \(1\pm2\mathbf i,1\pm2\mathbf k\), and expanding the squares preserves reduction. We give a direct proof.

Let \(Q=5q\) and \(Q'=5q'\) for two letters. The conjugate of \(QQ'\) is \(\overline{Q'}\,\overline Q\), so \(QQ'+\overline{Q'}\,\overline Q=2\operatorname{Re}(QQ')\). Multiply by \(Q\) from the right. This gives
\[
 QQ'Q=2\operatorname{Re}(QQ')\,Q-25\,\overline{Q'} .
\]
The real part of \(QQ'\) is \(-7\) if \(q'=q\), \(25\) if \(q'=q^{-1}\), and \(9\) otherwise. So modulo 5 the product \(QQ'Q\) is a nonzero multiple of \(Q\) unless \(q'=q^{-1}\). Now suppose that \(l\geq2\) and that \(Q_1Q_2\cdots Q_l\) is divisible by 5, where \(Q_i=5q_i\). Multiply by \(Q_2\) from the left. Modulo 5 the result is a nonzero multiple of \(Q_2\cdots Q_l\), since \(q_1\neq q_2^{-1}\). So \(Q_2\cdots Q_l\) is divisible by 5 too. After finitely many steps we would find that \(Q_l\) is divisible by 5, but its real part is \(-3\).

It follows that a nonempty reduced word in the letters is never a real number, because its norm is one and \(5^l\) and \(-5^l\) are divisible by 5. So \(u\) and \(s\) freely generate a free group, and \(1\) is its only real element. In particular \(u^l\) is not real for \(l\neq0\). Hence \(\theta/\pi\) is irrational, where \(\theta\) is the angle with \(\cos\theta=-3/5\) and \(\sin\theta=4/5\).

Let \(\Phi\) be the free group on two letters \(b\) and \(\sigma\). A homomorphism \(\psi\) from \(\Phi\) to the unit quaternions that takes \(b\) and \(\sigma\) to positive powers of \(u\) and \(s\) is injective, since it takes reduced words to reduced words. Also \(\psi(g)\) is real only for \(g=1\).

*Blocks of dimension three.* Let \(N\geq1\), \(\psi(b)=u^N\) and \(\psi(\sigma)=s\). On the purely imaginary quaternions let \(g\in\Phi\) act by \(x\mapsto\psi(g)x\psi(g)^{-1}\). This preserves the norm and the imaginary subspace, and in the basis \(\mathbf i,\mathbf j,\mathbf k\) the entries are rational. An element \(g\) fixes \(x\) if and only if \(\psi(g)\) commutes with \(x\). Two quaternions that commute with the same quaternion \(x\) commute with each other, unless \(x\) is real. So the stabilizers of nonzero vectors are commutative subgroups of a free group, and hence cyclic. The rotation \(b\) fixes the line \(\mathbb R\mathbf i\) and turns the plane spanned by \(\mathbf j\) and \(\mathbf k\) through the angle \(2N\theta\). In this block take \(e=\mathbf i\), and put \(f=\mathbf j\).

*Blocks of dimension four.* Let \(\psi(b)=u\) and \(\psi(\sigma)=s^2\), and let \(\chi\) be the homomorphism with \(\chi(b)=u\) and \(\chi(\sigma)=1\). Let \(g\in\Phi\) act on all quaternions by \(x\mapsto\psi(g)x\chi(g)^{-1}\). This preserves the norm, and in the basis \(1,\mathbf i,\mathbf j,\mathbf k\) the entries are rational. If \(g\) fixes \(x\neq0\), then \(\psi(g)=x\chi(g)x^{-1}\) lies in the commutative group \(x\langle u\rangle x^{-1}\). So the stabilizer of \(x\) is commutative, and hence cyclic. The rotation \(b\) fixes the plane spanned by \(1\) and \(\mathbf i\), and it turns the plane spanned by \(\mathbf j\) and \(\mathbf k\) through \(2\theta\). In this block take \(e=1\), and put \(f=\mathbf k\).

*The vectors \(z_i\) in these blocks.* We have \(s^2=(-7-24\mathbf k)/25\). In dimension three \(\sigma x=sxs^{-1}=s^2x\) for \(x=\mathbf i,\mathbf j\), because these two anticommute with \(\mathbf k\). So in both dimensions
\[
 \sigma e=\frac{-7e-24f}{25},\qquad\sigma f=\frac{24e-7f}{25},
\]
where \(e\in E\) and \(f\in E^\perp\) are orthogonal unit vectors. Hence \(v=\frac{24}{25}f\) and
\[
 z_0=\tfrac{24}{625}(24e+7f),\qquad
 \sigma z_1=\tfrac{24}{625}(24e-18f),\qquad
 \sigma z_2=\tfrac{24}{625}(24e+7bf-25f).
\]
Here \(bf\) is orthogonal to \(e\), and \(C=bf\cdot f<1\). Without the factor \((24/625)^2\) the squares of the three norms are \(625\), \(900\) and \(1250-350C\). They increase. Without the factor \(24/625\) the inner products of \(z_0,z_1,z_2\) with \(f\) are \(7\), \(702/25\) and \((751-49C)/25\), as we see by taking the inner products of \(\sigma z_1\) and \(\sigma z_2\) with \(\sigma f\). They are positive, so none of the three vectors lies in \(E\).

*A block of dimension five.* Let \(\psi(b)=u^2\) and \(\psi(\sigma)=s\). Let \(\Phi\) act on the symmetric \(3\times3\) matrices \(X\) with trace zero by \(X\mapsto gXg^{-1}\), where \(g\) also stands for the rotation \(x\mapsto\psi(g)x\psi(g)^{-1}\) of \(\mathbb R^3\). This preserves the inner product \(\operatorname{tr}(XY)\). Let \(e_{ij}\) be the symmetric matrix with entry 1 in the positions \((i,j)\) and \((j,i)\) and entry 0 elsewhere, and let \(d=\operatorname{diag}(1,-1,0)\). The matrices
\[
\operatorname{diag}(1,1,-2),\quad e_{12}+e_{13}+e_{23},\quad -e_{12}+e_{13}-d,\quad -e_{12}+e_{23}+d,\quad -e_{13}+e_{23}-d
\]
are pairwise orthogonal, and \(\operatorname{tr}(X^2)=6\) for each of them. In this basis \(\Phi\) therefore acts by rational orthogonal matrices.

Let \(X\neq0\) be a matrix in this space. It is not a multiple of the identity, so one of its eigenspaces in \(\mathbb R^3\) is a line. Let \(y\neq0\) lie on this line. An element \(g\) of \(\Phi\) that fixes \(X\) commutes with \(X\), so it maps this line to itself, and \(gy=\pm y\). Suppose that \(gy=-y\). For the quaternion \(q=\psi(g)\) and the imaginary quaternion \(y\) this means \(qy+yq=0\). The imaginary part of \(qy+yq\) is \(2\operatorname{Re}(q)\,y\). So \(q\) is purely imaginary, and \(\psi(g^2)=q^2=-1\) is real. Hence \(g^2=1\), but \(g\neq1\) and \(\Phi\) is torsion-free. So all elements of the stabilizer of \(X\) fix the same nonzero vector \(y\) of \(\mathbb R^3\), and the stabilizer is cyclic as in dimension three.

The rotation \(b\) fixes the multiples of \(e=\operatorname{diag}(2,-1,-1)\), and it turns the planes spanned by \(e_{12},e_{13}\) and by \(e_{23},\operatorname{diag}(0,1,-1)\) through \(\pm4\theta\) and \(\pm8\theta\). A computation gives
\[
\sigma e=\frac1{625}\begin{pmatrix}-478&504&0\\504&1103&0\\0&0&-625\end{pmatrix},
\qquad
v=-\frac{72}{625}\bigl(7e_{12}+12\operatorname{diag}(0,1,-1)\bigr)
\]
and
\[
z_0=\frac{72}{5^8}\begin{pmatrix}9264&-1673&0\\-1673&-1764&0\\0&0&-7500\end{pmatrix},
\qquad
\sigma z_1=\frac{72}{5^8}\begin{pmatrix}9264&2702&0\\2702&5736&0\\0&0&-15000\end{pmatrix}.
\]
The matrix \(z_0\) is not a multiple of \(e\). The entries of \(\sigma z_1\) in the positions \((1,1)\) and \((1,2)\) have the same sign and those of \(\sigma e\) have different signs, so \(z_1\notin E\). The matrix \(\sigma z_2=bz_0-v\) has a nonzero entry in the position \((1,3)\), because \(b\) turns the entry of \(z_0\) in the position \((1,2)\) partly into this position. The entry of \(\sigma e\) there is zero, so \(z_2\notin E\). The squares of the norms of \(z_0,z_1,z_2\), divided by \(\|v\|^2\), are
\[
 1,\qquad\frac{57332}{24125}=2.376\ldots,\qquad\frac{113298687556}{47119140625}=2.404\ldots
\]

*Sums of blocks.* Write \(\mathbb R^n\) as the orthogonal sum of a first block of dimension three, four or five and of further blocks of dimension three. If the first block has dimension three, let \(N=1\) there. The exponents \(N\) of the further blocks will be chosen in a moment. Let \(e\) be the sum of the vectors \(e\) of the blocks. Then \(v,z_0,z_1,z_2\) are the sums of the corresponding vectors of the blocks. Now (iv) follows, because the norms increase in every block and the vectors \(z_i\) have components outside \(E\). In every block \(b\) and \(\sigma\) are squares of other linear isometries, because \(u\) and \(s\) are squares of quaternions of norm one. So \(b\) and \(\sigma\) have determinant one. A nonzero vector has a nonzero component in some block, and its stabilizer is contained in the stabilizer of this component. So the stabilizers of nonzero vectors are cyclic. If \(g\in\Phi\) acts as the identity, then it belongs to the stabilizer of \(e\), which contains \(b\), and to the stabilizer of \(\sigma e\), which contains \(\sigma b\sigma^{-1}\). So \(g\) commutes with \(b\) and with \(\sigma b\sigma^{-1}\). Hence it is a power of each of them, and \(g=1\). This proves (i). In each block \(b^j\) turns the planes orthogonal to \(E\) through nonzero multiples of \(\theta\), so (ii) holds because \(\theta/\pi\) is irrational.

It remains to choose the exponents so that (iii) holds. For one block of dimension three or four \(v\neq0\) and \(bv\) are independent vectors in the plane \(E^\perp\). Now let \(V\) be a sum of blocks for which (iii) holds, with the vector \(v\), and let \(V'\) be a new block of dimension three with exponent \(N\) and with the vector \(v'\). On the plane of \(V'\) orthogonal to \(E\) the map \(b+b^{-1}\) is multiplication by \(2\cos(2N\theta)\). These numbers are different for different \(N\), because \(\theta/\pi\) is irrational. So we can choose \(N\) such that \(2\cos(2N\theta)\) is not an eigenvalue of \(b+b^{-1}\) on \(V\). Then \(D=b+b^{-1}-2\cos(2N\theta)\) is invertible on \(V\) and zero on that plane. The span of all vectors \(b^j(v+v')\) contains \(D(v+v')=Dv\) and its images under the powers of \(b\). These span \(D(E^\perp\cap V)=E^\perp\cap V\). So this span contains \(v\), hence also \(v'\) and all vectors \(b^jv'\). Thus it is the whole of \(E^\perp\).

The same argument proves (iii) for the block of dimension five. There the vector \(v\) has a nonzero component in both planes, and \(b+b^{-1}\) is multiplication by \(2\cos4\theta\) on the first plane and by the different number \(2\cos8\theta\) on the second one. \(\square\)

### 5.3. The other rotations and the translated motion

From here to the end of Section 6 let \(P\) be the rational ball of Theorem 1 or the real ball of the same radius, open or closed. We define all sets of points by inequalities. For the rational ball we take only the rational points that satisfy them. All motions will be rational, and they are the same in all three cases.

Fix \(b,\sigma,e,v,E\) and \(\Phi\) as in Lemma 6.

(11) *If \(g\in\Phi\) is not a power of \(b\), then \(gE\cap E=\{0\}\).* Suppose that \(x\neq0\) and \(gx\) both lie in \(E\). Then \(b\) and \(g^{-1}bg\) fix \(x\), so by (i) they commute. Hence \(g^{-1}bg\) is a power of \(b\), and counting the exponents of \(b\) gives \(g^{-1}bg=b\). So \(g\) commutes with \(b\), and \(g\) is a power of \(b\).

*The rotations \(a_{j,i}\).* The elements \(\sigma^lb\sigma^{-l}\), \(l\geq0\), freely generate a free group, because in a reduced word in these elements a nonzero power of \(\sigma\) remains between any two consecutive powers of \(b\) with different \(l\). Let \(\mathcal Y_1,\ldots,\mathcal Y_4\) be disjoint sets that consist of \(3(m-1)\) elements \(\sigma^lb\sigma^{-l}\), \(l\ge1\), each, and let \(\Lambda_i\) be the group generated by \(b\) and \(\mathcal Y_i\). Then \(\Lambda_i\cap\Lambda_{i'}=\langle b\rangle\) for \(i\neq i'\).

Let \(z\) be one of the points \(z_0,z_1,z_2\). Suppose that nontrivial elements \(g\in\Lambda_i\) and \(g'\in\Lambda_{i'}\) with \(i\neq i'\) fix \(z\). They lie in an infinite cyclic group, so they have a common power \(g^p=g'^q\neq1\). This element lies in \(\Lambda_i\cap\Lambda_{i'}\), so it is a nontrivial power of \(b\) that fixes \(z\). By (ii) this contradicts \(z\notin E\). So each of the three points is fixed by a nontrivial element of at most one of the four groups. Hence there is a group among them, which we call \(\Lambda\), in which only \(1\) fixes one of the three points. Denote the elements of the corresponding set \(\mathcal Y_i\) by \(a_{j,i}\), \(1\leq j<m\), \(1\leq i\leq3\).

(12) *The elements \(b\) and \(a_{j,i}\), \(1\leq j<m\), \(1\leq i\leq3\), freely generate \(\Lambda\), and no element of \(\Lambda\) except \(1\) fixes one of the points \(z_0,z_1,z_2\).*

Several times we will find that some word is a power of \(b\). A reduced word in the letters \(b^{\pm1}\) and \(a_{j,i}^{\pm1}\) is a power of \(b\) only if it contains no letter \(a_{j,i}^{\pm1}\).

*How far \(b\) moves a point.* The vector \(by-y\) is zero exactly for \(y\in E\).

(13) *There are a number \(\kappa>0\) and a positive integer \(L\) such that for every \(y\in\mathbb R^n\) at least one of the points \(y,by,\ldots,b^{L-1}y\) has inner product at least \(\kappa\|by-y\|\) with \(v\).*

Neither side of the inequality \(b^iy\cdot v\geq\kappa\|by-y\|\) changes if we replace \(y\) by its projection to \(E^\perp\). So let \(y\in E^\perp\) be a unit vector. We first show that \(b^iy\cdot v>0\) for some \(i\geq0\). The map \(b-1\) is invertible on \(E^\perp\), so \(y=bx-x\) with \(x\in E^\perp\). If \(b^iy\cdot v\leq0\) for all \(i\geq0\), then the numbers
\[
 \sum_{i<N}b^iy\cdot v=(b^Nx-x)\cdot v
\]
start with 0 at \(N=0\) and never increase. But \(b^Nx\) comes arbitrarily close to \(x\) for arbitrarily large \(N\). Indeed a subsequence of the points \(b^Nx\) converges. So it contains two points \(b^{N'}x\) and \(b^{N''}x\) that are as close to each other as we like, with \(N''-N'\) as large as we like, and \(x\) and \(b^{N''-N'}x\) have the same distance. So all these sums are 0, and \(b^iy\cdot v=0\) for all \(i\geq0\). The span of the vectors \(b^{-i}v\), \(i\geq0\), is mapped into itself by \(b^{-1}\), and hence onto itself. By (iii) it is \(E^\perp\). So \(y=0\), a contradiction.

The inequality \(b^iy\cdot v>0\) remains true for all points close to \(y\), with the same \(i\). The unit sphere of \(E^\perp\) is compact. So there are \(L\) and \(\kappa\) such that for every unit vector \(y\in E^\perp\) one of the numbers \(b^iy\cdot v\), \(0\leq i<L\), is at least \(2\kappa\). Since \(\|by-y\|\leq2\|y\|\), this proves (13).

Put \(M=100L\), and let \(\mathcal W\) be the finite set of all products of at most \(2M+6\) factors from \(b^{\pm1}\) and the elements \(a_{j,i}^{\pm1}\).

*The motion \(t\).* Let \(\lambda>0\) be a rational number, which will be chosen small, and put
\[
w=\lambda v,\qquad t(x)=\sigma x+w,\qquad c=\lambda e.
\]
Then \(tc=\lambda(\sigma e+v)=\lambda\operatorname{pr}(\sigma e)\) lies in \(E\).

(14) *The motions \(b\) and \(b'=t^{-1}bt\) both fix the rational point \(c\), and \(tc\neq c\).* Indeed \(btc=tc\). If \(tc=c\), then \(\operatorname{pr}(\sigma e)=e\). Since \(\sigma e\) is as long as \(e\), this gives \(\sigma e=e\) and \(v=0\), which contradicts (iv).

The linear parts of \(b\) and \(b'\) are \(b\) and \(\sigma^{-1}b\sigma\). From \(\sigma z_0=-v\), \(\sigma z_1=z_0-v\) and \(\sigma z_2=bz_0-v\) we get
\[
 \|tx\|=\|x-\lambda z_0\|,\qquad
 \|t^2x\|=\|x-\lambda z_1\|,\qquad
 \|tb^{-1}tx\|=\|x-\lambda z_2\| .
 \tag{15}
\]

### 5.4. A cap and a ball to be matched in advance

*The cap.* Near the ends of the axis of \(b\) the motion \(t^{-1}\) may take points out of the ball, even at the places where (13) helps most. We reserve a small cap there. Choose real numbers
\[
\frac{\lambda\|v\|^2}{2\kappa}<\alpha_1<\frac{\lambda\|v\|^2}{\kappa},\qquad\|w\|^2<\alpha_2<2\|w\|^2
\]
such that \(\alpha_1^2\) and \(r^2-\alpha_2\) are irrational, and put
\[
R=\{y\in P:\|by-y\|<\alpha_1,\ r^2-\|y\|^2<\alpha_2\}.
\]
Since \(\|by-y\|^2\) and \(\|y\|^2\) are rational for rational \(y\), the set \(R\) is clopen in the rational ball. Also \(bR=R\).

(16) *Let \(y\in P\setminus R\). If \(y\in E\), or if \(y\cdot v\geq\kappa\|by-y\|\), then \(t^{-1}y\in P\).* We have
\[
 \|t^{-1}y\|^2=\|y-w\|^2=\|y\|^2-2y\cdot w+\|w\|^2,
\]
and \(y\cdot w\geq0\) in both cases. If \(r^2-\|y\|^2\geq\alpha_2\), then this is at most \(r^2-\alpha_2+\|w\|^2<r^2\). Otherwise \(\|by-y\|\geq\alpha_1\), because \(y\notin R\). So \(y\notin E\), and \(2y\cdot w\geq2\lambda\kappa\alpha_1>\|w\|^2\). Hence \(\|t^{-1}y\|<\|y\|\).

*How small \(\lambda\) is.* We choose \(\lambda\) so small that the following three statements hold.

(17) \(gR\cap R=\varnothing\) for all \(g\in\mathcal W\) that are not powers of \(b\).

(18) \(tR\cap E=\varnothing\), and \(b^itR\cap tR=\varnothing\) for \(1\leq i<M\).

(19) \(R\) and \(tR\) are contained in \(\{\|y\|>r/2\}\), and \(\|\lambda v\|,\|\lambda z_0\|,\|\lambda z_1\|,\|\lambda z_2\|\) are smaller than \(r/4\).

This is possible. Suppose that \(g\in\Phi\) is not a power of \(b\). By (11) the linear map \(y\mapsto(by-y,\,bgy-gy)\) is injective. So there is \(\varepsilon>0\) such that
\[
 \varepsilon\|y\|\leq\|by-y\|+\|bgy-gy\|\qquad\text{for all }y\in\mathbb R^n.
\]
We take one \(\varepsilon\) for the finitely many elements \(g\) in (17), for \(\sigma\) and for the elements \(\sigma^{-1}b^i\sigma\), \(1\leq i<M\). The last ones are not powers of \(b\), because the exponents of \(b\) would show that \(\sigma^{-1}b^i\sigma\) is \(b^i\) and that \(\sigma\) commutes with \(b^i\). As \(\lambda\) tends to zero, so do \(\alpha_1\), \(\alpha_2\) and \(w\). Choose \(\lambda\) so small that the four norms in (19) are less than \(r/4\) and \(2\alpha_1+4\|w\|<\varepsilon r/2\). For \(y\in R\) we have \(\|y\|^2>r^2-2\|w\|^2>(3r/4)^2\), since \(w=\lambda v\). Thus \(\|ty\|\geq\|y\|-\|w\|>r/2\), proving (19). Now let \(y,y'\in R\). Then \(\|y\|>r/2\), and \(\|by-y\|\) and \(\|by'-y'\|\) are smaller than \(\alpha_1\).

* If \(gy=y'\) for an element \(g\) in (17), then the inequality gives \(\varepsilon r/2<2\alpha_1\), which is false.
* If \(ty\in E\), then \(b\sigma y-\sigma y=w-bw\). For \(g=\sigma\) we get \(\varepsilon r/2<\alpha_1+2\|w\|\), which is false.
* If \(b^ity=ty'\), then \(\sigma^{-1}b^i\sigma y=y'+\sigma^{-1}(w-b^iw)\). For \(g=\sigma^{-1}b^i\sigma\) we get \(\varepsilon r/2<2\alpha_1+4\|w\|\), which is false.

*The ball at the center.* For \(\varrho>0\) let \(\beta\) be the ball of radius \(\varrho\) about \(0\), without its boundary, and let \(B=t^{-1}\beta\). By (15) the sets
\[
 \beta,\qquad B=t^{-1}\beta,\qquad t^{-1}B,\qquad t^{-1}bB
\]
are the balls of radius \(\varrho\) about \(0,\lambda z_0,\lambda z_1,\lambda z_2\), and \(t\beta\) is the ball of this radius about \(\lambda v\). The norms of the first four centers are different by (iv). By (12) an element \(g\neq1\) of \(\Lambda\) moves each of the points \(\lambda z_0,\lambda z_1,\lambda z_2\). The point \(\lambda v\) does not lie in \(E\), and \(b^i\) moves it for \(i\neq0\). So we can choose \(\varrho\) with irrational square and so small that the following statements hold.

(20) The balls \(\beta\), \(B\), \(t^{-1}B\) and \(t^{-1}bB\) are contained in \(\{\|y\|<r/2\}\), and no two of them contain points with the same norm.

(21) If \(Z\) is one of the balls \(B,t^{-1}B,t^{-1}bB\), then \(gZ\cap Z=\varnothing\) for \(g\in\mathcal W\setminus\{1\}\).

(22) The ball \(t\beta\) is contained in \(\{\|y\|<r/2\}\setminus E\), and \(b^it\beta\cap t\beta=\varnothing\) for \(1\leq i<M\).

For the rational ball \(\beta\) and \(B\) are clopen.

### 5.5. The remaining graph

![In row zero the cap stays and a small ball goes to the center. The other rows take the center from two smaller balls inside the central ball.](figures/centers.png)
*Figure 3. The three-copy case. In row zero the cap \(R\) goes by the identity, and \(t\) takes the ball \(B\) to the center. The central ball \(\beta\) is then left for rows one and two. Row one takes the smaller ball \(\beta'\) from itself. Row two takes it from \(H_2\) by a translation, which is the only extra slot. Rotations complete the matching inside \(\beta\) for rows one and two. The remaining graph still includes the label \(t\) in row zero. Positions are schematic.*

By (19) and (20) the sets \(R\), \(\beta\) and \(B\) are pairwise disjoint. Put
\[
P'=P\setminus(R\cup\beta\cup B),\qquad
T_0=\bigl(P\setminus(R\cup\beta)\bigr)\times\{0\},\qquad
T_j=(P\setminus\beta)\times\{j\}\quad(1\leq j<m).
\]
The points of \(P'\) are the sources, and those of \(T_0,\ldots,T_{m-1}\) are the targets. Join a source \(x\) to \((x,0)\), \((bx,0)\), \((tx,0)\) and to \((a_{j,i}x,j)\) for \(1\leq j<m\) and \(1\leq i\leq3\), whenever the second point is a target. This graph \(G\) is given by \(3m\) maps. For the rational ball they are homeomorphisms between clopen sets.

Suppose that \(G\) has a perfect matching. It cuts \(P'\) into sets \(C_{j,i}\), \(0\leq j<m\), \(1\leq i\leq3\), with
\[
P\setminus(R\cup\beta)=C_{0,1}\sqcup bC_{0,2}\sqcup tC_{0,3},\qquad
P\setminus\beta=\bigsqcup_{i=1}^3a_{j,i}C_{j,i}\quad(1\leq j<m).
\]
Add \(R\) to \(C_{0,1}\) and \(B\) to \(C_{0,3}\). Since \(tB=\beta\), row zero is now complete. The other rows still have to cover \(\beta\), and exactly the points of \(\beta\) are left for this.

### 5.6. The center in the other rows

Both here and in the graph \(G\) most of the work is done by the rows of three rotations. The following count is used in both places. For a finite set \(Y\) of points call \(x\in Y\) an **end** of \(Y\) if \(bx\notin Y\).

**Lemma 7 (rows of three rotations).** Let \(F\) be a finite set of pairs \((y,j)\) with \(y\in\mathbb R^n\setminus\{0\}\) and \(1\leq j<m\).

(a) Let \(Y\) be a finite set of nonzero points with \(k\) ends. Then there are at most \(|F|+k\) triples \((y,j,i)\) with \((y,j)\in F\), \(1\leq i\leq3\) and \(a_{j,i}^{-1}y\in Y\).

(b) Let \(A\) be a set of points such that \(gA\cap A=\varnothing\) for every product \(g\neq1\) of at most four factors \(a_{j,i}^{\pm1}\). Then for every pair \((y,j)\) there is at most one \(i\) with \(a_{j,i}^{-1}y\in A\). Suppose that \(F\) contains \(p\) pairs for which there is such an \(i\). Then the points \(a_{j,k}^{-1}y\), \(k\neq i\), of these pairs are \(2p\) different points.

**Proof.** (a) Put \(y_j=a_{j,1}^{-1}y\) for \((y,j)\in F\). We use the elements \(b\) and \(a_{j,1}^{-1}a_{j,2}\), \(a_{j,1}^{-1}a_{j,3}\), \(1\leq j<m\). They are free generators, because together with the elements \(a_{j,1}\) they freely generate \(\Lambda\). In the graph of §4.3 for these generators take two kinds of edges. The first kind are the \(|Y|-k\) edges from \(x\) to \(bx\) with \(x,bx\in Y\). The second kind belong to the triples of the lemma with \(i\neq1\). Such a triple gives the edge from \(x=a_{j,i}^{-1}y\) to \(a_{j,1}^{-1}a_{j,i}x=y_j\), and different triples give different edges. By (i) and (8) the number of all these edges is at most
\[
 |Y\cup\{y_j:(y,j)\in F\}|\leq|Y|+\#\{(y,j)\in F:y_j\notin Y\}.
\]
The triples with \(i=1\) belong to the pairs \((y,j)\in F\) with \(y_j\in Y\). Add their number on both sides. This gives (a).

(b) If \(a_{j,i}^{-1}y\) and \(a_{j,k}^{-1}y\) lie in \(A\) and \(i\neq k\), then \(a_{j,k}^{-1}a_{j,i}\neq1\) takes a point of \(A\) to a point of \(A\), which is impossible. Now let \((y,j)\) and \((y',j')\) be pairs with \(a_{j,i}^{-1}y\in A\) and \(a_{j',i'}^{-1}y'\in A\), and suppose that \(a_{j,k}^{-1}y=a_{j',k'}^{-1}y'\) with \(k\neq i\) and \(k'\neq i'\). Then the element
\[
 (a_{j',k'}^{-1}a_{j',i'})^{-1}\,a_{j,k}^{-1}a_{j,i}
\]
takes the point \(a_{j,i}^{-1}y\) of \(A\) to the point \(a_{j',i'}^{-1}y'\) of \(A\). So it is \(1\). The two reduced words \(a_{j,k}^{-1}a_{j,i}\) and \(a_{j',k'}^{-1}a_{j',i'}\) are equal, that is, \(j=j'\), \(k=k'\), \(i=i'\), and then \(y=y'\). \(\square\)

A first consequence concerns sources.

(23) *Let \(X\) be a finite set of nonzero points. There are at least \(2|X|\) different pairs \((a_{j,i}x,j)\) with \(x\in X\), \(1\leq j<m\), \(1\leq i\leq3\).* Let \(F\) be the set of these pairs. Every \(x\in X\) belongs to \(3(m-1)\) triples in (a), for \(Y=X\). So \(3|X|\leq3(m-1)|X|\leq|F|+|X|\).

Now we match the points of \(\beta\) with the \(m-1\) copies of \(\beta\) in the rows \(1,\ldots,m-1\). Choose different rational numbers \(\mu_2,\ldots,\mu_{m-1}>0\) with \(\|\mu_jz_0\|<\varrho\). For \(\varrho'>0\) let \(\beta'\) be the ball of radius \(\varrho'\) about \(0\) and \(H_j\) the ball of this radius about \(\mu_jz_0\), \(2\leq j<m\), all without their boundaries. By (12) every \(g\neq1\) in \(\Lambda\) moves \(z_0\). So we can choose \(\varrho'\) with irrational square and so small that the balls \(\beta',H_2,\ldots,H_{m-1}\) are contained in \(\beta\), that no two of them contain points with the same norm, and that \(gH_j\cap H_j=\varnothing\) for every product \(g\neq1\) of at most four factors \(a_{j,i}^{\pm1}\).

Row one takes \(\beta'\) from \(\beta'\) by the rotation \(a_{1,1}\). For \(2\leq j<m\) row \(j\) takes \(\beta'\) from \(H_j\) by the translation \(x\mapsto x-\mu_jz_0\). This is the fourth motion of row \(j\). It remains to match the points of \(\beta\setminus(\beta'\cup H_2\cup\cdots\cup H_{m-1})\) with the points of \((\beta\setminus\beta')\times\{1,\ldots,m-1\}\). For this we use only the rotations \(a_{j,i}\) in row \(j\). All of them preserve \(\beta\setminus\beta'\).

In this graph every finite set has at least \(4/3\) times as many neighbors as elements. For sources this follows from (23). Let \(F\) be a finite set of targets, and let \(Y\) be the set of their neighbors. Apply Lemma 7(b) to \(A=H_2\cup\cdots\cup H_{m-1}\). Its assumption holds, because points in different balls \(H_j\) have different norms. Let \(p\) be the number of targets \((y,j)\) in \(F\) for which one of the points \(a_{j,i}^{-1}y\) lies in \(A\), and let \(q\) be the number of all others. By (b) there are two \(i\) with \(a_{j,i}^{-1}y\in Y\) for each of the first targets. For each of the others there are three, although two of the three points can be equal. So (a) gives \(2p+3q\leq p+q+|Y|\), that is, \(p+2q\leq|Y|\). By (b) also \(2p\leq|Y|\). Twice the first inequality plus the second one gives \(4(p+q)\leq3|Y|\).

By the matching principles of §4.1 this graph has a perfect matching. For the rational ball its pieces are clopen. Add its pieces to the sets \(C_{j,i}\), and add \(\beta'\) to \(C_{1,1}\). Now the pieces of every row are moved onto a partition of \(P\). There are three slots in row zero, three in row one and four in each other row. This makes \(3+3+4(m-2)=4m-2\) slots. The upper bound \(4m-2\) follows once we know that \(G\) has a perfect matching too.

## 6. Why all finite sets expand

### 6.1. Targets that have lost a source

By (23) every finite set of sources of \(G\) has at least twice as many neighbors, because all \(3(m-1)\) edges of a source to the rows \(1,\ldots,m-1\) belong to \(G\). It remains to treat sets of targets.

A target \((y,j)\) with \(j\geq1\) would like to use the three points \(a_{j,i}^{-1}y\). They belong to \(P\setminus\beta\), but some of them may lie in \(R\cup B\). A target \((y,0)\) would like to use \(y\) and \(b^{-1}y\). They belong to \(P\setminus(R\cup\beta)\), but one of them may lie in \(B\). Call a target **special** if one of these three points, or one of these two points, is not a source. So \((y,0)\in T_0\) is special exactly for \(y\in B\cup bB\).

Let
\[
 A_0=b^{-1}B\cup bB\cup t^{-1}B\cup t^{-1}bB,
\]
and let \(A_1\) be the set of all points \(a_{j,k}^{-1}a_{j,i}x\) with \(x\in R\cup B\), \(1\leq j<m\) and \(k\neq i\). We need four facts.

(24) *Every special target has exactly two neighbors in \(G\). They belong to \(A_0\) for targets of row zero and to \(A_1\) for the other rows. Different special targets have different neighbors, and \(A_0\cap A_1=\varnothing\).*

(25) *If \(x\) and \(b^lx\) belong to \(A_0\cup A_1\) and \(0<l<M\), then one of the points \(bx,\ldots,b^{l-1}x\) is not a source.*

(26) *For a target \((y,j)\) with \(j\geq1\) there is at most one \(i\) for which \(a_{j,i}^{-1}y\) has the form \(b^lx\) with \(x\in A_0\) and \(|l|<M\).*

(27) *For every \(y\) at most one of the points \(y,by,\ldots,b^{M-1}y\) belongs to \(t(R\cup\beta)\).*

For the proof we use the following test. By (19) and (20) no two of the sets \(R\), \(B\), \(t^{-1}B\), \(t^{-1}bB\) contain points with the same norm, and rotations preserve norms. Let \(Z\) and \(Z'\) be two of these sets, let \(g,g'\in\Lambda\) with \(g^{-1}g'\in\mathcal W\), and suppose that \(gZ\) and \(g'Z'\) have a common point. Then \(Z=Z'\). If \(Z=R\), then \(g^{-1}g'\) is a power of \(b\) by (17). Otherwise \(g=g'\) by (21).

*Proof of* (24). If \(y\in B\), then the source \(y\) is missing for \((y,0)\), and \(b^{-1}y\in b^{-1}B\) and \(t^{-1}y\in t^{-1}B\) remain. If \(y\in bB\), then \(b^{-1}y\) is missing, and \(y\in bB\) and \(t^{-1}y\in t^{-1}bB\) remain. The test shows that these points do not lie in \(R\cup B\), and by (20) they lie in \(P\setminus\beta\). So they are sources. The four sets in \(A_0\) are disjoint by the test, and the set tells us the target. A point \(x\) in \(bB\) belongs to \((x,0)\), a point in \(b^{-1}B\) belongs to \((bx,0)\), and a point in \(t^{-1}B\cup t^{-1}bB\) belongs to \((tx,0)\).

For the other rows apply Lemma 7(b) to \(A=R\cup B\). Its assumption holds by the test, because a product of factors \(a_{j,i}^{\pm1}\) is a power of \(b\) only if it is 1. So a special target \((y,j)\) has lost just one source \(x=a_{j,i}^{-1}y\in R\cup B\), its other sources \(a_{j,k}^{-1}y=a_{j,k}^{-1}a_{j,i}x\) belong to \(A_1\), and they are different for different special targets. Finally \(A_0\) and \(A_1\) are disjoint. By the test they could only meet if \(a_{j,k}^{-1}a_{j,i}B\) met \(bB\) or \(b^{-1}B\), and then \(a_{j,k}^{-1}a_{j,i}\) would be \(b\) or \(b^{-1}\).

*Proof of* (25). By the test there are the following cases. Let \(d\) and \(d'\) stand for elements of the form \(a_{j,k}^{-1}a_{j,i}\) with \(k\neq i\).

* If \(x\in dZ\) and \(b^lx\in d'Z\), where \(Z\) is \(R\) or \(B\), then \(d'^{-1}b^ld\) is a power of \(b\). But this is a reduced word that contains letters \(a_{j,i}^{\pm1}\).
* If one of the two points lies in \(dB\) and the other in \(bB\) or \(b^{-1}B\), then \(d\) is a power of \(b\), which is false.
* If both points lie in \(t^{-1}B\), or both in \(t^{-1}bB\), then \(b^l=1\), which is false.
* The remaining case is \(x\in b^\varepsilon B\) and \(b^lx\in b^{\varepsilon'}B\) with \(\varepsilon,\varepsilon'=\pm1\). Then \(b^{l+\varepsilon}=b^{\varepsilon'}\), so \(l=2\) and \(\varepsilon=-1\). The point \(bx\in B\) is not a source.

*Proof of* (26). A point \(b^lx\) with \(x\in A_0\) and \(|l|<M\) has the form \(b^{l'}z\) with \(|l'|\leq M\), where \(z\) lies in one of the sets \(B\), \(t^{-1}B\), \(t^{-1}bB\). If this holds for \(a_{j,i}^{-1}y=b^lz\) and also for \(a_{j,k}^{-1}y=b^{l'}z'\) with \(i\neq k\), then \(a_{j,k}^{-1}a_{j,i}b^lz=b^{l'}z'\). So the test gives \(a_{j,k}^{-1}a_{j,i}b^l=b^{l'}\), which is false.

*Proof of* (27). The points of \(tR\) have norms greater than \(r/2\) and those of \(t\beta\) have norms smaller than \(r/2\). So the statement follows from (18) and (22).

All words to which the test was applied have at most \(2M+6\) factors.

### 6.2. Counting ends on rotation orbits

**Lemma 8 (sets of targets).** Every finite set \(F\) of targets satisfies
\[
 |N_G(F)|\geq\Bigl(1+\frac1{12M}\Bigr)|F| .
\]

**Proof.** Let \(F\) be finite and not empty, and put \(Y=N_G(F)\), \(\nu=|Y|\) and \(f=|F|\). Let \(k\) be the number of ends of \(Y\), that is, of points \(x\in Y\) with \(bx\notin Y\). We call the other points of \(Y\) *links*. The map \(b\) takes the \(\nu-k\) links to the points \(y\in Y\) with \(b^{-1}y\in Y\). So there are also \(k\) points \(y\in Y\) with \(b^{-1}y\notin Y\).

If \((y,0)\in F\) is not special, then \(y\) and \(b^{-1}y\) belong to \(Y\), so \(b^{-1}y\) is a link. Let \(h\) be the number of links \(x\) with \((bx,0)\notin F\). So \(F\) contains at most \(\nu-k-h\) targets of row zero that are not special. Let \(p_0\) be the number of special targets of row zero in \(F\), let \(p_1\) be the number of special targets of the other rows in \(F\), and let \(q\) be the number of targets \((y,j)\in F\) with \(j\geq1\) that are not special. Then \(f\leq(\nu-k-h)+p_0+p_1+q\), that is,
\[
\nu-f\geq k+h-p_0-p_1-q.
\tag{28}
\]
We have to bound \(p_0\), \(p_1\) and \(q\) in terms of \(k\).

*Three rotations.* For a special target \((y,j)\in F\) with \(j\geq1\) there are two \(i\) with \(a_{j,i}^{-1}y\in Y\), and for one that is not special there are three. So Lemma 7(a) gives \(2p_1+3q\leq p_1+q+k\), that is,
\[
p_1+2q\leq k.
\tag{29}
\]

*Special targets.* Let \(a\in A_0\cup A_1\) be a point of \(Y\), and walk from it to \(ba,b^2a,\ldots\) as long as the points belong to \(Y\). Either the first \(M\) points \(a,ba,\ldots,b^{M-1}a\) all belong to \(Y\), or the walk stops earlier at an end of \(Y\). By (25) two such walks with different starting points and at most \(M\) points each have no point in common, because all points of \(Y\) are sources. So the first case occurs for at most \(\nu/M\) points \(a\), and in the second case different points \(a\) lead to different ends.

Say that a point of \(Y\) is *near* \(A_0\) if it has the form \(b^la\) or \(b^{-l}a\) with \(a\in A_0\) and \(0\leq l<M\), and if \(a\) and all points between it and \(a\) on this orbit belong to \(Y\). Let \(k_1\) be the number of ends of \(Y\) that are near \(A_0\), and let \(k_2\) be the number of the other ends. By (24) the special targets in \(F\) have \(2p_0\) different neighbors in \(A_0\) and \(2p_1\) different neighbors in \(A_1\). So we have shown that
\[
2p_0\leq k_1+\frac\nu M,\qquad 2p_0+2p_1\leq k+\frac\nu M.
\tag{30}
\]

*A second bound for \(q\).* Let \(Y''\) be the set of all points of \(Y\) that are not near \(A_0\). Let \((y,j)\in F\) be one of the \(q\) targets that are not special, \(j\geq1\). By (26) there are at least two \(i\) with \(a_{j,i}^{-1}y\in Y''\). So Lemma 7(a), applied to these \(q\) targets and to \(Y''\), gives \(2q\leq q+k''\), where \(k''\) is the number of ends of \(Y''\).

Let \(x\) be an end of \(Y''\). If \(bx\notin Y\), then \(x\) is an end of \(Y\) that is not near \(A_0\). There are \(k_2\) of those. Otherwise \(bx\) is near \(A_0\) and \(x\in Y\) is not. This is only possible if \(bx=b^{-(M-1)}a\) with \(a\in A_0\), where the points \(a,b^{-1}a,\ldots,b^{-(M-1)}a\) belong to \(Y\). By (25) such strings of \(M\) points are disjoint for different \(a\), so there are at most \(\nu/M\) of them. Hence
\[
q\leq k_2+\frac\nu M.
\tag{31}
\]

*The balance.* Multiply (29) by 4, the second inequality in (30) by 3, the first one by 2, and (31) by 2, and add. Since \(k_1+k_2=k\), this gives
\[
10(p_0+p_1+q)\leq9k+\frac{7\nu}M .
\]
With (28) it follows that
\[
\nu-f\geq h+\frac k{10}-\frac{7\nu}{10M}.
\tag{32}
\]
Suppose now that the lemma is false for \(F\), so that \(\nu<(1+\frac1{12M})f\). By (32) \(f\leq2\nu\), and so \(\nu-f<\frac{\nu}{6M}\). Hence
\[
10h+k<\frac{9\nu}M .
\tag{33}
\]
So \(Y\) has very few ends, and almost all targets \((bx,0)\) with \(x\in Y\) belong to \(F\).

### 6.3. Comparing the two rotations

*Points of \(Y\) in \(E\).* Let \(y\in Y\cap E\) with \((y,0)\in F\) and \(y\neq tc\). The condition \((y,0)\in F\) holds for all but at most \(h\) points of \(Y\cap E\), because these points are links and \(by=y\). Since \(y\in P\setminus R\), (16) gives \(t^{-1}y\in P\). By (18) and (22) the point \(t^{-1}y\) does not belong to \(R\cup\beta\), and it does not belong to \(B=t^{-1}\beta\) because \(y\notin\beta\). So \(t^{-1}y\) is a source that is joined to \((y,0)\), and it belongs to \(Y\).

These points \(t^{-1}y\) lie outside \(E\) and on different orbits of \(b\). To see this, note that \(t^{-1}y=c+\sigma^{-1}(y-tc)\), and suppose that \(b^it^{-1}y=t^{-1}y'\) with \(y'\in E\), where \(i\neq0\) or \(y'\neq y\). Since \(bc=c\), the rotation \(\sigma b^i\sigma^{-1}\) takes the nonzero vector \(y-tc\in E\) to \(y'-tc\in E\). By (11) it is a power of \(b\). Counting exponents shows that it is \(b^i\). So \(\sigma\) commutes with \(b^i\), and hence \(i=0\) and \(y'=y\), a contradiction.

By (ii) the orbits of \(b\) outside \(E\) are infinite. So on each of the orbits that we have found \(Y\) has an end. Thus there are at most \(k\) such points \(y\), and
\[
|Y\cap E|\leq k+h+1.
\tag{34}
\]

*Points \(y\) with \(t^{-1}y\in Y\).* By (14) the motions \(b\) and \(b'=t^{-1}bt\) act on \(\mathbb R^n\setminus\{c\}\), and in the coordinate \(x-c\) they are the rotations \(b\) and \(\sigma^{-1}b\sigma\). These two freely generate a subgroup of \(\Phi\), so the stabilizers of points other than \(c\) are cyclic. Apply Lemma 5 to \(b,b'\) and to the sets \(Y_1=Y\setminus\{c\}\) and \(Y_2=t^{-1}Y\setminus\{c\}\). A point \(x\in Y_1\) with \(bx\notin Y_1\) is an end of \(Y\). If \(x\in Y_2\) and \(b'x\notin Y_2\), then \(tx\in Y\) and \(btx\notin Y\), so \(tx\) is an end of \(Y\). Hence \(|Y_1\cap Y_2|\leq2k\). If \(y\in Y\setminus E\) and \(t^{-1}y\in Y\), then \(t^{-1}y\) belongs to \(Y_1\cap Y_2\), because \(tc\in E\). So there are at most \(2k\) such points \(y\).

*Good points.* Call \(y\in Y\setminus E\) good if \(y\cdot v\geq\kappa\|by-y\|\). A good point \(y\) belongs to at least one of the following four sets.

* The points \(y\in Y\) with \(b^{-1}y\notin Y\). There are \(k\) of them.
* The points \(y=bx\) for links \(x\) with \((bx,0)\notin F\). There are \(h\) of them.
* The points of \(Y\) in \(t(R\cup\beta)\). By (27) there are at most \(k+\nu/M\) of them. Indeed for each of them the next \(M-1\) points of its orbit either all belong to \(Y\) or lead to an end, as in the proof of (30).
* The points \(y\in Y\setminus E\) with \(t^{-1}y\in Y\). There are at most \(2k\) of them.

For suppose that \(y\) is not in the first three sets. Then \((y,0)\in F\). By (16) \(t^{-1}y\in P\), and \(t^{-1}y\) does not belong to \(R\cup\beta\), nor to \(B\) because \(y\notin\beta\). So \(t^{-1}y\) is a neighbor of \((y,0)\), and \(y\) belongs to the fourth set. Hence there are at most \(4k+h+\nu/M\) good points.

Now let \(y\) be any point of \(Y\setminus E\), and follow its orbit \(y,by,\ldots,b^{L-1}y\). By (13) we meet a good point or an end of \(Y\). Each of these is reached from at most \(L\) points. So
\[
|Y\setminus E|\leq L\Bigl(5k+h+\frac\nu M\Bigr).
\tag{35}
\]

*Conclusion.* Recall that \(M=100L\). By (33) \(L(10h+k)<\frac{9\nu}{100}\). So (34) and (35) give
\[
 \nu\leq(k+h+1)+L(5k+h)+\frac\nu{100}
 \leq1+\frac{9\nu}{100}+\frac{45\nu}{100}+\frac\nu{100},
\]
and hence \(\nu<3\). Now (33) shows that \(10h+k<1\), so \(h=k=0\). By (34) \(|Y\cap E|\leq1\), and by (35) \(|Y\setminus E|\leq\frac\nu{100}<1\). Since \(0<f\leq2\nu\), the set \(Y\) is not empty. So \(Y=\{y\}\) with \(y\in E\). Since \(h=0\), we have \((y,0)\in F\). By (16) \(t^{-1}y\in P\), and as above \(t^{-1}y\) is a source joined to \((y,0)\). So \(t^{-1}y=y\in E\). We have seen that this is impossible for \(y\neq tc\). For \(y=tc\) it would mean \(c=tc\), which contradicts (14). \(\square\)

### 6.4. The rational ball and the real ball

By (23) and Lemma 8 the graph \(G\) satisfies (7) with \(\eta=\frac1{12M}\). We have never used that the points are rational. So this holds for the rational ball and for the real ball, open or closed, with the same list of \(4m-2\) motions. Clopen Hall gives a clopen solution for the rational ball, and ordinary Hall gives a solution for the real ball in which the pieces may be arbitrary sets. Lemma 3 now gives a Baire solution with at most \(4m-2\) pieces. Together with §3.5 this proves Theorem 1 for \(m=2\) in all dimensions and for every \(m\) if \(n\ge5\).

## 7. How local choices give a perfect matching

### 7.1. A path that prevents a matching

There remain the sharper constructions for dimensions three and four. Their geometry is quite different, but they face the same combinatorial problem. In both constructions every row has three labels, and one of them has the identity motion. The number of labels available at a target is its **degree**. It is one, two or three. A target \((y,j)\) of degree one forces its only source. In our graphs this source will be \(y\) itself. Put a **mark** there. Replace each target of degree two by an edge between its two possible sources. This gives a graph \(J\) on sources. We always consider walks in \(J\) that never follow an edge and then immediately the same edge back.

![An alternating path with sources at both ends. Two marked ends give four targets but only three sources.](figures/path.png)
*Figure 4. The two middle targets offer choices between consecutive sources. With only the left mark present, each choice is forced from left to right. Adding the right mark leaves four targets competing for three sources.*

In general a path of length \(l\) between marks has \(l+1\) sources for \(l+2\) targets. We must keep the marks apart. A source is **reserved** if a walk in \(J\), possibly without edges, leads to it from a mark. In a tree that mark forces every source along the path away from it. A degree-three target with all three sources reserved would also cause trouble.

### 7.2. One criterion for both dimensions

**Lemma 9 (a criterion for matchings).** Consider a graph as in §4.1 with \(n\) labels in \(m\geq2\) rows. Suppose that every row has a label with the identity motion. Choose one such label in every row and call it the **identity label** of the row. Suppose also that \((y,j)\) is a target for every source \(y\) and every row \(j\), that every target has degree one, two or three, and that a target \((y,j)\) of degree one has the source \(y\). Let \(W\geq1\) and \(N\geq24(n^2+1)^W\) be integers with the following properties.

1. Every walk in \(J\) has fewer than \(W\) edges.
2. No walk in \(J\) connects two different marks. In particular no source carries two marks.
3. Let \(x\) be a marked source. Different reduced words of length at most \(4N\) in the letters \(s^{\pm1}\), where \(s\) runs through all labels except the \(m\) identity labels, take \(x\) to different points. At most three of these points are marked.
4. If three marks can occur in 3, then no target of degree three has all three sources reserved.
5. Let \(Y\) be a finite set of points, each of them a source or a coordinate of a target. For each label \(s\) except the \(m\) identity labels draw an edge from \(x\) to \(sx\) for every \(x\in Y\) with \(sx\in Y\). Then there are at most \(\bigl(1+\frac1{4N+1}\bigr)|Y|\) edges.

Then the graph has a perfect matching. Under the topological assumptions of clopen Hall in §4.1 it has one with clopen label pieces.

Here is the plan. We first show that connected sets of targets have a surplus of sources, except for some trees with at most \(N\) targets. In these trees the choices are forced, one after the other. We carry them out in \(N\) stages. What remains has a margin in Hall's condition.

### 7.3. The surplus of a connected set

*Counting edges.* Let \(F\) be a finite set of targets and \(X\) a finite set of sources. How many labels lead from \(X\) to \(F\)? Let \(i\) be the number of identity labels among them. Let \(Y\) be the set of all points that belong to \(X\) or are coordinates of a target in \(F\). An identity label from \(X\) to \((y,j)\in F\) starts at \(y\in X\). So
\[
 |Y|\leq|X|+|F|-i. \tag{36}
\]
Each other label gives an edge as in condition 5, and different labels give different edges.

Now let \(F\) be nonempty and \(X=N(F)\). Put \(f=|F|\) and \(\nu=|N(F)|\), and let \(n_1\) and \(n_3\) count the targets of degree one and three in \(F\). The number of labels between \(F\) and \(N(F)\) is \(2f+n_3-n_1\). So condition 5 gives
\[
 2f+n_3-n_1\leq\Bigl(1+\frac1{4N+1}\Bigr)(f+\nu).
 \tag{37}
\]

*Trees near a mark.* Join two targets if they have a common source. Let \(F\) be a finite set of targets that is connected in this graph, let \(f\leq N\), and suppose that \(F\) contains a target \((x,j)\) of degree one. If two targets \((y,j)\) and \((y',j')\) have a common source, then \(y'=s's^{-1}y\) for two of the labels. So every point \(y\) that is a coordinate of a target in \(F\) or a source of one has the form \(gx\) with a word \(g\) of length at most \(2N\). By condition 3 there is only one such reduced word. Call it \(g_y\). If \(y'=sy\) for two of these points and a label \(s\) that is not an identity label, then \(sg_y\) and \(g_{y'}\) take \(x\) to the same point, and so \(g_{y'}=sg_y\). Hence \(y\mapsto g_y\) is an injective map into the free group on all labels except the identity labels, and it takes edges to edges of the graph of §4.3 for the action of this group on itself by left multiplication. That action has only one orbit, and all stabilizers are trivial. So by Lemma 4 with \(r=0\) there are at most \(|Y|-1\) edges between the points of a nonempty finite set \(Y\). With (36) it follows that a nonempty set \(F'\subseteq F\) and a set \(X\subseteq N(F)\) are connected by fewer than \(|F'|+|X|\) labels. In other words, the graph formed by \(F\) and \(N(F)\) is a tree. In particular
\[
 2f+n_3-n_1\leq f+\nu-1. \tag{38}
\]
By condition 3 also \(n_1\leq3\), because no source carries two marks.

(39) *Let \(F\) be a finite nonempty set of targets that is connected in the graph just described. Then \(\nu\geq(1+\frac1N)f\), or else \(\nu=f\leq N\) and the graph formed by \(F\) and \(N(F)\) is a tree.*

*Large sets.* Let \(f>N\). Balls and distances refer to the graph on \(F\) in which targets with a common source are neighbors. Since \(F\) is connected and has more than \(N\) elements, a ball of radius \(N-1\) in \(F\) has at least \(N\) elements. Suppose that a target belongs to the balls of radius \(N-1\) about several targets of degree one in \(F\). Then words of length at most \(4N\) take the mark of one of them to the marks of all others. So there are at most three by condition 3. Counting pairs gives \(Nn_1\leq3f\).

Next let \(D\subseteq F\) be the set of targets of degree one or three. A target has at most \(n^2\) neighbors in \(F\), so a ball of radius \(W\) has at most \((n^2+1)^W<f\) elements. We claim that \(D\) is not empty and that every target in \(F\) has distance at most \(W\) from \(D\). Suppose that this is false. Since \(F\) is connected, some target has distance exactly \(W+1\) from \(D\), or from a fixed target if \(D\) is empty. Let \(q_0,q_1,\ldots,q_{W+1}\) be a shortest path from \(D\) or from the fixed target to it. Then \(q_1,\ldots,q_W\) have degree two. For \(0\leq i\leq W\) let \(x_i\) be a common source of \(q_i\) and \(q_{i+1}\). Here \(x_{i-1}\neq x_i\), because otherwise \(q_{i-1}\) and \(q_{i+1}\) would be neighbors. So the targets \(q_1,\ldots,q_W\) are the edges of a walk in \(J\) that leads from \(x_0\) to \(x_W\), which contradicts condition 1. It follows that
\[
 f\leq(n^2+1)^W(n_1+n_3)\leq\frac N{24}(n_1+n_3).
\]
Together this gives \(n_3-n_1\geq\frac{24f}N-2n_1\geq\frac{18f}N\). Now (37) shows that
\[
 f+\nu\geq\Bigl(1-\frac1{4N+2}\Bigr)\Bigl(2f+\frac{18f}N\Bigr)\geq2f+\frac{18f}N-\frac{20f}{4N+2}\geq2f+\frac fN .
\]

*Small sets without a target of degree one.* Let \(f\leq N\) and \(n_1=0\). If \(n_3>0\), then (37) gives \(f+\nu\geq(1-\frac1{4N+2})(2f+1)>2f\). If \(n_3=0\), then \(F\) gives \(f\) edges of \(J\) on the \(\nu\) sources in \(N(F)\). Suppose that \(\nu\leq f\). Whenever a source has just one incident label among these targets, delete its target and discard all sources left without an incident label. We lose one target and at least one source, so the inequality persists. We cannot delete the last target. It would have at most one source and both of its labels would lead there. Thus a nonempty graph remains in which every source has at least two incident labels. On arriving at a source, leave by a different label and follow that target’s other label to the next source. This gives a walk of length \(W\) in \(J\), contrary to condition 1. So \(\nu\geq f+1\) in both cases, and \(f+1\geq(1+\frac1N)f\).

*Small sets with a target of degree one.* Let \(f\leq N\) and \(n_1>0\). We know that \(F\) and \(N(F)\) form a tree and that \(n_1\leq3\). By (38) \(\nu-f\geq1+n_3-n_1\). We show that \(\nu\geq f\). Then either \(\nu=f\), which is the exceptional case, or \(\nu\geq f+1\geq(1+\frac1N)f\).

If \(n_3=0\), then two targets of degree one would be connected by a path in \(F\) on which all other targets have degree two. This would be a walk in \(J\) between two marks, contrary to condition 2. So \(n_1=1\). If \(n_3\geq2\), or if \(n_3=1\) and \(n_1\leq2\), then \(\nu\geq f\) by the formula. Finally let \(n_3=1\) and \(n_1=3\), and remove the target \(q\) of degree three from \(F\). The rest falls into connected components, and each of them has a common source with \(q\), because \(F\) is connected. As before a component contains at most one target of degree one. So the three targets of degree one lie in three different components. Different components have no common source, so the three sources of \(q\) belong to these three components, one to each. A path in the component leads from its mark to this source. So all three sources of \(q\) are reserved, contrary to condition 4. This proves (39).

It follows that every finite set \(F\) of targets satisfies \(|N(F)|\geq|F|\). Indeed the connected components of \(F\) have disjoint neighborhoods.

### 7.4. Forced choices in stages

Now we match some of the targets. At each stage every target that is not yet matched, and that has exactly one label leading to an unused source, takes this source. All these choices are made at the same time.

*There are no conflicts.* When a target is matched, all its other sources have been used at earlier stages. So we can start with finitely many used sources, take the targets that use them, then the other sources of these targets, and so on. This stops after finitely many steps, because the stages get earlier. Hence every finite set \(X_0\) of used sources is contained in \(N(D)\) for a finite set \(D\) of matched targets such that \(N(D)\) consists exactly of the sources used by \(D\). In particular \(|N(D)|=|D|\).

Suppose that two targets \(q\neq q'\) want to take the same source \(x\) at the same stage. Apply this to the set \(X_0\) of all other sources of \(q\) and \(q'\). Then \(N(D\cup\{q,q'\})=N(D)\cup\{x\}\) has fewer elements than \(D\cup\{q,q'\}\), a contradiction. In the same way we see that a target that is not matched always has an unused source.

*After \(N\) stages all exceptional trees are matched.* Let \(F\) be a connected set of targets with \(|N(F)|=|F|\leq N\) that forms a tree with its sources. Suppose that after some stage the set \(F'\subseteq F\) of targets that are not matched is nonempty. The matched targets of \(F\) use \(|F|-|F'|\) sources in \(N(F)\). So the set \(X\) of unused sources in \(N(F)\) has at most \(|F'|\) elements. The graph has no cycle, so there are fewer than \(|F'|+|X|\leq2|F'|\) labels between \(F'\) and \(X\). Hence some target in \(F'\) has only one label leading to an unused source, and it is matched at the next stage. So after \(|F|\leq N\) stages all targets of \(F\) are matched.

*The rest has a margin.* Consider the unused sources and the targets that are not matched after \(N\) stages. An unused source is not joined to a matched target, because all sources of a matched target are used. So it keeps all its edges. In particular it still has its \(m\) identity edges, and a finite set of unused sources has at least twice as many neighbors.

Let \(F\) be a finite set of unmatched targets and let \(X\) be any finite set of unused sources containing all their unused neighbors. Choose \(D\) as above for the used sources in \(N(F)\). Then \(N(F\cup D)\subseteq X\cup N(D)\). Since \(F\) and \(D\) are disjoint and \(|N(D)|=|D|\),
\[
 |X|-|F|\geq |N(F\cup D)|-|F\cup D| .
\]
Split \(F\cup D\) into its connected components. They have disjoint neighborhoods. A component that contains a target in \(F\) is not one of the exceptional trees, since these are matched. So by (39) its surplus is at least \(\frac1N\) times the number of its elements. The other components have no deficit. So the right side is at least \(\frac1N|F|\).

Thus the remaining graph satisfies (7) with \(\eta=\frac1N\), and by ordinary Hall it has a perfect matching. Together with the choices of the stages this is a perfect matching of the whole graph.

*Clopen pieces.* Under the topological assumptions the set of sources that a given label matches at a given stage is clopen. This follows by induction on the stages. Whether \(x\) is matched to \(sx\) at the next stage depends only on finitely many tests of the following kind. Does a label belong to \(x\) or to \(sx\)? Is the source at the other end of this label already used? Is \(sx\) already matched? Each of these sets is clopen, since the labels are homeomorphisms between clopen sets. So the unused sources and the remaining targets form clopen sets, and clopen Hall gives a clopen matching of the rest. Unite the clopen parts of each label. This proves Lemma 9. \(\square\)

## 8. Rational motions in four dimensions

We give the argument for all \(m\geq3\) in dimension four. It is enough to save one piece. We use \(m-2\) rows of three central motions, called the A rows, and one row each of types B and C. Only the first A row covers the center by a central motion. Each further A row gets a fourth piece just for a small ball at the center. This makes \(3m+(m-3)=4m-3\) pieces.

Here is the difficulty with the nine motions for the first three rows. Near the sphere a target in row C can have just one source. The loss of this source can force the choices at a whole string of targets with two possible sources each. If two such strings meet, Hall's condition can already fail. We will choose the motions so that the strings stay short and never connect two marks. We must also exclude three forced choices meeting at a target with three possible sources. A cubic polynomial will give both exclusions. Then Lemma 9 passes from these local facts to all finite sets of targets. For this we need a bound on the number of edges in finite graphs of rational motions.

We use the same motions on the rational ball and on the real ball. The latter may be open or closed. In all three cases we include a label at a target precisely when its inverse image belongs to the ball. On the rational ball the motions are rational and the sphere contains no rational point, so these tests give clopen sets.

### 8.1. What we need from the motions

An estimate for rotations alone would give no control over edges used to reach the centers. Our count includes the translated motions as well. Call a motion **central** if it is a rotation about zero, and call the other motions of the list **translated**. A *letter* is a motion of the list or its inverse. The first letter of a word is the one on the left, which is applied last.

**Lemma 10 (rational motions).** Let a finite list of motions in \(SO(4)\ltimes\mathbb R^4\) be given, some of them central, and let \(L\geq1\) be an integer. One can approximate the list arbitrarily closely by rational motions, where central motions stay central, with the following properties.

(i) No nonempty reduced word in the central letters fixes a nonzero vector.

(ii) Let \(g\) and \(g'\) be reduced words of length less than \(L/2\) that contain translated letters. Then \(g0\neq0\). If \(g0=g'0\), then \(g\) and \(g'\) have the same first letter.

(iii) Let \(Y\subset\mathbb R^4\) be finite. For every motion \(s\) of the list draw an edge from \(x\) to \(sx\) for every \(x\in Y\) with \(sx\in Y\), but omit the loops of the central motions at \(0\). Then there are at most \((1+\frac1L)|Y|\) edges.

All three properties are preserved on multiplying the translation parts by the same positive rational number.

The last statement is clear, since such a scaling is conjugation by a dilation. For the proof of the others we write the rotations with pairs of quaternions and reduce these modulo a prime \(p\). The quaternions of the central motions will be invertible modulo \(p\). For a translated motion we multiply the left quaternion by a common denominator, and then it will have rank one modulo \(p\). So an edge of a translated motion can only leave a tree of central edges at a few places.

### 8.2. Reduction modulo a prime

Let \(p\) be a prime number with \(p\equiv1\pmod4\). There are arbitrarily large such primes, as one sees by taking a prime divisor of \(n^2+1\) with \(n\) divisible by all the small primes. Extend the \(p\)-adic valuation of \(\mathbb Q\) to a valuation of the field \(\mathbb R\). This is possible for every extension of fields, with values in a possibly larger ordered group. We write it multiplicatively as \(z\mapsto|z|_p\). So \(|p|_p<1\), \(|zz'|_p=|z|_p|z'|_p\) and \(|z+z'|_p\leq\max\{|z|_p,|z'|_p\}\). Call a real number \(z\) *integral at \(p\)* if \(|z|_p\leq1\). The numbers with \(|z|_p<1\) form the maximal ideal \(\mathfrak m\) of the ring of integral numbers, and the residue field \(\mathbb K\) contains \(\mathbb F_p\). A rational number is integral at \(p\) exactly if its denominator is prime to \(p\).

Identify \(\mathbb R^4\) with the quaternions. A quaternion is integral at \(p\) if its four coordinates are. Write \(\bar x\) for its reduction, viewed as a two by two matrix over \(\mathbb K\). Indeed, sending \(\mathbf i\) to \(\operatorname{diag}(a,-a)\), \(a\in\mathbb F_p\), \(a^2=-1\), and \(\mathbf j\) to \(\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) identifies the two algebras. The quaternion norm \(N(x)=\|x\|^2\) becomes the determinant, twice the real part becomes the trace, and the conjugate \(x^*\) becomes the adjugate matrix.

For \(\rho\in\mathbb K\) we use the column \(l(\rho)=\left(\begin{smallmatrix}1\\\rho\end{smallmatrix}\right)\) and the row \(\lambda(\rho)=(\rho,-1)\). Then
\[
 \lambda(\rho)\,l(\rho')=\rho-\rho' .
\]
So \(\lambda(\rho)\) kills exactly the multiples of \(l(\rho)\).

(40) *Let \(T\) be a two by two matrix over \(\mathbb F_p\). The rational quaternions \(a\) that are integral at \(p\) and have the reduction \(T\) are dense in the space of all quaternions.* Indeed rationals in a prescribed residue class modulo \(p\) are dense in \(\mathbb R\), by using arbitrarily large denominators prime to \(p\).

*Quaternions of rank one.* For a quaternion \(a\neq0\) put \(q(a)=a^2/N(a)\). This is a unit quaternion, and it is rational if \(a\) is. Every unit quaternion is the square of a unit quaternion. So \(q(a)\) runs through all unit quaternions, and it depends continuously on \(a\). Now let \(a\) be integral at \(p\) with \(\bar a=l(\rho')\lambda(\rho)\) and \(\rho\neq\rho'\). Then \(N(a)\in\mathfrak m\), and the reduction of \(a^*\) is \(-l(\rho)\lambda(\rho')\). So
\[
\begin{aligned}
 N(a)\,q(a)&=a^2,&\qquad \overline{a^2}&=(\rho-\rho')\,l(\rho')\lambda(\rho),\\
 N(a)\,q(a)^{-1}&=(a^*)^2,&\qquad \overline{(a^*)^2}&=(\rho'-\rho)\,l(\rho)\lambda(\rho').
\end{aligned}
 \tag{41}
\]

### 8.3. The central motions

Every rotation of \(\mathbb R^4\) has the form \(x\mapsto qxr^*\) for unit quaternions \(q,r\). Indeed, after a left multiplication making it fix \(1\), it is a rotation of the imaginary quaternions, hence conjugation by a unit quaternion. For a central motion \(c\) write \(c(x)=q_cxr_c^*\). For a word \(h\) in the central letters let \(q_h\) and \(r_h\) be the corresponding products, so that \(h(x)=q_hxr_h^*\).

(42) *The rational unit quaternions \(q_c,r_c\) can be chosen arbitrarily close to given ones and such that for every nonempty reduced word \(h\) the real parts of \(q_h\) and \(r_h\) are different, and none of them is \(1\) or \(-1\).*

To see this, take a prime \(p\) as above that is larger than twice the number of central motions. For each central letter \(s\) choose a number \(\rho_s\in\mathbb F_p\), different numbers for different letters. For each central motion \(c\) take \(q_c=q(a_c)\), where \(a_c\) is rational and integral at \(p\) with the reduction \(l(\rho_{c^{-1}})\lambda(\rho_c)\). By (40) we can approximate all given unit quaternions in this way. For a letter \(s=c^{\pm1}\) the quaternion \(N(a_c)q_s\) is integral by (41), and its reduction is a nonzero multiple of \(l(\rho_{s^{-1}})\lambda(\rho_s)\). Let \(h=s_1s_2\cdots s_k\), \(k\geq1\), be a reduced word, and let \(n_h\) be the product of the corresponding norms \(N(a_c)\). Then \(n_hq_h\) is integral, and its reduction is a nonzero multiple of
\[
 l(\rho_{s_1^{-1}})\,\lambda(\rho_{s_k}),
\]
because the factors \(\lambda(\rho_{s_i})l(\rho_{s_{i+1}^{-1}})=\rho_{s_i}-\rho_{s_{i+1}^{-1}}\) are not zero in a reduced word. If \(h\) is cyclically reduced, then the trace \(\rho_{s_k}-\rho_{s_1^{-1}}\) is not zero either. Since \(n_h\in\mathfrak m\), the real part of \(q_h\) is not integral at \(p\). Every \(h\neq1\) is conjugate to a cyclically reduced word, and conjugation does not change the real part. So \(\operatorname{Re}q_h\) is not integral at \(p\) for any \(h\neq1\).

First choose in this way the quaternions \(r_c\), with a prime \(p_1\). Then take a prime \(p_2\) so large that all quaternions \(r_c\) are integral at \(p_2\), and choose the quaternions \(q_c\) with this prime. For \(h\neq1\) the number \(\operatorname{Re}r_h\) is integral at \(p_2\) and \(\operatorname{Re}q_h\) is not. So they are different. Neither is \(\pm1\), since \(\operatorname{Re}r_h\) is not integral at \(p_1\) and \(\operatorname{Re}q_h\) is not integral at \(p_2\).

This proves (i). If \(q_hxr_h^*=x\) with \(x\neq0\), then \(q_h=xr_hx^{-1}\). So \(\operatorname{Re}q_h=\operatorname{Re}r_h\), and \(h=1\).

### 8.4. The translated motions

Fix the central motions. Let \(H\) be the finite set of all reduced words of length less than \(L\) in the central letters. From now on let \(p\equiv1\pmod4\) be a prime that is very large in terms of \(L\), of the central motions and of the length of the list. Then all quaternions \(q_h\) and \(r_h\) are integral at \(p\). Write \(M_h\) and \(M_h'\) for their reductions. These matrices have determinant one and entries in \(\mathbb F_p\). For \(h=h_1h_2^{-1}\neq1\) with \(h_1,h_2\in H\) the rational numbers \(\operatorname{Re}q_h-\operatorname{Re}r_h\), \((\operatorname{Re}q_h)^2-1\) and \((\operatorname{Re}r_h)^2-1\) are not zero, and there are only finitely many of them. So for large \(p\) their reductions are not zero either.

(43) *If \(h=h_1h_2^{-1}\neq1\) with \(h_1,h_2\in H\), then \(\operatorname{tr}M_h\neq\operatorname{tr}M_h'\), and neither \(M_h\) nor \(M_h'\) is a scalar matrix.*

For each translated letter \(s\) we will choose a number \(\rho_s\in\mathbb F_p\), called its *root*, and a row \(w_s\in\mathbb F_p^2\), \(w_s\neq0\). Put \(\lambda_s=\lambda(\rho_s)\) and \(l_s=l(\rho_{s^{-1}})\). We impose two conditions.

(44) *The rows \(\lambda_sM_h\), where \(s\) is a translated letter and \(h\in H\), are pairwise linearly independent.*

(45) *Let \((s_1,h_1),(s_2,h_2),(s_3,h_3)\) be three different pairs as in (44). There is no matrix \(Z\) with \(\lambda_{s_i}M_{h_i}Z=w_{s_i}M_{h_i}'\) for \(i=1,2,3\).*

We show in §8.6 that these conditions can be satisfied. For a translated motion \(b\) choose rational quaternions \(a,d,c,c'\) that are integral at \(p\) with
\[
 \bar a=l_b\lambda_b,\qquad \bar d=1,\qquad \lambda_b\,\bar c=w_b,\qquad \lambda_{b^{-1}}\,\overline{c'}=w_{b^{-1}},
\]
and put
\[
 b(x)=q(a)\,(x-c)\,q(d)^*+c' .
\]
By (40) the rotation part of \(b\) can be as close to a given rotation as we like. We can also take \(c\) close to \(0\) and \(c'\) close to a given vector. So \(b\) approximates the given motion. By (41) the motion \(b\) and its inverse satisfy the same kind of equation:

(46) *For every translated letter \(s\) there are integral quaternions \(A_s,D_s,c_s,c_s'\) and a number \(\nu\in\mathfrak m\) with*
\[
 \nu\,(sx-c_s')=A_s\,(x-c_s)\,D_s\quad\text{for all }x\in\mathbb R^4,
\]
*where \(\overline{A_s}\) is a nonzero multiple of \(l_s\lambda_s\), \(\overline{D_s}=1\) and \(\lambda_s\,\overline{c_s}=w_s\).*

For \(s=b\) take \(\nu=N(a)N(d)\), \(A_s=a^2\), \(D_s=(d^*)^2\), \(c_s=c\) and \(c_s'=c'\). For \(s=b^{-1}\) take the same \(\nu\), \(A_s=(a^*)^2\), \(D_s=d^2\), \(c_s=c'\) and \(c_s'=c\).

### 8.5. Exits from the trees of central edges

*The direction of a point.* Let \(z\in\mathbb R^4\) be a point that is not integral. Let \(\mu\) be the inverse of a coordinate of \(z\) with the largest value \(|\cdot|_p\). Then \(\mu\in\mathfrak m\), and \(\mu z\) is integral and has a nonzero reduction. We call this matrix the direction of \(z\). It is determined up to a nonzero factor.

(47) *Let \(s\) be a translated letter and \(y=sx\). If \(x\) and \(y\) are both integral, then \(\lambda_s\bar x=w_s\) and \(\lambda_{s^{-1}}\bar y=w_{s^{-1}}\). Otherwise \(x\) is not integral and \(\lambda_s\) kills its direction, or \(y\) is not integral and \(\lambda_{s^{-1}}\) kills its direction.*

If both points are integral, then the left side of (46) reduces to zero. So \(l_s\lambda_s(\bar x-\overline{c_s})=0\), and hence \(\lambda_s\bar x=\lambda_s\overline{c_s}=w_s\). The other equation is the same statement for \(s^{-1}\). Otherwise let \(\mu\) be the inverse of a coordinate of \(x\) or \(y\) whose value \(|\cdot|_p\) is the largest among all eight. Then \(\mu\in\mathfrak m\), the points \(\mu x\) and \(\mu y\) are integral, and at least one of them has a nonzero reduction. Multiply (46) by \(\mu\). Again the left side reduces to zero, and we get \(\lambda_s\overline{\mu x}=0\). In the same way \(\lambda_{s^{-1}}\overline{\mu y}=0\).

Let \(x\) be a point and \(s\) a translated letter. We say that \(x\) has an **exit** \(s\) of the first kind if \(x\) is not integral and \(\lambda_s\) kills its direction. It has an exit \(s\) of the second kind if \(x\) is integral and \(\lambda_s\bar x=w_s\). So (47) says that each edge of a translated motion belongs to an exit of the first kind at one of its ends or to exits of the second kind at both ends. The point \(0\) has no exits, since \(w_s\neq0\).

*Exits are rare.* Let \(z\) be a point, and consider all pairs \((s,h)\) with \(h\in H\) for which \(hz\) has the exit \(s\). The central motions and their inverses take integral points to integral points. So all these exits are of the same kind. If \(z\) is not integral and has the direction \(Z\), then \(hz\) has the direction \(M_hZM_h'^{-1}\). So \(\lambda_sM_hZ=0\) for all these pairs. By (44) there is at most one such pair, because \(Z\neq0\). If \(z\) is integral, then \(\lambda_sM_h\bar z=w_sM_h'\), and by (45) there are at most two such pairs.

*Proof of (iii).* First look at the edges of the central motions alone. Let \(T\) be a component of the graph that they form on \(Y\), and let \(v\) be the number of its vertices. If \(T\) contains \(0\), then \(T=\{0\}\) and there are no edges. Otherwise all stabilizers in the free group of central words are trivial by (i), and by Lemma 4 with \(r=0\) there are at most \(v-1\) edges.

Consider those exits at vertices of \(T\) that belong to edges of our graph. Let \(e_1\) be the number of these exits of the first kind, and \(e_2\) the number of those of the second kind. One of these numbers is zero. For an exit at \(x\) take the vertices of \(T\) at distance less than \(L\) from \(x\). There are at least \(\min\{L,v\}\) of them. If \(z\) is one of these vertices, then \(x=hz\) with \(h\in H\). So a vertex \(z\) of \(T\) occurs for at most one exit of the first kind, and for at most two of the second kind. Hence \(e_1\min\{L,v\}\leq v\) and \(e_2\min\{L,v\}\leq2v\). If \(v\geq L\), then \(e_1+\frac12e_2\leq\frac vL\). If \(v<L\), then \(e_1+\frac12e_2\leq1\). In both cases
\[
 (v-1)+e_1+\tfrac12e_2\leq\Bigl(1+\frac1L\Bigr)v .
\]
Now sum over all components. Each edge of a translated motion is counted with weight at least one, by (47). This proves (iii).

*The images of zero.* It remains to prove (ii).

(48) *Let \(g=hsg'\) be a reduced word of length less than \(L\), where \(h\) is a word in central letters and \(s\) is a translated letter. Then \(g0\) is not integral, and the columns of its direction are multiples of \(M_hl_s\).*

We use induction on the number of translated letters. If \(g'\) contains none, then \(g'0=0\). By (46) with \(x=0\) the point \(\nu s(0)\) is integral, and its reduction is a nonzero multiple of \(l_s\lambda_s\overline{c_s}=l_sw_s\neq0\). So \(s(0)\) is not integral, and the columns of its direction are multiples of \(l_s\). If \(g'\) contains translated letters, write \(g'=h's'g''\). By induction \(g'0\) has a direction \(Z\) whose columns are multiples of \(M_{h'}l_{s'}\). The word \(sh's'\) is reduced, so the pairs \((s,h')\) and \((s'^{-1},1)\) are different. By (44) the rows \(\lambda_sM_{h'}\) and \(\lambda_{s'^{-1}}\) are independent. The second one kills \(l_{s'}=l(\rho_{s'^{-1}})\), so the first one does not. Hence \(\lambda_sZ\neq0\). Multiply (46) for \(x=g'0\) by the factor \(\mu\) that belongs to \(Z\). It follows that \(\nu\mu\,sg'0\) is integral, and that its reduction is a nonzero multiple of \(l_s\lambda_sZ\neq0\). So the columns of the direction of \(sg'0\) are multiples of \(l_s\). Finally the central word \(h\) changes a direction \(Z\) into \(M_hZM_h'^{-1}\).

*Proof of (ii).* Let \(g=hs\cdots\) and \(g'=h's'\cdots\) be reduced words of length less than \(L/2\) as in (48). Then \(g0\neq0\), because \(0\) is integral. If \(g0=g'0\), then \(M_hl_s\) and \(M_{h'}l_{s'}\) are proportional. So the row \(\lambda_{s'^{-1}}M_{h'^{-1}h}\) kills \(l_s\), and so does \(\lambda_{s^{-1}}\). These rows are proportional. By (44) \(s'=s\) and \(h'=h\). In particular the first letters are the same.

### 8.6. The roots and the rows

We now satisfy (44) and (45), if \(p\) is large enough. Choose the roots one after another. The number of values that we have to avoid each time will be bounded in terms of \(H\) and the length of the list.

*One letter and two words.* Let \(h_1\neq h_2\) be words in \(H\). The rows \(\lambda(\rho)M_{h_1}\) and \(\lambda(\rho)M_{h_2}\) are dependent for at most two values of \(\rho\). Indeed their determinant is a polynomial in \(\rho\) of degree at most two. It is not the zero polynomial, since otherwise all rows \(\lambda(\rho)\) would be eigenvectors of \(M_{h_1h_2^{-1}}\), and this matrix would be scalar, contrary to (43).

*Two letters.* If the root \(\rho_s\) has been chosen and \(h_1,h_2\in H\), then \(\lambda(\rho)M_{h_1}\) is a multiple of \(\lambda(\rho_s)M_{h_2}\) for at most one \(\rho\).

So we get (44) by avoiding a bounded number of values.

*One letter and three words.* Let \(h_1,h_2,h_3\in H\) be different, and let \(\rho\) be a value that is not excluded by the first condition. Then there is a relation
\[
 \sum_{i=1}^3d_i\,\lambda(\rho)M_{h_i}=0 .
\]
It is unique up to a factor, and none of the numbers \(d_i\) is zero. We claim that \(\sum_id_iM_{h_i}'=0\) holds for at most one of these \(\rho\). Suppose that it holds for \(\rho\) and for \(\rho'\neq\rho\). The matrices \(M_{h_1}'\) and \(M_{h_2}'\) are linearly independent, because \(M_{h_1h_2^{-1}}'\) is not scalar. So this second relation determines the ratios of the numbers \(d_i\), and they are the same for \(\rho\) and \(\rho'\). Hence both rows \(\lambda(\rho)\) and \(\lambda(\rho')\) kill the matrix \(\sum_id_iM_{h_i}\), and this matrix is zero. Now take determinants in \(d_1M_{h_1}+d_2M_{h_2}=-d_3M_{h_3}\) and in the same equation for the matrices \(M_{h_i}'\). This gives
\[
 d_1^2+d_2^2+d_1d_2\operatorname{tr}M_{h_1h_2^{-1}}=d_3^2=
 d_1^2+d_2^2+d_1d_2\operatorname{tr}M_{h_1h_2^{-1}}' ,
\]
contrary to (43). When we choose the roots, we also avoid the exceptional value \(\rho\) for every triple of words.

*The rows.* Fix the roots. Let \((s_1,h_1),(s_2,h_2),(s_3,h_3)\) be three different pairs. By (44) there are numbers \(d_i\neq0\) with \(\sum_id_i\lambda_{s_i}M_{h_i}=0\). A matrix \(Z\) as in (45) can exist only if
\[
 \sum_{i=1}^3d_i\,w_{s_i}M_{h_i}'=0 .
\]
The left side is a linear function of the family \((w_s)\) of all rows. It is not identically zero. Indeed if one of the three letters, say \(s_1\), is different from the other two, then \(w_{s_1}\) has the coefficient \(d_1M_{h_1}'\neq0\). Otherwise all three letters are equal, and the coefficient is \(\sum_id_iM_{h_i}'\neq0\) by the choice of the root. So each triple of pairs excludes a proper subspace of the space of all families \((w_s)\) over \(\mathbb F_p\), and so does each condition \(w_s\neq0\). The number of these subspaces does not depend on \(p\). For large \(p\) they do not cover the whole space. This completes the proof of Lemma 10. \(\square\)

### 8.7. Four independent directions

The next lemma lets us choose rotations so that no four marks can be reached from each other by short words.

**Lemma 11 (general position in four dimensions).** Let \(F\) be the free group on \(d\) letters, \(d\geq1\). Choose a rotation in \(SO(4)\) for each generator, and write \(ge\) for the image of \(e\in\mathbb R^4\) under the rotation given by \(g\in F\). For any finite list of quadruples of distinct elements \(g_1,g_2,g_3,g_4\) of \(F\), there is a dense open set of choices of the \(d\) rotations and \(e\) for which the four vectors \(g_ie\) of each quadruple are linearly independent.

**Proof.** Write the rotations as \(x\mapsto qxr^*/(|q||r|)\) with quaternions \(q,r\neq0\). The inverse uses \(q^*\) and \(r^*\). So up to a positive factor the determinant of the four images is a polynomial with integral coefficients in the coordinates of \(e\) and of the \(2d\) quaternions. If this polynomial is not zero, then it is different from zero on a dense open set, and a finite intersection of such sets is dense and open. The rotations depend continuously on the quaternions, and every rotation occurs. So the good choices of the rotations and \(e\) are then dense. They always form an open set, because the determinant of the four images depends continuously on the rotations and \(e\). So let \(g_1,\ldots,g_4\) be four different reduced words. It is enough to find values of the variables in some commutative ring of characteristic zero for which the determinant is not zero. We use the ring \(\mathbb C[X]\). Over this ring we can identify quaternions with two by two matrices as in §8.2, where the conjugate becomes the adjugate.

*The matrices.* For each of the \(2d\) letters \(s\) choose a positive number \(\rho_s\), different numbers for different letters. For a generator \(a\) put
\[
 T_a=\begin{pmatrix}\rho_a&-1\\\rho_a\rho_{a^{-1}}+X&-\rho_{a^{-1}}\end{pmatrix},\qquad
 T_a'=\begin{pmatrix}\rho_a^2&-1\\\rho_a^2\rho_{a^{-1}}^2+X^2&-\rho_{a^{-1}}^2\end{pmatrix},
\]
and let \(T_{a^{-1}}\) and \(T_{a^{-1}}'\) be the adjugate matrices. Then \(\det T_s=X\) and \(\det T_s'=X^2\) for all letters. With \(l(\rho)\) and \(\lambda(\rho)\) as in §8.2 the value of \(T_s\) at \(X=0\) is \(\pm l(\rho_{s^{-1}})\lambda(\rho_s)\), and that of \(T_s'\) is \(\pm l(\rho_{s^{-1}}^2)\lambda(\rho_s^2)\). For a word \(g=s_1\cdots s_k\) let \(T_g=T_{s_1}\cdots T_{s_k}\) and \(T_g'=T_{s_1}'\cdots T_{s_k}'\). We take \(q=T_a\) and \(r=T_a'\) for the generator \(a\), and \(e=l(0)\lambda(0)\). For a column \(y\) with entries \(y_1,y_2\) let \(\hat y=(y_2,-y_1)\). Then \(\lambda(0)=\widehat{l(0)}\), and \(\widehat{Ty}=\hat y\operatorname{adj}T\) for a matrix \(T\). So the image of \(e\) under \(g\) is
\[
 T_g\,l(0)\lambda(0)\,\operatorname{adj}T_g'=x_g\,\widehat{y_g},\qquad x_g=T_gl(0),\quad y_g=T_g'l(0).
\]
Write \(x_i,y_i\) for \(x_{g_i},y_{g_i}\), and put \(A_{ij}=\det(x_i,x_j)\) and \(B_{ij}=\det(y_i,y_j)\). With the matrix entries in the order \(11,12,21,22\), expansion gives the determinant of the four matrices \(x_i\widehat{y_i}\) as
\[
 A_{13}A_{24}B_{12}B_{34}-A_{12}A_{34}B_{13}B_{24}.
 \tag{49}
\]

*Two words.* Let \(c_{ij}\) be the length of the longest common beginning of the words \(g_i\) and \(g_j\).

(50) *For \(i\neq j\) we have \(A_{ij}=X^{c_{ij}}\alpha_{ij}\) and \(B_{ij}=X^{2c_{ij}}\beta_{ij}\) with polynomials \(\alpha_{ij},\beta_{ij}\) that are not zero at \(X=0\).*

Since \(\det(Tx,Ty)=\det T\det(x,y)\), a common first letter contributes a factor \(X\) to \(A_{ij}\) and \(X^2\) to \(B_{ij}\). So we may assume that the two words have different first letters or that one of them is empty. Put \(u(1)=0\), and \(u(g)=\rho_{s_1^{-1}}\) for a reduced word \(g=s_1\cdots s_k\) with \(k\geq1\). At \(X=0\) the vector \(x_g\) is a nonzero multiple of \(l(u(g))\), because the numbers \(\rho_{s_i}-\rho_{s_{i+1}^{-1}}\) and \(\rho_{s_k}\) are not zero. In the same way \(y_g\) is a nonzero multiple of \(l(u(g)^2)\) there. The numbers \(u(g)\geq0\) are different for words with different first letters. Now \(\det(l(u),l(u'))=u'-u\) proves (50).

*Four different first letters.* This includes the case that one of the words is empty. Put \(u_i=u(g_i)\). At \(X=0\) the determinant (49) is a nonzero multiple of
\[
 (u_3-u_1)(u_4-u_2)(u_2^2-u_1^2)(u_4^2-u_3^2)-(u_2-u_1)(u_4-u_3)(u_3^2-u_1^2)(u_4^2-u_2^2)
 =-\prod_{i<j}(u_j-u_i)\neq0.
\]

*Exactly two words with the first letter \(s\).* Let them be \(g_3\) and \(g_4\). Then \(c_{13}=c_{24}=0\) and \(c_{34}\geq1\). The first product in (49) is divisible by \(X^{2(c_{12}+c_{34})}\). The second one is \(X^{c_{12}+c_{34}}\) times a polynomial that is not zero at \(X=0\). So the difference is not zero.

*At least three words with the first letter \(s\).* Apply \(s^{-1}\) to all four words. On the matrices this is the map \(E\mapsto T_{s^{-1}}E\operatorname{adj}T_{s^{-1}}'\), which is invertible over the field \(\mathbb C(X)\). It takes the image of \(e\) under \(g\) to the image under \(s^{-1}g\), up to a factor \(X^3\) if \(g\) begins with \(s\), since \(T_{s^{-1}}T_s=X\) and \(T_{s^{-1}}'T_s'=X^2\). So it is enough to prove independence for the four new reduced words. At least three words have become shorter by one letter, and the fourth one has become longer by at most one. So the total length has decreased. After finitely many steps we arrive at one of the other cases. \(\square\)

## 9. Fitting three short rows in dimension four

### 9.1. Boundaries and forced choices

**The three kinds of rows.** The first motion in each row is the identity. Each row has two further motions.

* In \(A_j\) they are the rotations \(D_j\) and \(E_j\), for \(1\leq j\leq m-2\).
* In B they are the rotation \(R\) and the motion \(s(x)=Sx+t\delta^2w\).
* In C they are \(u(x)=Ux+t(e+\delta d)\) and \(v(x)=Vx+t(-e+\delta d)\).

Here \(D_j,E_j,R,S,U,V\) belong to \(SO(4)\), the vectors \(w,e,d\) to \(\mathbb R^4\), and we always assume \(0<\delta<1\) and \(0<t<\delta^2\). We call all this together the **data**. The data are **rational** if all these motions are rational. The ball has the center zero and the radius \(r\), and it may be open or closed. Its points are the sources, and the targets are the tagged points of the rows. A target is joined to those of its three inverse images that belong to the ball.

For a target in an A row all three inverse images belong to the ball, and for a target in B at least two. So a target of degree one occurs only in C, and its source is the point itself. As in §7.1 we put a mark there. The graph \(J\) has the following edges.

* A B edge joins \(R^{-1}y\) and \(y\) if \(s^{-1}y\) is outside the ball. We call \(y\) its target.
* A C edge leads from \(y\) to that one of the points \(u^{-1}y,v^{-1}y\) which belongs to the ball, if the other one does not. It has the label \(U\) or \(V\), respectively.

At most one C edge starts at a given point, and none starts at a mark. A walk uses C edges forward or backward. If a C step follows directly after a backward C step, then it is backward too, because the only C edge that starts at the point just reached is the one we came along. Two C edges that end at the same point have different labels, since \(u\) and \(v\) are injective.

**Lemma 12 (near the sphere).** Let \(r>0\) and \(L\geq1\), and let \(G\) be a finite set of reduced words in the letters \(D_j^{\pm1},E_j^{\pm1},R^{\pm1},s^{\pm1},u^{\pm1},v^{\pm1}\). There are rational data with translation parts of length at most \(r/16\) that satisfy the conclusions of Lemma 10 for this \(L\) and also the following four statements, both for the open and for the closed ball of radius \(r\).

1. Every walk in \(J\) has at most \(146\) edges.
2. No walk in \(J\) connects two different marks.
3. No target of degree three has all three sources reserved.
4. Different words in \(G\) take a marked source to different points, and at most three of these points are marked.

For rational data all inverse images of a rational point are rational. So the four statements then hold for the rational part of the open ball as well.

Here is the plan for the proof. We take data close to special data that depend on a small angle \(\alpha\). If one of the first three statements failed there, then we could pass to a limit twice, first with \(\delta\to0\) and then with \(\alpha\to0\). In the second limit only inequalities between a few inner products remain, and they contradict each other. The fourth statement follows from general position.

### 9.2. The first limit

*Special data.* Write \(H_a\) for the rotation through the angle \(a\) in the first coordinate plane and \(3a\) in the second. For a small angle \(\alpha>0\) put \(\gamma=\alpha^2\). The special data for \(\alpha\) are
\[
 D_j=S=H_\alpha,\qquad E_j=H_{3\alpha},\qquad U=H_{2\gamma},\qquad V=H_{-3\gamma},\qquad R=R_0,
\]
where
\[
 R_0(x_0,x_1,x_2,x_3)=\bigl(-\tfrac35x_0-\tfrac45x_1,\ \tfrac45x_0-\tfrac35x_1,\ -x_3,\ x_2\bigr),
\]
together with the vectors
\[
 w_0=(2,-1,2,-2),\qquad e_0=(1,0,1,0),\qquad d_0=(0,1,0,3).
\]
All these rotations preserve the two coordinate planes. So they commute.

Keep \(\alpha\) fixed for the moment. Consider a sequence of data whose rotations and vectors \(w,e,d\) tend to the special ones while \(\delta\to0\), and with it \(t<\delta^2\). For each of these data let a walk in \(J\) be given, always with the same number and the same kinds of steps. After passing to a subsequence its points converge. We write \(X,Y,Z\) for the limits of points \(x,y,z\).

*The depth.* For a point \(x\) put \(h(x)=(r^2-\|x\|^2)/2t\). The depth \(h\) is nonnegative on the ball and nonpositive outside of it. For a motion \(g(x)=\rho x+ta\) with \(\rho\in SO(4)\) we have
\[
 h(g^{-1}y)=h(y)+y\cdot a-\tfrac t2\|a\|^2.
\]
We apply this to the inverse images that are inside or outside the ball. The constants in \(O(\cdot)\) are the same for all data of the sequence.

* At a mark \(x\) we have \(h(x)+|x\cdot e|+\delta\,x\cdot d\leq O(t)\).
* The target \(y\) of a B edge satisfies \(h(y)+\delta^2\,y\cdot w\leq O(\delta^4t)\). Both ends of the edge have the depth \(h(y)\).
* For a C edge from \(y\) to \(z\) put \(\sigma=1\) if the label is \(U\) and \(\sigma=-1\) if it is \(V\). Then
\[
 h(z)=h(y)+\sigma\,y\cdot e+\delta\,y\cdot d+O(t),\qquad
 h(y)-\sigma\,y\cdot e+\delta\,y\cdot d\leq O(t). \tag{51}
\]
The second formula bounds \(\sigma\,y\cdot e\) from below. We insert this into the first one and get
\[
 h(z)\geq2h(y)+2\delta\,y\cdot d-O(t). \tag{52}
\]

*What remains in the limit.* By these inequalities the depths of marks and of ends of edges are bounded. So the limits of these points lie on the sphere of radius \(r\). We call a point \(X\) of this sphere a **mark position** if \(X\cdot e_0=0\) and \(X\cdot d_0\leq0\). The limits have the following properties.

(53) *The limit of a mark is a mark position.*

(54) *The target \(y\) of a B edge satisfies \(Y\cdot w_0\leq0\).*

(55) *For a C edge from \(y\) to \(z\) with the label \(U\) we have \(Z=H_{-2\gamma}Y\) and \(Y\cdot e_0\geq0\). If the label is \(V\), then \(Z=H_{3\gamma}Y\) and \(Y\cdot e_0\leq0\).*

(56) *Let C edges lead from \(x_0\) to \(x_1\), from \(x_1\) to \(x_2\), and so on up to \(x_k\). Then \(|X_j\cdot e_0|\geq\sum_{q<j}|X_q\cdot e_0|\) for all \(j<k\).*

(57) *If a C edge leads from \(y\) to \(z\), and \(z\) is also an end of a B edge, then \(Y\) is a mark position.*

(58) *If a C edge leads from \(y\) to a mark \(x\), then \(Y\cdot e_0=0\) and \(2\,Y\cdot d_0+X\cdot d_0\leq0\).*

For (53) note that \(h(x)\geq0\). So \(|x\cdot e|\leq O(\delta)\), and dividing \(\delta\,x\cdot d\leq O(t)\) by \(\delta\) gives \(X\cdot d_0\leq0\), because \(t<\delta^2\). In the same way we get (54) after dividing by \(\delta^2\). The second formula in (51) shows that \(0\leq h(y)\leq\sigma\,y\cdot e+O(\delta)\), and (55) follows. If \(\sigma_q\) belongs to the edge from \(x_q\) to \(x_{q+1}\), then the first formula in (51) gives \(h(x_j)\geq\sum_{q<j}\sigma_q\,x_q\cdot e-O(\delta)\). Together with \(h(x_j)\leq\sigma_j\,x_j\cdot e+O(\delta)\) this implies (56), since \(\sigma_q\,X_q\cdot e_0=|X_q\cdot e_0|\).

In the last two statements the end \(z\) of the C edge satisfies \(h(z)\leq O(\delta)\). So (51) gives \(\sigma\,Y\cdot e_0\leq0\), and with (55) we get \(Y\cdot e_0=0\). In (57) we even have \(h(z)\leq O(\delta^2)\). Then (52) gives \(2\delta\,y\cdot d\leq O(\delta^2)\), and \(Y\cdot d_0\leq0\). In (58) we use \(h(x)\leq-\delta\,x\cdot d+O(t)\) at the mark \(z=x\). With (52) we get \(2\delta\,y\cdot d+\delta\,x\cdot d\leq O(t)\), and we divide by \(\delta\).

### 9.3. A finite certificate for B edges

Successive B edges in a walk all lead in the same direction, from \(R^{-1}y\) to \(y\) or from \(y\) to \(R^{-1}y\). Otherwise we would go back along the same edge.

(59) *Let \(X_0,\ldots,X_l\) be points of the sphere with \(X_i=R_0X_{i-1}\) and \(X_i\cdot w_0\leq0\) for \(1\leq i\leq l\). Then \(l\leq4\). If \(l\geq1\), then \(X_0\) and \(X_l\) are not both mark positions.*

The proof uses linear relations between inner products. The first of the following relations holds for every \(X_0\), and the other ones hold if \(X_0\cdot e_0=X_l\cdot e_0=0\).
\[
\begin{aligned}
 l=5:&\quad5\,X_1\cdot w_0+6\,X_2\cdot w_0+10\,X_3\cdot w_0+6\,X_4\cdot w_0+5\,X_5\cdot w_0=0,\\
 l=1:&\quad3\,X_0\cdot d_0+3\,X_1\cdot d_0+10\,X_1\cdot w_0=0,\\
 l=2:&\quad5\,X_0\cdot d_0+X_2\cdot d_0+6\,X_1\cdot w_0=0,\\
 l=3:&\quad11\,X_1\cdot w_0+10\,X_2\cdot w_0+11\,X_3\cdot w_0=0,\\
 l=4:&\quad6\,X_1\cdot w_0+5\,X_2\cdot w_0+X_3\cdot w_0=0.
\end{aligned}
\]

Suppose that there is a sequence with \(l=5\), or one with \(1\leq l\leq4\) between two mark positions. Then all terms in its relation are nonpositive. So they all vanish. But the linear equations for \(X_0\) that we get in this way, including \(X_0\cdot e_0=X_l\cdot e_0=0\) if \(l\leq4\), have only the solution \(X_0=0\). All this is a short computation with rational numbers. The case \(l>5\) contains the case \(l=5\).

### 9.4. A cubic bounds the C paths

For a point \(X=(\xi_0,\xi_1,\xi_2,\xi_3)\) of the sphere put \(f_X(a)=X\cdot H_ae_0\). Its derivative is \(f_X'(a)=X\cdot H_ad_0\). So \(H_{-a}X\) is a mark position exactly if \(f_X(a)=0\) and \(f_X'(a)\leq0\). In this case we say that \(X\) *has a mark position at the time* \(a\). We think of \(H_{-a}X\) as the point on the orbit of \(X\) that belongs to the time \(a\). By (55) the time increases by \(2\gamma\) along a C edge with the label \(U\), and it decreases by \(3\gamma\) along one with the label \(V\). The formulas for \(\cos3a\) and \(\sin3a\) give
\[
 f_X(a)=(\xi_0+\xi_2)\cos^3a+(\xi_1+3\xi_3)\cos^2a\sin a+(\xi_0-3\xi_2)\cos a\sin^2a+(\xi_1-\xi_3)\sin^3a .
\]
Write \(c_0,c_1,c_2,c_3\) for the four coefficients. They determine \(X\).

*Rescaling.* Let \(\eta\) run through a sequence of positive numbers tending to zero, and for each \(\eta\) let a point \(X\) of the sphere be given, with \(X\to X^*\). Divide \(f_X(\eta\sigma)\) by \(M=\max_k|c_k|\eta^k\). Since \(\cos(\eta\sigma)\to1\) and \(\sin(\eta\sigma)/\eta\to\sigma\), a subsequence of these functions of \(\sigma\) converges to a polynomial \(p\) of degree at most three, uniformly for bounded \(\sigma\) and together with the derivatives. One of the coefficients of \(p\) is \(1\) or \(-1\), so \(p\neq0\).

Suppose that the coefficient of \(\sigma^3\) in \(p\) is negative. Then \(c_3<0\) finally, and \(|c_k|\eta^k\leq M\leq O(|c_3|\eta^3)\). So \(c_k\to0\) for \(k<3\). Hence the limit \(X^*\) satisfies \(\xi_0+\xi_2=\xi_1+3\xi_3=\xi_0-3\xi_2=0\) and \(\xi_1-\xi_3\leq0\). In other words, \(X^*\) is a positive multiple of
\[
 T=(0,-3,0,1).
\]

(60) *Let \(\sigma\to s\) and \(\tau\to s'\neq s\) be such that \(\eta\sigma\) and \(\eta\tau\) are zeros of \(f_X\) with \(f_X'(\eta\tau)\leq0\) and \(2f_X'(\eta\sigma)\leq-f_X'(\eta\tau)\). Then \(X^*\) is a positive multiple of \(T\).*

(61) *There are no three sequences \(\sigma_1,\sigma_2,\sigma_3\) with different limits such that \(X\) has mark positions at the times \(\eta\sigma_1,\eta\sigma_2,\eta\sigma_3\).*

The first statement covers in particular two mark positions. For its proof write \(p(\sigma)=(\sigma-s)(\sigma-s')(A\sigma+B)\) and put \(\kappa=s'-s\) and \(q=\kappa(As+B)\). Then \(p'(s)=-q\) and \(p'(s')=q+A\kappa^2\). So the assumptions give \(q+A\kappa^2\leq0\) and \(A\kappa^2\leq q\). If \(A\geq0\), then the second inequality gives \(q\geq0\), and the first one gives \(A=q=0\). This would mean \(p=0\). Hence \(A<0\). In the second statement \(p\) would be a nonzero multiple of a product \((\sigma-s_1)(\sigma-s_2)(\sigma-s_3)\) with \(s_1<s_2<s_3\). But then \(p'(s_1)\) and \(p'(s_2)\) have opposite signs.

(62) *If \(\alpha\) is small enough, then in the first limit there are no \(24\) successive forward C steps.*

Otherwise such steps occur for a sequence \(\alpha\to0\). Let \(\gamma\sigma_0,\gamma\sigma_1,\ldots,\gamma\sigma_{23}\) be the times at which they start, with \(\sigma_0=0\). The numbers \(\sigma_j\) are integers, consecutive ones differ by \(2\) or \(-3\), and we may assume that they do not depend on \(\alpha\). Let \(X\) be the starting point, and rescale with \(\eta=\gamma\). By (56) the polynomial \(p\) satisfies \(|p(\sigma_j)|\geq\sum_{q<j}|p(\sigma_q)|\) for \(j\leq23\). Put \(\Sigma=|p(\sigma_0)|+|p(\sigma_1)|+|p(\sigma_2)|+|p(\sigma_3)|\). By induction \(|p(\sigma_j)|\geq2^{j-4}\Sigma\) for \(j\geq4\). On the other hand \(\sigma_0,\ldots,\sigma_3\) are four different integers, because no sum of one, two or three of the numbers \(2,-3\) is zero. So \(\Sigma>0\), and by Lagrange interpolation
\[
 |p(\sigma_{23})|\leq\sum_{i=0}^3|p(\sigma_i)|\prod_{j\leq3,\,j\neq i}\frac{|\sigma_{23}-\sigma_j|}{|\sigma_i-\sigma_j|}\leq69^3\,\Sigma<2^{19}\,\Sigma .
\]
This is a contradiction.

### 9.5. The second limit

We say that a statement holds *near* \(\alpha\) if it holds for all data that are sufficiently close to the special data for \(\alpha\) and have a sufficiently small \(\delta\). We will show that the first three statements of Lemma 12 hold near \(\alpha\) for all sufficiently small \(\alpha\). Suppose that one of them fails for a sequence \(\alpha\to0\). For each of these \(\alpha\) we take a first limit as in §9.2, for walks that show the failure. Then we let \(\alpha\) tend to zero. After passing to a subsequence the numbers and kinds of the steps are the same for all \(\alpha\), and the limit points converge again. In this second limit the rotations \(H_\alpha,H_{3\alpha},H_{2\gamma},H_{-3\gamma}\) tend to the identity. So a C step does not move the second limit of a point, while a B step moves it by \(R_0\) or \(R_0^{-1}\). The inequalities in (53) and (54) persist.

*Stretches of C edges.* Consider successive C steps in a walk. Their points have the same second limit \(X\). It is a mark position in each of the following three cases.

(63) *(a) A forward C step is followed by a B step. (b) A B step is followed by a backward C step. (c) A forward C step is followed by a C step that is not a forward step with the same label.*

In the cases (a) and (b) this follows from (57). In case (c) let the forward step lead from \(y\) to \(z\) in the first limit. The next step uses the other label, because a backward step with the same label would go back along the same edge. It is a forward step from \(z\) or a backward step from \(z\) to a point \(y'\). By (55) the point that starts the edge with the label \(U\) has a nonnegative inner product with \(e_0\), and the point that starts the edge with the label \(V\) a nonpositive one. Consider the times of these two points on the orbit of \(z\) under the rotations \(H_a\). If both steps are forward, then these are the times of \(y\) and \(z\). The time increases along \(U\) and decreases along \(V\), so the \(U\) edge starts at the smaller time. If the second step is backward, then both edges end at \(z\), and again the \(U\) edge starts at the smaller time. So there are times \(a<a'\) of size \(O(\gamma)\) with \(f_z(a)\geq0\geq f_z(a')\). Both values tend to \(f_X(0)\) in the second limit, so \(f_X(0)=0\). The mean value theorem gives \(f_z'\leq0\) at an intermediate time, which also tends to zero. Hence \(f_X'(0)\leq0\).

*The first statement.* Suppose that a nonempty stretch of C steps lies between two B steps. If its last step is forward, we have case (a). If its first step is backward, we have case (b). Otherwise case (c) occurs at some place in between. So the second limit of the stretch is a mark position. By (59) no run of B steps connects two mark positions. Hence a walk contains at most two runs of B steps, and at most three stretches of C steps. A run has at most four steps by (59). In a stretch no forward step follows a backward one, and its backward steps, read backwards, are successive forward steps. So by (62) it has at most \(2\cdot23\) steps. Together these are at most \(2\cdot4+3\cdot46=146\) steps. So there is no walk with \(147\) edges near \(\alpha\) if \(\alpha\) is small. From now on we consider only such \(\alpha\). Then all walks have bounded length.

*Walks from a mark.* We note that
\[
 T\cdot w_0=1>0,\qquad R_0T\cdot w_0=1>0. \tag{64}
\]
So by (54) no B step leads to or from a point whose second limit is a positive multiple of \(T\).

(65) *In the second limit a walk that starts at a mark has one of the following two forms. (i) It consists only of backward C steps, or it has no steps. (ii) It starts with a nonempty run of B steps. After the run it has only forward C steps, all with the same label, or no further steps.*

Let \(x_0\) be the mark. Suppose first that the walk contains a B step, but does not start with one. No C edge starts at \(x_0\). So the first step is a backward C step to a point \(y\), and all steps before the first B step are backward C steps. By (53) and (58), taken in the first limit, \(f_{x_0}\) has a zero with nonpositive derivative at the time \(0\), and a second zero at the time \(-2\gamma\) or \(3\gamma\) of \(y\), where the derivatives satisfy the condition in (60). So the second limit of \(x_0\) is a positive multiple of \(T\). It is also the limit of the point where the first B step begins. This contradicts (64).

So a walk with a B step starts with a run of B steps. By (59) the end of the run is not a mark position. So none of the three cases (63) can occur right after the run. Therefore the next step, if there is one, is a forward C step, and it is followed only by forward C steps with the same label. A walk without B steps starts with a backward C step, and then all its steps are backward.

*The second statement.* A source carries at most one mark. Suppose that a walk with at least one step leads from a mark to a mark \(x\). Its last step is not a backward C step, because no C edge starts at \(x\). So the walk has the form (ii). By (53) the second limit \(X\) of the mark \(x\) is a mark position. But C steps do not move the second limit. So \(X\) is also the limit of the end of the run of B steps, which is not a mark position by (59). This is a contradiction.

### 9.6. Why a target still has a free choice

Suppose that the three sources of a target of degree three are reserved. Let \(y\) be the coordinate of the target, and let \(Y\) be its second limit. For each source \(z\) there is a walk from a mark \(x_0\) to \(z\). By (65) and (55) we have in the first limit
\[
 x_0=H_{\gamma\sigma}R_0^nz. \tag{66}
\]
The B run gives an integer exponent \(|n|\leq4\) by (59). By (62) there are at most 23 C steps, reading a backward run in reverse. Each contributes an integer of absolute value at most 3 to \(\sigma\), so \(|\sigma|\leq69\). In the form (i) \(n=0\). In the form (ii) \(n\neq0\), and \(\sigma=2k\) or \(\sigma=-3k\) if the walk ends with \(k\) forward C steps with the label \(U\) or \(V\), respectively. So the point \(R_0^nz\) has a mark position at the time \(-\gamma\sigma\).

*The number \(n\) is determined by the second limit \(Z\) of \(z\).* In the second limit there is a run of B steps between \(Z\) and the mark position \(R_0^nZ\). For two different numbers \(n\) these two runs together would contain a run between two mark positions, contrary to (59). If \(n\neq0\), then a B step begins at the mark, and by (64) \(R_0^nZ\) is not a positive multiple of \(T\).

*Row A.* The three sources are \(y,H_{-\alpha}y,H_{-3\alpha}y\) in the first limit, and they have the same second limit \(Y\). So \(n\) is the same for all three. Since a source \(H_{-\kappa\alpha}y\) with \(\kappa\in\{0,1,3\}\) gives a mark position of \(R_0^nH_{-\kappa\alpha}y\) at a time \(-\gamma\sigma_\kappa\), the point \(R_0^ny\) has mark positions at the three times
\[
 \kappa\alpha-\gamma\sigma_\kappa=\alpha(\kappa-\alpha\sigma_\kappa),\qquad\kappa=0,1,3 .
\]
The numbers \(\sigma_\kappa\) are bounded. So this contradicts (61) with \(\eta=\alpha\).

*Row B.* The sources are \(y\), \(R_0^{-1}y\) and \(H_{-\alpha}y\). As before the first and the last one have the same number \(n\), and \(R_0^ny\) has mark positions at times \(\alpha(0-\alpha\sigma_0)\) and \(\alpha(1-\alpha\sigma_1)\). By (60) \(R_0^nY\) is a positive multiple of \(T\). So \(n=0\), and \(Y\) itself is such a multiple. For the source \(R_0^{-1}y\) let \(n'\) be the number in (66). If \(n'\geq1\), then the run of B steps between \(R_0^{-1}Y\) and \(R_0^{n'-1}Y\) contains a step between \(R_0^{-1}Y\) and \(Y\), contrary to (64). So \(R_0^{-l}T\) is a positive multiple of a mark position for \(l=1-n'\in\{1,\ldots,5\}\). But the inner products
\[
 R_0^{-l}T\cdot e_0=-\tfrac75,\ \tfrac{72}{25},\ -\tfrac{257}{125},\ -\tfrac{1008}{625},\ \tfrac{12473}{3125}\qquad(l=1,\ldots,5)
\]
are all different from zero.

*Row C.* The sources are \(y\), \(H_{-2\gamma}y\) and \(H_{3\gamma}y\), the limits of \(y\), \(u^{-1}y\) and \(v^{-1}y\). They have the same second limit and the same number \(n\). Since the target \((y,\mathrm C)\) has degree three, \(y\) is not a mark, and no C edge starts at \(y\). So the walk from a mark to \(y\) has at least one step, and its last step is not a backward C step. It has the form (ii), and \(n\neq0\). Hence the walk to \(u^{-1}y\) has the form (ii) as well. Let \(\sigma\) and \(\sigma'\) be the numbers in (66) for the sources \(y\) and \(u^{-1}y\). Then \(R_0^ny\) has mark positions at the times \(-\gamma\sigma\) and \(\gamma(2-\sigma')\). If they are different, then \(R_0^nY\) is a positive multiple of \(T\) by (60). This is impossible for \(n\neq0\). So \(\sigma'=\sigma+2\). Both numbers belong to \(\{0,2,4,\ldots\}\cup\{-3,-6,\ldots\}\). Therefore \(\sigma\geq0\) and \(\sigma'>0\). So the walk to \(u^{-1}y\) ends with a forward C step with the label \(U\). This step starts at \(u(u^{-1}y)=y\), although no C edge starts at \(y\). This contradiction proves the third statement near \(\alpha\).

### 9.7. Choosing the data in order

Fix \(\alpha\) so small that the first three statements hold near \(\alpha\). We may assume that \(G\) contains the inverses of its elements. Let \(G'\) consist of \(G\) and of all powers \((g'^{-1}g)^k\) with \(g,g'\in G\) and \(0\leq k\leq3\).

*General position.* By Lemma 11 we can choose rotations and a vector \(e_1\) as close as we like to the special ones for \(\alpha\) such that any four different words in \(G'\) take \(e_1\) to independent vectors. Here a word acts by its linear part. We choose them so close that the first three statements hold for all data that are sufficiently close to these rotations and to \(w_0,e_1,d_0\) and have a sufficiently small \(\delta\).

*The fourth statement* also holds for such data if they are close enough and \(\delta\) is small enough. Otherwise we get a sequence of data tending to the chosen ones, with \(\delta\to0\), and marks \(x\) that violate it, always with the same words. The mark inequality in §9.2 shows as before that the limit \(X\) has the norm \(r\) and satisfies \(X\cdot e_1=0\). Suppose that \(gx=g'x\) for two different words \(g,g'\in G\). In the limit the linear parts satisfy \(gX=g'X\). So the word \(a=g'^{-1}g\neq1\) fixes \(X\), and
\[
 X\cdot a^ke_1=a^{-k}X\cdot e_1=X\cdot e_1=0\qquad(0\leq k\leq3).
\]
The words \(1,a,a^2,a^3\) are different, because a free group has no elements of finite order. So \(X=0\), a contradiction. Suppose next that the points \(g_1x,\ldots,g_4x\) are marked for four different words \(g_i\in G\). In the limit \(g_iX\cdot e_1=0\). So \(X\) is orthogonal to the four independent vectors \(g_i^{-1}e_1\), and again \(X=0\).

*Rational data.* Now fix \(\delta\) so small that all four statements hold for all \(t\in(0,\delta^2)\) and for all rotations and vectors \(w,e,d\) in some neighborhood of the chosen ones, and also so small that the translation parts are bounded by \(r/16\). For a fixed \(\delta\) the vectors \(w,e,d\) depend continuously on the three vectors
\[
 \delta^2w,\qquad e+\delta d,\qquad-e+\delta d .
\]
So we can apply Lemma 10 to the motions with these translation parts. It gives rational motions whose rotations and vectors \(w,e,d\) lie in the neighborhood. Finally choose a rational number \(t\) with \(0<t<\delta^2\) and multiply the translation parts by \(t\). This does not change the conclusions of Lemma 10. This completes the proof of Lemma 12. \(\square\)

### 9.8. Matching the center neighborhoods

We now apply Lemma 9 with \(3m\) labels, \(W=147\) and
\[
 N=24(9m^2+1)^{147}.
\]
Choose the data by Lemma 12 with \(L=4N+1\), where \(G\) is the set of all reduced words of length at most \(4N\).

*Small balls.* A small ball \(\beta\) of radius \(\rho\) about zero is a target in every row. We match it separately. In the first A row it is its own source. In rows B and C we use the motions \(s\) and \(u\) and the source balls about \(s^{-1}0\) and \(u^{-1}0\). For each further A row we choose a rational point \(c\) near zero and use the ball about \(c\) as a source, with the translation \(x\mapsto x-c\) as a fourth label. All source balls have the radius \(\rho\), and \(\rho^2\) is irrational. We remove these balls from the sources and \(\beta\) from the targets in every row. The balls have to be chosen such that they do not disturb each other.

(67) *The points \(c\) and the radius \(\rho\) can be chosen such that the source balls are disjoint and lie in the ball of radius \(r/4\), such that every remaining target loses at most one of its labels, and such that every remaining source has at most one label that leads to a target that has lost a label.*

First we look at the centers alone. We call \(0\), \(s^{-1}0\) and \(u^{-1}0\) the special centers. The points \(c\) are chosen one after the other as rational points of norm less than \(r/8\) with the following property. No reduced word of length at most four, including the empty one, takes \(c\) to a special center or to one of the points chosen before, and no nonempty one takes \(c\) to itself. This excludes only finitely many points and proper affine subspaces. Indeed by Lemma 10(i),(ii) no such word is the identity motion. We claim the following for any two centers \(z,z'\), equal or not.

* *Let \(g\neq g'\) be two labels in the same row with \(gz=g'z'\). Then this point is \(0\).*
* *Let \(gz\neq0\) and \(g'z'\neq0\) be coordinates of targets in the rows of the labels \(g\) and \(g'\), and let \(h\neq h'\) be labels in these two rows, respectively, such that \(h^{-1}gz=h'^{-1}g'z'\). Then this point is a center.*

If \(z\) or \(z'\) is not special, then the first equation is impossible. For \(g'^{-1}g\) is a nonempty word of length at most two, after deleting identities, and it takes \(z\) to \(z'\). In the second statement there is nothing to show if \(h=g\) or \(h'=g'\). Otherwise \(g'^{-1}h'h^{-1}g\) becomes a nonempty reduced word if we delete the identities, because \(h\neq g\), \(h'\neq g'\) and \(h\neq h'\). So this equation is impossible as well.

Now let both centers be special, \(z=a0\) and \(z'=a'0\) with \(a,a'\in\{1,s^{-1},u^{-1}\}\). If \(gz\neq0\), then nothing cancels in the word \(ga\), and it contains one of the letters \(s,u,v\) or an inverse of them. Its first letter is \(g\) if \(g\neq1\), and otherwise it is an inverse letter. So for two different labels \(g,g'\) in the same row the words \(ga\) and \(g'a'\) have different first letters, and Lemma 10(ii) proves the first statement. In the second statement let again \(h\neq g\) and \(h'\neq g'\). Then \(h^{-1}ga\) is reduced too. Its first letter is \(h^{-1}\) if \(h\neq1\), and \(g\) if \(h=1\). The same holds for \(h'^{-1}g'a'\). If these first letters were equal, then either \(h=h'\) are the same label, or \(h=h'=1\) and \(g=g'\). In the second case \(h\) and \(h'\) are the identities of the same row, so again they are the same label. This contradicts \(h\neq h'\), and Lemma 10(ii) shows that the equation is impossible. In the same way we see that the three special centers are different. The words used here have at most three letters.

Now let \(\rho<r/8\) be so small that \(2\rho\) is less than the distance between any two different points of the form \(z\), \(gz\) or \(h^{-1}gz\) with a center \(z\) and labels \(g,h\) in the same row. Since the motions are isometries, they take the balls about the centers to balls of the same radius. If a remaining target lost two labels \(g\neq g'\), then its coordinate \(y\) would lie in balls about \(gz\) and \(g'z'\). These centers would be equal, and hence zero. So \(y\in\beta\), and the target would have been removed. If a source \(x\) had two labels \(h\neq h'\) that lead to targets which have lost labels \(g\) and \(g'\), then \(x\) would lie in balls about \(h^{-1}gz\) and \(h'^{-1}g'z'\). Again these points are equal. So they are a center, and \(x\) would have been removed. This proves (67).

*The remaining graph.* We check the assumptions of Lemma 9. Every remaining source \(y\) is the coordinate of a remaining target in every row, since \(\beta\) is one of the source balls. The motions change the norm by at most \(r/16\). A target that has lost a label because of the small balls has a coordinate of norm less than \(\frac5{16}r\), and its other two sources have a norm less than \(\frac38r\). So it still has degree two. On the other hand, a target that misses a source because of the sphere has a coordinate of norm at least \(\frac{15}{16}r\), and its sources have a norm of at least \(\frac78r\). So the marks and the old edges of \(J\) remain as they were. By (67) each new edge of \(J\) joins two different points, which belong to no other edge of \(J\). So a walk through a new edge has only one step, and it does not start at a mark. Hence the statements 1 to 4 of Lemma 12 hold for the remaining graph too, and they give the conditions 1 to 4 of the criterion. Condition 5 is Lemma 10(iii). No central loop at zero occurs, because zero has been removed.

So Lemma 9 gives a perfect matching of the remaining graph, both for the open and for the closed real ball. For the rational ball all sets that occur are clopen, because \(\rho^2\) is irrational, and we get a clopen matching. Now add the small balls. The label pieces for the ball \(\beta\) in the first A row and in rows B and C are united with the pieces of the labels \(1\), \(s\) and \(u\) of these rows. So we need three pieces in each row and one more in each of the \(m-3\) further A rows. Lemma 3 gives \(3m+(m-3)=4m-3\) pieces with the property of Baire. By §3.5 this number is the least possible. This proves the four-dimensional part of Theorem 1 for \(m\geq3\).

### 9.9. How far apart must the translations point?

Here are two checks on the construction. They hold for all solutions in Theorem 1 with \(4m-3\) pieces in dimension four, \(m\geq3\), in the real ball with the property of Baire and in the rational ball with clopen pieces. By §3.5 exactly three rows have three pieces, one row of each type. Translate the center of the ball to zero, and take the disjoint open representatives from (3). Now compose the motions of each of these three rows with the inverse of a central one. This orthogonal map takes \(U\) onto itself. So the images of the representatives still lie in \(U\), and in each row they are together still dense in \(U\). After this the motions in row A are three orthogonal maps \(a_1,a_2,a_3\). Row B has the central motions \(1\) and \(R\) and a third motion with the translation vector \(w\). Row C has the identity and two motions with the translation vectors \(u\) and \(v\). We show that
\[
 \dim\operatorname{span}\{R^iw:i\in\mathbb Z\}\geq3,\qquad
 \angle(u,v)>3\pi/4 .
\]
In particular an isoclinic rotation, satisfying \(R^2-2\cos(\varphi)R+1=0\), cannot serve as \(R\), since then all vectors \(R^iw\) lie in the span of \(w\) and \(Rw\). The proofs use these representatives and Lemma 2.

**The dimension.** Suppose that the span has dimension at most two. Its orthogonal complement \(F\) is invariant under \(R\) and has dimension at least two. So there is a point \(x\in F\) with \(\|x\|=r\), \(x\cdot u\leq0\) and \(x\cdot v\leq0\). Choose \(0<r'<r\) with \(r^2-r'^2<\frac12\|w\|^2\), and let \(S\) be the set of all points \(y\) with \(r'<\|y\|<r\) whose distance from \(F\) is less than \(\frac14\|w\|\). This is an open set with \(RS=S\). For \(y\in S\) we have \(y\cdot w<\frac14\|w\|^2\), because \(w\) is orthogonal to \(F\). So
\[
 \|y-w\|^2>r'^2-\tfrac12\|w\|^2+\|w\|^2>r^2,
\]
and in row B only the central motions reach \(y\), from \(y\) and from \(R^{-1}y\). The set \(X\) of all points \(y\in S\) with \(\|y-u\|>r\) and \(\|y-v\|>r\) is open, and it is not empty, since it contains points close to \(x\). No translated motion of row C reaches it. So every point of \(X\) can only come from itself in row C. Now apply Lemma 2 to \(S\) with the edges from \(z\) to \(R^{-1}z\) for all \(z\in S\), and with loops at all points of \(X\). For row B use the two central representatives restricted to \(S\) as marks. For the loops use the row C identity representative restricted to \(X\) at one end and the empty set at the other. The row images are dense on these open domains. The lemma gives \(\mu(S)+\mu(X)\leq\mu(S)\), a contradiction.

**The angle.** Choose \(0<r'<r\) with \(r^2-r'^2\leq\|w\|^2,\|u\|^2,\|v\|^2\), and let now \(S\) be the shell \(r'<\|y\|<r\). Let \(D\) be the set of all points \(y\in S\) with \(\|y-w\|>r\), and let \(X\) be the set of all points \(y\in S\) with \(\|y-u\|>r\) and \(\|y-v\|>r\). The translated motion of row B does not reach \(D\), and those of row C do not reach \(X\). In §3.4 we have seen that \(\mu(D)>\frac12\mu(S)\). The set \(X\) contains all points of \(S\) with \(y\cdot u\leq0\) and \(y\cdot v\leq0\). They form a wedge with the angle \(\pi-\angle(u,v)\), so
\[
 \mu(X)\geq\frac{\pi-\angle(u,v)}{2\pi}\,\mu(S).
\]
We will show that
\[
 \mu(D)+4\mu(X)\leq\mu(S). \tag{68}
\]
Then \(\mu(X)<\frac18\mu(S)\), and the bound for the angle follows.

*Occupied sources.* Let \(V_0\) be the open representative for the identity in row C, and let \(V_1,V_2,V_3\) be those for \(a_1,a_2,a_3\). The points of \(X\) are needed as sources in row C. In other words \(X\subseteq\overline{V_0}\). If two of the three sources of a target in row A are needed elsewhere, then the target needs the third one. In this way more and more sources become occupied. Put \(O_i^0=\varnothing\) for \(i=1,2,3\). If \(O_1^j,O_2^j,O_3^j\) are defined, let \(Q_k^j\) be the set of all \(y\in S\) such that \(a_k^{-1}y\) belongs to \(X\) or to one of the two sets \(O_i^j\) with \(i\neq k\). Here the label \(k\) is excluded for the target \(y\). Then let \(O_i^{j+1}\) be the set of all \(z\in S\) such that \(a_iz\) belongs to both sets \(Q_k^j\) with \(k\neq i\).

By induction \(O_i^j\subseteq\overline{V_i}\). Indeed suppose that this holds for \(j\), and let \(k\neq i\). For \(y\in a_iO_i^{j+1}\) the point \(a_k^{-1}y\) lies in the closure of one of the sets \(V_0,V_1,V_2,V_3\) other than \(V_k\). So it does not lie in \(V_k\). Therefore on the open set \(a_iO_i^{j+1}\) only the image \(a_iV_i\) of row A has points. By density this set lies in the closure of \(a_iV_i\). It follows that the open sets \(X,O_1^j,O_2^j,O_3^j\) are disjoint.

*Volumes.* Write \(o_i^j=\mu(O_i^j)\). The maps \(a_k\) preserve \(S\) and the volume. So
\[
 \mu(Q_k^j)=\mu(X)+\sum_{i\neq k}o_i^j,\qquad
 \mu(Q_k^j\cap Q_l^j)=o_i^{j+1}\quad\text{for }\{i,k,l\}=\{1,2,3\}.
\]
Let \(E_k^j\) be the set of targets for which the label \(k\) is excluded, but not the other two. More precisely we remove from \(Q_k^j\) the closures of the other two sets, so that \(E_k^j\) is open. This makes no difference for the volume, because all these sets are bounded by finitely many pieces of spheres. So
\[
 \mu(E_k^j)\geq\mu(X)+\sum_{i\neq k}\bigl(o_i^j-o_i^{j+1}\bigr).
\]
A target in \(E_k^j\) has only its other two labels \(l,l'\). So we can apply Lemma 2 to \(S\) with the edges from \(z\) to \(R^{-1}z\) for \(z\in D\), with loops at the points of \(X\), and for \(k=1,2,3\) with the edges between \(a_l^{-1}y\) and \(a_{l'}^{-1}y\) for \(y\in E_k^j\). The marks are the open representatives restricted to the corresponding ends in \(S\), in particular for the last three kinds of edges to the inverse images of \(E_k^j\). They are disjoint, since the sets \(E_1^j,E_2^j,E_3^j\) are disjoint. This gives
\[
 \mu(D)+\mu(X)+\sum_{k=1}^3\mu(E_k^j)\leq\mu(S),
\]
and hence
\[
 \mu(D)+4\mu(X)-\mu(S)\leq2\sum_{i=1}^3\bigl(o_i^{j+1}-o_i^j\bigr).
\]
Add these inequalities for \(j=0,\ldots,q-1\). The left side is multiplied by \(q\), and the right side becomes \(2\sum_io_i^q\leq2\mu(S)\). For \(q\to\infty\) we get (68). \(\square\)

## 10. Counting edges in three dimensions

### 10.1. The equation of an edge

In dimension three we will use three pieces in every row. Each row has type C, with the identity and two motions that move the center. So this time all motions of the list may have translation parts, and we need an edge count for them.

**Lemma 13 (the edge count in three dimensions).** Let finitely many motions \(x\mapsto\rho x+v\) of \(\mathbb R^3\) with \(\rho\in SO(3)\) be given, and let \(M\geq1\) be an integer. There are rational motions \(s_1,\ldots,s_d\) arbitrarily close to them with the following property. Let \(Y\subset\mathbb R^3\) be finite, and draw an edge from \(x\) to \(s_ix\) for every \(i\) and every \(x\in Y\) with \(s_ix\in Y\). Then there are at most \(\bigl(1+\frac1M\bigr)|Y|\) edges. This remains true if the translation parts of all motions are multiplied by the same nonzero number.

The last statement is clear, since such a scaling is conjugation by a dilation. For the proof of the first one we give each edge two weights, one at each end. The two weights of an edge will add up to at least \(2(p-1)\) for a large prime \(p\), and the weights at a point will add up to at most \(2p\).

Let \(p\equiv1\pmod4\) be a prime with \(p>M\) and \(p\geq2d\). We use the notation of §8.2. So we extend the \(p\)-adic valuation to \(\mathbb R\), and we reduce integral quaternions to matrices over the residue field \(\mathbb K\supseteq\mathbb F_p\). We regard \(\mathbb R^3\) as the space of imaginary quaternions. Their reductions are matrices of trace zero.

The letters are the motions of the list and their inverses. Choose different numbers \(\rho_s\in\mathbb F_p\) for the \(2d\) letters \(s\). For a number \(\rho\) put
\[
 K(\rho)=\begin{pmatrix}\frac12&0\\\rho&-\frac12\end{pmatrix},\qquad\text{so that}\qquad
 K(\rho)\,l(\rho)=\tfrac12\,l(\rho),\quad\lambda(\rho)\,K(\rho)=-\tfrac12\,\lambda(\rho).
\]
Every rotation of \(\mathbb R^3\) has the form \(x\mapsto qxq^{-1}\) with a quaternion \(q\neq0\). For each motion \(g\) of the list choose rational quaternions \(q,c,c'\), integral at \(p\), where \(c\) and \(c'\) are imaginary, with the reductions
\[
 \bar q=l(\rho_{g^{-1}})\lambda(\rho_g),\qquad\bar c=K(\rho_{g^{-1}}),\qquad\overline{c'}=K(\rho_g).
\]
By (40) we can take \(q\) as close as we like to a quaternion for the given rotation. For \(c\) and \(c'\) we need the same approximation within the imaginary quaternions. Each \(K(\rho)\) has trace zero. By §8.2 the trace is twice the residue of the real coordinate, so that residue is zero since \(p\) is odd. We therefore set both real coordinates equal to zero and approximate the three imaginary coordinates as in (40). This puts \(c\) arbitrarily close to the given translation vector and \(c'\) arbitrarily close to zero. Then the rational motion
\[
 g(x)=q(x-c')q^{-1}+c
\]
is close to the given one.

(69) *For every letter \(s\) there are quaternions \(q_s\) and \(B_s\), integral at \(p\), such that*
\[
 (sx)\,q_s=q_s\,x+B_s\quad\text{for all }x\in\mathbb R^3,\qquad
 \overline{B_s}=\overline{q_s}=\pm\,l(\rho_{s^{-1}})\lambda(\rho_s).
\]

For \(s=g\) take \(q_s=q\) and \(B_s=cq-qc'\). For \(s=g^{-1}\) take the conjugate \(q_s=q^*\) and \(B_s=c'q^*-q^*c\). Its reduction is the adjugate matrix \(-l(\rho_g)\lambda(\rho_{g^{-1}})\). The formulas for \(K\) give \(\overline{B_s}=\overline{q_s}\) in both cases.

### 10.2. Two weights for every edge

For a point \(x\) let \(|x|_p\) be the largest of the values \(|z|_p\) of its coordinates \(z\). So \(x\) is integral at \(p\) exactly if \(|x|_p\leq1\).

Let \(s\) be a letter and \(y=sx\). We define the weight \(w(x,s)\).

*Case 1: \(|x|_p\leq1\) and \(|y|_p\leq1\).* Put \(\rho=\rho_s\) and \(\rho'=\rho_{s^{-1}}\). The reduction of (69) is
\[
 \bar y\,l(\rho')\lambda(\rho)=l(\rho')\lambda(\rho)\,(\bar x+1).
\]
So \(\lambda(\rho)\bar x=\varepsilon\,\lambda(\rho)\) for a number \(\varepsilon\in\mathbb K\), and \(\bar y\,l(\rho')=(\varepsilon+1)\,l(\rho')\). Since \(\bar y\) has trace zero and \(\lambda(\rho')\,l(\rho')=0\), it follows that \(\lambda(\rho')\bar y=-(\varepsilon+1)\lambda(\rho')\). Write \(\varepsilon(x,s)=\varepsilon\). Then
\[
 \varepsilon(x,s)+\varepsilon(y,s^{-1})=-1. \tag{70}
\]
If \(\varepsilon(x,s)\) belongs to \(\mathbb F_p\) and is represented by \(j\in\{0,1,\ldots,p-1\}\), put \(w(x,s)=2j\). Otherwise put \(w(x,s)=p\).

*Case 2: \(|x|_p>1\) or \(|y|_p>1\).* Let \(w(x,s)\) be \(2p\), \(p\) or \(0\) according as \(|x|_p\) is greater than, equal to or less than \(|y|_p\).

(71) *We always have \(w(x,s)+w(y,s^{-1})\geq2(p-1)\).*

In case 2 the sum is \(2p\). In case 1 it is \(2p\) if \(\varepsilon(x,s)\) does not belong to \(\mathbb F_p\). Otherwise (70) shows that \(\varepsilon(y,s^{-1})\) is represented by \(p-1-j\), and the sum is \(2(p-1)\).

(72) *For every point \(x\) the sum of the weights \(w(x,s)\) over all letters \(s\) is at most \(2p\).*

First let \(|x|_p\leq1\). A letter with positive weight belongs to case 1, and \(\varepsilon(x,s)\neq0\). So \(\lambda(\rho_s)\) is an eigenvector of \(\bar x\), acting on rows, with a nonzero eigenvalue. The matrix \(\bar x\) has trace zero. So its nonzero eigenvalues are \(\varepsilon\) and \(-\varepsilon\), and each of them has only one line of eigenvectors. Since the rows \(\lambda(\rho_s)\) are pairwise independent, at most two letters have a positive weight. If there are two, their weights add up to \(2p\).

Now let \(|x|_p>1\), and let \(s\) be a letter with positive weight. Then \(|x|_p\geq|sx|_p\). Let \(\mu\) be the inverse of a coordinate of \(x\) with the largest value \(|z|_p\). Multiply (69) by \(\mu\) and reduce. With \(X=\overline{\mu x}\neq0\) and \(Z=\overline{\mu\,sx}\) we get
\[
 Z\,l(\rho')\lambda(\rho)=l(\rho')\lambda(\rho)\,X .
\]
So \(\lambda(\rho_s)\) is an eigenvector of \(X\). If \(|x|_p>|sx|_p\), then \(Z=0\) and the eigenvalue is zero. In this case \(X\) is a nonzero nilpotent matrix and has only one line of eigenvectors. So only this one letter has a positive weight. Otherwise all positive weights are equal to \(p\), and there are at most two of them, because \(X\) is not a scalar matrix. This proves (72).

An edge from \(x\) to \(s_ix\) has the two ends \((x,s_i)\) and \((s_ix,s_i^{-1})\), and different edges have different ends. So if \(e\) is the number of edges in the lemma, then (71) and (72) give
\[
 2(p-1)\,e\leq\sum_{x\in Y}\sum_sw(x,s)\leq2p\,|Y| .
\]
Hence \(e\leq\bigl(1+\frac1{p-1}\bigr)|Y|\leq\bigl(1+\frac1M\bigr)|Y|\). \(\square\)

## 11. Three pieces in every row in dimension three

### 11.1. Translations shrink as angles grow

**The rows.** Fix \(m\geq2\). Row \(i\), \(1\leq i\leq m\), has the identity and two further motions
\[
 g_{i,+}(x)=U_ix+t\lambda_i(e_i+\delta d_i),\qquad
 g_{i,-}(x)=V_ix+t\lambda_i(-e_i+\delta d_i),\qquad
 \lambda_i=\delta^{3(i-1)}.
\]
Here \(U_i,V_i\in SO(3)\) and \(e_i,d_i\in\mathbb R^3\), and we always assume \(0<\delta<1\) and \(0<t<\delta^2\). We call all this together the data, and as in §9.1 the data are rational if all these motions are. The ball has the center zero and the radius \(r\), and it may be open or closed. This time the center needs no separate treatment.

As in §9.1 we join a source to a target of row \(i\) if one of the three motions of the row takes it there. Every target has the identity label. We think of the rows as colors.

* If only the identity is available at the target \((y,i)\), there is a **mark of color \(i\)** at \(y\).
* If exactly one further label is available at \((y,i)\), then an **edge of color \(i\)** leads from \(y\) to the point \(g_{i,+}^{-1}y\) or \(g_{i,-}^{-1}y\) that belongs to the ball.

These edges form the graph \(J\). At most one edge of color \(i\) starts at a given point, and none starts at a mark of color \(i\). Two edges of the same color that end at the same point have different labels. In a walk no forward step of color \(i\) comes directly after a backward step of color \(i\), since this would use the same edge.

Increasing \(i\) makes the translations much smaller. So if a walk passes to a later row, this happens extremely close to the sphere as measured in the earlier rows. At the same time we let the angles of rotation increase with \(i\). Then an excursion through earlier rows changes the angular position only slightly in comparison with a single step in a later row.

**Reference data.** Write \(H_a\) for the rotation through \(a\) in the first two coordinates, and put
\[
 D_0=0,\qquad D_p=3D_{p-1}+64\quad(1\leq p\leq m),\qquad W=D_m+1,\qquad\phi_i=\frac{2\pi(i-1)}m .
\]
Choose angles \(\gamma_1,\ldots,\gamma_m>0\) with
\[
 (2W+4)\gamma_i<\gamma_p\quad(i<p),\qquad(2W+4)\gamma_i<\frac{2\pi}m\quad(1\leq i\leq m). \tag{73}
\]
For example we can take \(\gamma_i=(2W+5)^{i-m-1}\cdot2\pi/m\). The reference data are
\[
 U_i=H_{2\gamma_i},\quad V_i=H_{\gamma_i},\qquad
 e_i=(\cos\phi_i,\sin\phi_i,1),\quad d_i=(-\sin\phi_i,\cos\phi_i,0).
\]

**Lemma 14 (separation of forced choices).** Fix \(r>0\). For rotations \(U_i,V_i\) and vectors \(e_i,d_i\) sufficiently close to their reference values, all sufficiently small \(\delta>0\) and every \(0<t<\delta^2\), the following holds for both the open and the closed ball of radius \(r\).

1. Every walk in \(J\) has at most \(D_m\) edges.
2. No source carries two marks, and no walk in \(J\) with at least one edge leads from a mark to a mark.

For rational data the same holds for the rational part of the open ball, since then all inverse images of a rational point are rational.

If this fails, then there is a sequence of data tending to the reference data, with \(\delta\to0\), and for each of them a walk with \(W\) edges, or a walk with at most \(D_m\) edges between two marks, or two marks at one source. We may assume that the number and kinds of the steps are always the same and that the points converge. We will show that such a limit does not exist.

### 11.2. The phase of a point

*The depth.* The depth in row \(i\) is \(h_i(x)=(r^2-\|x\|^2)/2t\lambda_i\). The computations of §9.2 apply with \(t\lambda_i\) in place of \(t\). At a mark \(x\) of color \(i\) we have
\[
 h_i(x)+|x\cdot e_i|+\delta\,x\cdot d_i\leq O(t\lambda_i).
\]
For an edge of color \(i\) from \(y\) to \(z\) put \(\sigma=1\) if its label is \(g_{i,+}\) and \(\sigma=-1\) otherwise. Then
\[
 h_i(z)=h_i(y)+\sigma\,y\cdot e_i+\delta\,y\cdot d_i+O(t\lambda_i),\qquad
 h_i(y)-\sigma\,y\cdot e_i+\delta\,y\cdot d_i\leq O(t\lambda_i).
\]
So \(h_i\) is bounded at marks and at ends of edges of color \(i\), and all limits lie on the sphere of radius \(r\). We say that a point is **shallow below** \(p\) if \(h_i(x)=O(\delta^3)\) for all \(i<p\).

(74) *An end of an edge of color \(j\) and a mark of color \(j\) are shallow below \(j\).*

Indeed \(h_i=\delta^{3(j-i)}h_j\).

*The phase.* For a point \(X=(\xi_0,\xi_1,\xi_2)\) of the sphere put
\[
 f_X(a)=X\cdot(\cos a,\sin a,1)=\xi_0\cos a+\xi_1\sin a+\xi_2 .
\]
At the reference data \(X\cdot e_i=f_X(\phi_i)\) and \(X\cdot d_i=f_X'(\phi_i)\). The function \(f_X\) is a shifted cosine plus a constant, and it is not identically zero. So two zeros that are different modulo \(2\pi\) have opposite nonzero derivatives. Hence \(f_X\) has at most one zero modulo \(2\pi\) with a nonpositive derivative. If it exists we call it the **phase** \(\psi(X)\) of \(X\). Since \(f_{H_{-b}X}(a)=f_X(a+b)\), it satisfies
\[
 \psi(H_{-b}X)=\psi(X)-b\pmod{2\pi}. \tag{75}
\]

The limits of the points of our walk have the following properties. As in §9.2 capital letters denote limits.

(76) *A mark \(x\) of color \(i\) has the phase \(\psi(X)=\phi_i\).*

(77) *For an edge of color \(i\) from \(y\) to \(z\) with the label \(g_{i,+}\) we have \(Z=H_{-2\gamma_i}Y\) and \(f_Y(\phi_i)\geq0\). If the label is \(g_{i,-}\), then \(Z=H_{-\gamma_i}Y\) and \(f_Y(\phi_i)\leq0\).*

(78) *Let edges of color \(i\) lead from \(x_0\) to \(x_1\), from \(x_1\) to \(x_2\), and so on up to \(x_k\). Then \(|f_{X_j}(\phi_i)|\geq\sum_{q<j}|f_{X_q}(\phi_i)|\) for all \(j<k\).*

(79) *If an edge of color \(i\) leads from \(y\) to \(z\) and \(z\) is shallow below \(i+1\), then \(\psi(Y)=\phi_i\).*

(80) *No edge of color \(i\) leads to a mark of color \(i\).*

(81) *If two edges of color \(i\) end at the same point \(z\), then \(\psi(Z)\) exists and lies between \(\phi_i-2\gamma_i\) and \(\phi_i-\gamma_i\).*

The first four statements are proved exactly as (53), (55), (56) and (57). For (80) suppose that an edge of color \(i\) leads from \(y\) to a mark \(x\) of color \(i\), and let \(X=H_{-b}Y\) with \(b\in\{\gamma_i,2\gamma_i\}\). As in (58) we get
\[
 f_Y(\phi_i)=0,\qquad f_Y(\phi_i+b)=0,\qquad f_Y'(\phi_i+b)\leq0,\qquad2f_Y'(\phi_i)\leq-f_Y'(\phi_i+b).
\]
But \(0<b<2\pi\), so the two derivatives are \(c\) and \(-c\) for some \(c>0\). This contradicts the last inequality. In (81) the two edges have different labels. By (77) they start at points with the limits \(H_{2\gamma_i}Z\) and \(H_{\gamma_i}Z\), and
\[
 f_Z(\phi_i-2\gamma_i)\geq0\geq f_Z(\phi_i-\gamma_i).
\]
If the first value is zero with a nonpositive derivative, we are done. Otherwise \(f_Z\) is positive somewhere in the interval, and the next zero has a nonpositive derivative.

### 11.3. A single color cannot persist

(82) *In the limit there are no \(17\) successive forward steps of the same color \(i\).*

Suppose that there are, and let \(X\) be the limit of the first point. The \(j\)-th step starts at a point with the limit \(H_{-\gamma_i\sigma_j}X\), where \(0=\sigma_0<\sigma_1<\cdots<\sigma_{16}\) are integers with differences \(\sigma_{j+1}-\sigma_j\in\{1,2\}\). Put \(a_j=\phi_i+\gamma_i\sigma_j\). By (78) \(|f_X(a_j)|\geq\sum_{q<j}|f_X(a_q)|\) for \(j\leq16\). With \(\Sigma=|f_X(a_0)|+|f_X(a_1)|+|f_X(a_2)|\) it follows by induction that \(|f_X(a_j)|\geq2^{j-3}\Sigma\) for \(j\geq3\). On the other hand the function \(f_X\) is a combination of \(1,\cos,\sin\). So it can be interpolated at the three times \(a_0,a_1,a_2\) by
\[
 f_X(a)=\sum_{j\leq2}f_X(a_j)\prod_{k\leq2,\,k\neq j}\frac{\sin\frac{a-a_k}2}{\sin\frac{a_j-a_k}2} .
\]
Since \(f_X\neq0\), we have \(\Sigma>0\). For \(a=a_{16}\) the numerators are at most \(16\gamma_i\) in absolute value, because \(a_{16}-a_k\leq32\gamma_i\). By (73), \(\gamma_i\leq1/2\). The differences \(|a_j-a_k|\) lie between \(\gamma_i\) and \(4\gamma_i\leq2\). Since \(|\sin(s/2)|\geq |s|/4\) for \(|s|\leq3\), each denominator is at least \(\gamma_i/4\) in absolute value. So
\[
 |f_X(a_{16})|\leq64^2\,\Sigma=2^{12}\,\Sigma<2^{13}\,\Sigma ,
\]
a contradiction.

A **run** in a walk is a nonempty sequence of successive steps of one color. In a run no forward step comes after a backward one, and its backward steps, read backwards, are successive forward steps. So by (82) it has at most \(2\cdot16=32\) steps.

### 11.4. How a change of color restricts a walk

Let \(x_0,\ldots,x_l\) be the points of the walk, with \(l\leq W\), and \(X_0,\ldots,X_l\) their limits. By (77) we can write \(X_k=H_{-A_k}X_0\), where \(A_0=0\) and a step of color \(i\) changes \(A_k\) by \(\gamma_i\) or \(2\gamma_i\), upwards if it is a forward step and downwards if it is a backward step. If one of the points \(X_k\) has a phase, then all of them do by (75), and \(\psi(X_k)=\psi(X_0)-A_k\) modulo \(2\pi\). We say that \(x_k\) is **pinned** at \(\phi_i\) up to \(\eta\) if \(\psi(X_k)\) exists and differs from \(\phi_i\) by at most \(\eta\) modulo \(2\pi\). For a color \(p\) put
\[
 \varepsilon_p=\frac{\gamma_p}{W+2}.
\]
By (73) \(2\gamma_i<\varepsilon_p\) for \(i<p\).

(83) *Let \(x_u\) be pinned at \(\phi_i\) up to \(\eta\) and \(x_v\) at \(\phi_j\) up to \(\eta'\), where \(\eta+\eta'\leq4\gamma_p\). Then \(i=j\) and \(|A_u-A_v|\leq\eta+\eta'\).*

Put \(T=(2\pi/m)/(W+2)\). By (73) every step changes \(A\) by less than \(T\), so \(|A_u-A_v|\leq WT\). Since \(\eta+\eta'\leq4\gamma_p<2T\), the phases \(\phi_i\) and \(\phi_j\) differ modulo \(2\pi\) by less than \((W+2)T=2\pi/m\). Hence \(i=j\). So \(A_u-A_v\) is a number of absolute value at most \(\eta+\eta'\) modulo \(2\pi\), and since \(|A_u-A_v|+\eta+\eta'<2\pi\), this holds without the modulus.

(84) *Let \(x_u\) and \(x_v\), \(u<v\), be shallow below \(p\), and suppose that at least one step between them has a color less than \(p\). Then one of the points \(x_u,\ldots,x_v\) is pinned at \(\phi_i\) up to \(\varepsilon_p\) for some \(i<p\).*

Let \(i\) be the smallest color of a step between \(x_u\) and \(x_v\), and take a maximal run of color \(i\) between them. Each end of this run is \(x_u\) or \(x_v\) or an end of an edge of a larger color. So by (74) it is shallow below \(i+1\). If the last step of the run is a forward step, then the point where this step starts has the phase \(\phi_i\) by (79). If the first step of the run is a backward step, then an edge of color \(i\) leads from the second point of the run to the first one, and by (79) the second point has the phase \(\phi_i\). Otherwise a forward step is followed by a backward step at some place in the run. There two edges of color \(i\) end at the same point, and by (81) this point is pinned at \(\phi_i\) up to \(2\gamma_i<\varepsilon_p\).

(85) *Let \(x_u\) and \(x_v\), \(u<v\), be pinned at \(\phi_i\) and \(\phi_j\) up to \(\varepsilon_p\), where \(i,j\neq p\), and let all steps between them have colors at most \(p\). Then none of these steps has the color \(p\).*

Otherwise choose such a pair with a step of color \(p\) between them and with the smallest possible \(v-u\). First we see that all steps of color \(p\) between \(x_u\) and \(x_v\) go in the same direction. If not, there are two successive ones among them with different directions. If no other step lies between them, then the first one is a forward step and the second one a backward step. So by (81) the point in the middle is pinned at \(\phi_p\) up to \(2\gamma_p\). Now (83) gives \(i=p\), a contradiction. If there are other steps between them, then these have smaller colors, and by (74) and (84) some point \(x_k\) between the two steps is pinned at \(\phi_{i'}\) up to \(\varepsilon_p\) with \(i'<p\). Then \(x_u\) and \(x_k\) form a pair as above with a smaller distance, a contradiction.

So \(A_k\) moves in one direction by at least \(\gamma_p\) with each step of color \(p\), and by at most \(\varepsilon_p\) with each of the other steps. There are at most \(W-1\) of the latter. So
\[
 |A_u-A_v|\geq\gamma_p-(W-1)\varepsilon_p=3\varepsilon_p .
\]
But (83) gives \(|A_u-A_v|\leq2\varepsilon_p\). This contradiction proves (85).

![Three runs of the largest color separated by two blocks with smaller colors. A point in each block is pinned at an earlier phase.](figures/runs.png)
*Figure 5. Why a third run of the largest color \(p\) is impossible. Each of the two blocks in between contains a point whose phase is close to that of an earlier color. If all steps of the middle run go in the same direction, then the phase changes too much between these two points. If the direction changes inside this run, then a point between them is pinned at the phase \(\phi_p\) of the color \(p\) itself up to \(2\gamma_p\).*

*Walks are short.* We show by induction on \(p\) that a part of the walk in which all colors are at most \(p\) has at most \(D_p\) steps. For \(p=0\) there are no steps. For \(p\geq1\) suppose that there are three maximal runs of color \(p\). By (74) and (84) there is a point between the first two runs that is pinned at \(\phi_i\) up to \(\varepsilon_p\) with \(i<p\), and one between the last two runs that is pinned at \(\phi_j\) up to \(\varepsilon_p\) with \(j<p\). The second run lies between these two points. This contradicts (85). So there are at most two maximal runs of color \(p\), each with at most \(32\) steps, and at most three blocks with smaller colors, each with at most \(D_{p-1}\) steps. Together these are at most \(64+3D_{p-1}=D_p\) steps. For \(p=m\) we see that a walk with \(W=D_m+1\) edges is impossible.

*Marks are not connected.* By (76) two marks at the same source have the same phase and so the same color. Now suppose that the walk has \(l\geq1\) steps and leads from a mark of color \(i\) at \(x_0\) to a mark of color \(j\) at \(x_l\). Let \(p\) be the largest color of its steps. We claim that \(i\neq p\). No edge of color \(i\) starts or ends at \(x_0\), by the definition of \(J\) and by (80). So if \(i=p\), then the first step has a color less than \(p\). By (74) both \(x_0\) and the point where the first step of color \(p\) begins are shallow below \(p\). So by (84) a point between them is pinned at \(\phi_{i'}\) up to \(\varepsilon_p\) with \(i'<p\). But \(\psi(X_0)=\phi_p\), and (83) gives \(i'=p\), a contradiction. In the same way \(j\neq p\). Now (85) for the whole walk shows that no step has the color \(p\). This is a contradiction, and Lemma 14 is proved. \(\square\)

### 11.5. Few marks close together

For the criterion of §7.2 we also need that there are few marks close to a given one.

(86) *Let \(F\) be the free group on the \(2m\) letters \(U_i,V_i\). For any finite list of triples of different pairs \((g,i)\) with \(g\in F\) and \(1\leq i\leq m\), there is a dense open set of choices of the \(2m\) rotations and the vectors \(e_1,\ldots,e_m\) for which the three vectors \(ge_i\) of each triple are linearly independent.*

As in the proof of Lemma 11 it is enough to consider one triple and to find values in a commutative ring of characteristic zero for which the determinant is not zero. Again we use \(\mathbb C[X]\) and the matrices \(T_a\) from §8.7, where the rotation belonging to \(q\) is now \(x\mapsto qxq^*/|q|^2\) on the traceless matrices. We choose further numbers \(\rho_1,\ldots,\rho_m\), different from each other and from all numbers \(\rho_s\), and put \(e_i=l(\rho_i)\lambda(\rho_i)\). In the notation of §8.7 the row \(\lambda(\rho_i)\) is \(\hat y\) for the column \(y=l(\rho_i)\). So the image of \(e_i\) under \(g\) is a multiple of \(x\,\hat x\) with \(x=T_g\,l(\rho_i)\). The matrix \(x\,\hat x\) has the entries \(x_1x_2,\,-x_1^2,\,x_2^2,\,-x_1x_2\). So up to the sign the determinant of three such matrices is the Vandermonde product of the three determinants \(\det(x,x')\) of two of the columns. It remains to see that \(\det(x,x')\neq0\) for the columns \(x,x'\) of two different pairs \((g,i)\) and \((g',i')\). A common first letter of \(g\) and \(g'\) contributes a factor \(X\). So we may assume that the first letters are different or that one of the words is empty. At \(X=0\) the column \(T_g\,l(\rho_i)\) is a nonzero multiple of \(l(\rho_{s^{-1}})\) if \(g\) begins with the letter \(s\), and it is \(l(\rho_i)\) if \(g=1\). So the two columns are independent at \(X=0\).

(87) *Let \(G\) be a finite set of reduced words in the letters \(g_{i,\pm}^{\pm1}\). Keep \(d_i\) at their reference values and choose rotations and vectors \(e_i\) arbitrarily close to theirs. We can make this choice so that the following holds for all nearby rotations and vectors \(e_i,d_i\), all sufficiently small \(\delta>0\) and every \(0<t<\delta^2\). In both the open and the closed ball, different words in \(G\) take a marked source \(x\) to different points, and at most two of these points are marked.*

The proof is the same as for the fourth statement of Lemma 12. We may assume that \(G\) contains the inverses of its elements. Choose the rotations and the vectors \(e_i\) by (86) for all triples of different pairs \((g,i)\) in which each \(g\) belongs to \(G\) or is one of the words \((g'^{-1}g'')^k\) with \(g',g''\in G\) and \(k\leq2\). If the claim fails for data tending to these with \(\delta\to0\), then the marks \(x\) have a limit \(X\) on the sphere, and a mark of color \(i\) satisfies \(X\cdot e_i=0\) in the limit. If \(gx=g'x\) for two different words, then \(a=g'^{-1}g\) fixes \(X\), and \(X\) is orthogonal to the three independent vectors \(e_i,ae_i,a^2e_i\). If \(g_1x,g_2x,g_3x\) carry marks of the colors \(i_1,i_2,i_3\) for three different words, then \(X\) is orthogonal to the three independent vectors \(g_j^{-1}e_{i_j}\). In both cases \(X=0\), a contradiction.

### 11.6. Finishing the count

We apply Lemma 9 with \(3m\) labels, with \(W=D_m+1\) and
\[
 N=24(9m^2+1)^W .
\]
Let \(G\) be the set of all reduced words of length at most \(4N\) in the letters \(g_{i,\pm}^{\pm1}\). First choose rotations and vectors \(e_i\) by (87), so close to the reference data that Lemma 14 also applies to all data near them. Then fix \(0<\delta<1\) so small that both conclusions hold for all \(t\in(0,\delta^2)\) and for all rotations and vectors \(e_i,d_i\) in some neighborhood. We can require every vector \(\pm e_i+\delta d_i\) to be nonzero throughout the neighborhood, since its last coordinate tends to \(\pm1\) at the reference data as \(\delta\to0\). Thus both translated motions in each row move the center. For a fixed \(\delta\) the vectors \(e_i,d_i\) depend continuously on the two vectors \(\lambda_i(\pm e_i+\delta d_i)\). So Lemma 13 with \(M=4N+1\), applied to the motions with these translation parts, gives rational motions whose data lie in the neighborhood. Finally multiply all translation parts by a rational number \(t\) with \(0<t<\delta^2\). This does not change the edge count.

Now all assumptions of Lemma 9 are satisfied, for the open and closed real ball and for the rational ball. Every row has the identity label, so a target has degree one, two or three, and one of degree one has itself as its source. Conditions 1 and 2 are Lemma 14. Condition 3 is (87). Three marks do not occur there, so condition 4 is empty. Condition 5 is Lemma 13.

All inverse images are clopen in the rational ball. So the criterion gives a clopen matching there and an unrestricted matching, for the same list, on the real balls. Lemma 3 applies. We get \(3m\) pieces, and by §2.1 every row needs three. Together with §§6.4 and 9.8 this completes the proof of Theorem 1. \(\square\)

## 12. Rational spheres and two bounded sets

### 12.1. What the rotation argument gives by itself

The center caused all the extra work for a ball. On deleting it we can use the same rotations simultaneously at every radius.

**Proposition 15 (three pieces per copy).** Let a group \(\Gamma\) act by homeomorphisms on a nonempty countable regular Hausdorff space \(X\), and let \(m\geq1\). Suppose that elements \(s_{j,r}\in\Gamma\), \(1\leq j\leq m\), \(1\leq r\leq3\), freely generate a free subgroup \(\Phi\) of rank \(3m\), and that for every \(x\in X\) the stabilizer \(\{g\in\Phi:gx=x\}\) is cyclic, possibly trivial. Then there are clopen sets \(P_{j,r}\subseteq X\) with
\[
X=\bigsqcup_{j=1}^m\bigsqcup_{r=1}^3P_{j,r},
\qquad
X=\bigsqcup_{r=1}^3s_{j,r}P_{j,r}\quad(1\leq j\leq m). \tag{88}
\]
Such elements exist for every \(m\) whenever \(\Gamma\) contains a free subgroup of rank two in which every point stabilizer is cyclic, for instance one that acts freely.

**Proof.** Take the points of \(X\) as sources and the pairs \((y,j)\) with \(y\in X\) and \(1\leq j\leq m\) as targets. Join \(x\) to \((s_{j,r}x,j)\) by the label \((j,r)\). We count labels by means of (8) for the group \(\Phi\) acting on \(X\).

Let \(F\) be a finite set of targets and \(N(F)\) the set of its neighbors. Each target has three labels. They give \(3|F|\) different edges from \(x\) to \(s_{j,r}x\) in the graph of §4.3. The ends of these edges are points of \(N(F)\) or coordinates of targets in \(F\). So \(3|F|\leq|N(F)|+|F|\). Similarly, a finite set \(A\) of sources gives \(3m|A|\) edges, and \(3m|A|\leq|A|+|N(A)|\). So in both cases (7) holds with \(\eta=1\). Clopen Hall gives a perfect matching with clopen label pieces, and its source pieces are the required \(P_{j,r}\).

If \(a,b\) freely generate a free subgroup of \(\Gamma\) in which every point stabilizer is cyclic, then \(b^iab^{-i}\), \(1\leq i\leq3m\), freely generate a free subgroup of rank \(3m\), and its point stabilizers are cyclic as subgroups of cyclic groups. \(\square\)

### 12.2. Two motions are not enough on a sphere

For the lower bounds we need the two-motion obstruction of Dougherty and Foreman [DF94, Proposition 5.6, p. 114] in a relative form. We give a direct proof by recurrence, which also allows the first piece to be arbitrary.

**Lemma 16 (two motions do not cover a sphere).** Let \(S\) be a sphere about the origin of \(\mathbb R^n\), and let \(X\subseteq S\). Let \(P_1,P_2,Y\subseteq X\) be disjoint sets such that \(P_2\) and \(Y\) are relatively open in \(X\) and \(Y\) is not empty. If \(g_1,g_2\in O(n)\), then \(g_1P_1\cup g_2P_2\) is not dense in \(S\).

**Proof.** Choose open subsets \(O\) and \(O'\) of \(S\) with \(O\cap X=Y\) and \(O'\cap X=P_2\). They contain no point of \(P_1\), so they are disjoint from \(\overline{P_1}\) as well. Suppose that \(g_1P_1\cup g_2P_2\) is dense. Then \(S=g_1\overline{P_1}\cup g_2\overline{P_2}\). Put \(k=g_2^{-1}g_1\). If \(z\in O\cup O'\), then \(g_1z\) does not belong to \(g_1\overline{P_1}\). So it belongs to \(g_2\overline{P_2}\), and \(kz\in\overline{P_2}\). In particular \(kP_2\subseteq\overline{P_2}\), and hence \(k\overline{P_2}\subseteq\overline{P_2}\).

Let \(z\in Y\). Then all points \(kz,k^2z,k^3z,\ldots\) belong to \(\overline{P_2}\). The open set \(O\) contains \(z\) and no point of \(P_2\), so it contains none of these points. But \(S\) is compact. So for every \(\varepsilon>0\) there are \(i<j\) such that \(k^iz\) and \(k^jz\) have a distance less than \(\varepsilon\), and \(z\) and \(k^{j-i}z\) have the same distance. This is a contradiction. \(\square\)

### 12.3. Both minima on the same sphere

**Theorem 17 (rational spheres).** Let \(n\geq3\), let \(q\) be a positive rational number, and let \(S_q\) be the sphere of radius \(\sqrt q\) centered at the origin of \(\mathbb R^n\). Suppose that \(X=S_q\cap\mathbb Q^n\) is nonempty, give it the topology inherited from the sphere, and let \(m\geq2\).

(a) There are rotations \(s_{j,r}\in SO_n(\mathbb Q)\), \(1\leq j\leq m\), \(1\leq r\leq3\), which depend only on \(n\) and \(m\) and not on \(q\), and clopen sets \(P_{j,r}\subseteq X\) satisfying (88).

(b) Suppose that \(P_{j,r}\subseteq X\), \(1\leq j\leq m\), \(1\leq r\leq k_j\), are pairwise disjoint nonempty relatively open sets, not assumed to cover \(X\), and that rotations \(g_{j,r}\in SO(n)\) satisfy \(X=\bigsqcup_{r=1}^{k_j}g_{j,r}P_{j,r}\) for every \(j\). Then \(k_j\geq3\) for every \(j\).

(c) In (a) the rotations can be chosen in such a way that only \(m+2\) of them are different. Whenever \(X\) is cut into finitely many relatively open sets that rotations rearrange into \(m\) copies of \(X\), at least \(m+2\) different rotations are used.

Hence \(3m\) is the least number of relatively open pieces of \(X\) that can be rearranged by rotations into \(m\) copies of it, \(m+2\) is the least number of different rotations, and one decomposition attains both.

**Proof.** (a) Lemma 6(i) gives a free subgroup of rank two in \(SO_n(\mathbb Q)\) that has cyclic stabilizers at all points of \(\mathbb Q^n\setminus\{0\}\). Proposition 15 supplies a decomposition of this entire countable metrizable space. Restrict both partition identities to \(X\). Every rotation preserves the radius, so the identities still hold and the pieces are clopen in \(X\).

(b) First we note that \(X\) is dense in \(S_q\).

(89) *Let \(x,y\in\mathbb R^n\) be nonzero points of the same norm, and let \(\varepsilon>0\). There is a rational vector \(u\neq0\) such that the reflection in the hyperplane orthogonal to \(u\) takes \(x\) to a point at distance less than \(\varepsilon\) from \(y\).* The reflection takes \(x\) to
\[
 x-2\,\frac{x\cdot u}{u\cdot u}\,u ,
\]
and this depends continuously on \(u\neq0\). If \(x\neq y\), then we get \(y\) for \(u=x-y\). If \(x=y\), then we get \(y\) for every nonzero \(u\) orthogonal to \(x\). So we can take a rational vector close to \(u\).

Such a reflection maps rational points to rational points. So the images of one point of \(X\) are dense in \(S_q\).

Now suppose that \(k_j\leq2\) for some \(j\). Let \(P_1,P_2\) be the pieces of this copy, where \(P_2=\varnothing\) if \(k_j=1\), and let \(Y\) be the union of the pieces of the other copies. It is relatively open, and it is not empty because \(m\geq2\) and \(X\neq\varnothing\). The images of \(P_1\) and \(P_2\) cover the dense set \(X\). This contradicts Lemma 16.

(c) As at the end of the proof of Proposition 15 there are rotations \(a,b,d_1,\ldots,d_m\in SO_n(\mathbb Q)\) that freely generate a free group in which the stabilizer of every point of \(X\) is cyclic. For copy \(j\) we use the three rotations \(a,b,d_j\). So we join \(x\) to \((ax,j)\), \((bx,j)\) and \((d_jx,j)\). A finite set \(A\) of sources has at least \(m|A|\geq2|A|\) neighbors, namely the pairs \((ax,j)\).

Let \(F\) be a finite set of targets, let \(E\) be the set of their coordinates, and let \(N\) be the set of their neighbors. In the graph of §4.3 for the \(m+2\) free generators take the edges with the labels \(a\) and \(b\) that lead to the points of \(E\), and for every target \((y,j)\in F\) the edge with the label \(d_j\) that leads to \(y\). These are \(2|E|+|F|\) edges, and all of them start at points of \(N\). By (8) \(2|E|+|F|\leq|N|+|E|\). Since \(|F|\leq m|E|\), we get
\[
|N|\geq|F|+|E|\geq\Bigl(1+\frac1m\Bigr)|F|.
\]
So (7) holds with \(\eta=1/m\), and clopen Hall gives a decomposition with three pieces for every copy and the \(m+2\) rotations \(a,b,d_1,\ldots,d_m\). By (b) none of the \(3m\) pieces is empty, so all \(m+2\) rotations are used. Like the rotations in (a) they depend only on \(n\) and \(m\).

Conversely, suppose that \(X\) is cut into finitely many nonempty relatively open sets that rotations rearrange into \(m\) copies of \(X\). Let \(\mathcal R\) be the set of the rotations used, and for \(g\in\mathcal R\) let \(M_g\) be the union of all pieces that are moved by \(g\).

(90) *Every point \(y\in X\) belongs to exactly \(m\) of the sets \(gM_g\), \(g\in\mathcal R\).* Indeed for every \(j\) exactly one piece of copy \(j\) is moved onto a set that contains \(y\). Different \(j\) give different rotations \(g\), because the pieces moved by the same \(g\) are disjoint.

In particular \(|\mathcal R|\geq m\geq2\). Suppose that \(|\mathcal R|\leq m+1\). Then every \(y\in X\) lies outside at most one of the sets \(gM_g\). Let \(g\) and \(g'\) be two different rotations in \(\mathcal R\). Then \(gM_g\cup g'M_{g'}\) contains the dense set \(X\). By Lemma 16 there is no third rotation, because its set \(M_{g''}\) could take the place of \(Y\). So \(|\mathcal R|=m=2\), and by (90) already \(gM_g\) contains \(X\). This contradicts Lemma 16 again, now with \(P_1=\varnothing\), \(P_2=M_g\) and \(Y=M_{g'}\). Hence \(|\mathcal R|\geq m+2\). \(\square\)

**From the rational points to the whole sphere.** Let \(P_{j,r}\) be as in Theorem 17(a), and let \(W_{j,r}\) be the interior of the closure of \(P_{j,r}\) in \(S_q\). Since \(P_{j,r}\) is clopen in the dense set \(X\), we have \(W_{j,r}\cap X=P_{j,r}\). The \(3m\) sets \(W_{j,r}\) are therefore pairwise disjoint and open, and their union contains \(X\) and is dense. For each \(j\), the three sets \(s_{j,r}W_{j,r}\) are likewise pairwise disjoint with dense union. This is a generic open decomposition of the sphere of the type constructed in [DF94], here with explicit rational rotations.

For comparison, the unrestricted minimum on the real two-sphere is \(2m\) [Ric01, Theorem 3]. For two copies of a rational sphere, Satô gave six regular open source sets and two triples of images [Sat02, Example 3, p. 391]. His unions are joins in the algebra of regular open sets. This implies density of the ordinary unions. It does not establish pointwise coverage. Theorem 17 covers every rational point on both sides for every \(m\), with \(3m\) pieces and \(m+2\) distinct rotations.

There is also an exact conclusion for the real sphere and pieces with the property of Baire, with the same \(m+2\) rotations. The count in (c) holds on the real sphere too, because Lemma 6(i) speaks about all nonzero real vectors. So ordinary Hall gives a decomposition of the real sphere, and the proof of Lemma 3 in the sphere with its relative topology gives pieces with the property of Baire. The lower bounds hold as well. As in §2.1 we replace the pieces by disjoint relatively open sets that differ from them by meager sets. Outside a meager set a point lies in the image of a piece exactly when it lies in the image of the open set that replaces it. So the points that lie in an image for every copy form a dense set. The arguments for (b) and (c) need no more than this, because they compare the images only with a dense set. In place of (90) every point of the dense set belongs to at least \(m\) of the sets \(gM_g\). So both minima are attained in the Baire problem on this sphere as well. Scaling handles every positive real radius.

### 12.4. Comparing two clopen sets

Two sets are **equidecomposable** if finitely many pieces partition the first and their indicated images partition the second. In this section a rational ball is a set \(\{x\in\mathbb Q^n:\|x-c\|<r\}\) with a rational center \(c\) and any radius \(r>0\).

Banach and Tarski proved that two bounded subsets of \(\mathbb R^n\), \(n\geq3\), with nonempty interiors are always equidecomposable with arbitrary pieces [BT24, p. 244 and Theorem 24, p. 263]. Dougherty and Foreman showed that the pieces can have the property of Baire if the two sets have it [DF94, Corollary 2.7]. For two nonempty bounded open sets they found finitely many disjoint open subsets of the first set that isometries carry to disjoint open subsets of the second, with a dense union on both sides [DF94, Corollary 2.8]. Proposition 18 is an exact version for clopen subsets of \(\mathbb Q^n\). It covers every point and bounds the number of pieces.

Richter gave a linear bound for unrestricted pieces in real three-space [Ric01, Theorem 4, pp. 70–71]. For two bounded sets with nonempty interiors, take a closed ball of positive radius inside each. If \(M\) translates of the second ball cover the first set and \(M'\) translates of the first ball cover the second set, his bound is \(3(M+M')-2\). Here the pieces must be clopen and the motions rational.

**Proposition 18 (a linear bound).** Let \(n\geq3\), and let \(P\) and \(Q\) be nonempty bounded clopen subsets of \(\mathbb Q^n\). Suppose that \(P\) is covered by \(M\) images of a rational ball \(\beta\subseteq Q\) under motions in \(G_n\), and that \(Q\) is covered by \(M'\) images of a rational ball \(\beta'\subseteq P\). Then \(P\) and \(Q\) are equidecomposable under \(G_n\) with at most \(4(M+M')\) clopen pieces.

**Proof.** First we join \(P\) to \(Q\) by \(4M\) motions. Let \(c\) and \(r\) be the center and the radius of \(\beta\), and let \(h_1,\ldots,h_M\) be the covering motions. Take the point \(z_0\) and the rotations \(a_{j,i}\), \(1\leq j\leq M\), \(1\leq i\leq3\), of §5.3 for \(M+1\) in place of \(m\). Choose different rational numbers \(\mu_1,\ldots,\mu_M>0\) with \(\|\mu_jz_0\|<r\), and let \(A\) be the set of the points \(\mu_jz_0\). They have different norms, and by (12) no element of \(\Lambda\) except \(1\) fixes one of them. So \(A\) satisfies the assumption of Lemma 7(b). We use the motions
\[
 x\mapsto c+a_{j,i}^{-1}(h_j^{-1}x-c)\quad(i=1,2,3),\qquad x\mapsto h_j^{-1}x+\mu_jz_0 ,
\]
and we join \(x\in P\) to all those of its \(4M\) images that belong to \(Q\).

(91) *Every finite set \(F\subseteq P\) has at least \((1+\eta)|F|\) neighbors in \(Q\), where \(\eta=\min\{\frac13,\frac1M\}\).*

For every \(x\in F\) choose \(j=j(x)\) with \(h_j^{-1}x\in\beta\), and put \(y(x)=h_j^{-1}x-c\). So \(\|y(x)\|<r\), and \(x\) is determined by \(y(x)\) and \(j(x)\). Let \(F_1\) be the set of all \(x\in F\) with \(y(x)\neq0\), and let \(F_0\) be the rest.

A point \(x\in F_1\) has the neighbors \(c+a_{j,i}^{-1}y(x)\), \(i=1,2,3\). They belong to \(\beta\subseteq Q\). Let \(Y\) be the set of all points \(a_{j,i}^{-1}y(x)\) with \(x\in F_1\) that do not lie in \(A\), and let \(p\) be the number of points \(x\in F_1\) that have one of their three points in \(A\). By Lemma 7(b) each of them has two points in \(Y\), and these are \(2p\) different points. So \(2p\leq|Y|\). By Lemma 7(a) \(3|F_1|-p\leq|F_1|+|Y|\). Twice the second inequality plus the first one gives \(4|F_1|\leq3|Y|\).

A point \(x\in F_0\) is determined by \(j(x)\). So \(|F_0|\leq M\). It has the neighbors \(c\) and \(c+\mu_{j(x)}z_0\). If \(F_0\) is not empty, these are \(|F_0|+1\geq(1+\frac1M)|F_0|\) further neighbors, since \(Y\) contains neither \(0\) nor points of \(A\). This proves (91).

In the same way \(4M'\) motions from \(Q\) to \(P\) give enough neighbors in \(P\) for every finite subset of \(Q\). Join \(P\) to \(Q\) by the \(4M\) motions and by the inverses of these \(4M'\) motions. This graph satisfies (7), and all domains are clopen. Clopen Hall gives a perfect matching, and its label pieces are the pieces we want. \(\square\)

Every nonempty bounded clopen pair in \(\mathbb Q^n\) admits such covers. Each member contains a rational ball. Rational translates of the corresponding open real ball cover the compact real closure of the other member, so take a finite subcover and restrict to rational points.

Let \(n\geq3\) and consider two clopen rational balls of radii \(R\geq r\). An equidecomposition by \(k\) clopen pieces under \(G_n\) gives a cover of the larger by \(k\) images of the smaller, using inverse motions if necessary. Take closures and compare volumes to obtain \(k\ge(R/r)^n\). For \(0<r'<r\) choose a maximal \(r'\)-separated family in the closed real ball of radius \(R\). The disjoint open balls of radius \(r'/2\) fit in a ball of radius \(R+r'/2\), so there are at most \((1+2R/r')^n\) centers and a greedy choice stops. Their radius-\(r'\) neighborhoods cover. Move centers by less than \(r-r'\) to rational points. By taking \(r'\) close enough to \(r\), integrality gives \(M\le (1+2R/r)^n\). Indeed for sufficiently close \(r'\) the upper bound is less than the next integer above \((1+2R/r)^n\). The reverse cover has \(M'=1\). Thus the minimum is at most \(4\cdot3^n(R/r)^n+4\).

**On rational spheres.** Any two nonempty clopen subsets \(P,Q\) of \(X\) in Theorem 17 are likewise equidecomposable by rational rotations. We first show that \(X\) is covered by finitely many images of \(Q\) under rational rotations. Let \(O\) be an open subset of \(S_q\) with \(O\cap X=Q\). By (89) two rational reflections, one after the other, take any given point of \(S_q\) into \(O\), where the first one is arbitrary. Their product is a rational rotation. So the inverse images of \(O\) under rational rotations cover \(S_q\), and finitely many of them suffice. Let \(X=h_1Q\cup\cdots\cup h_MQ\).

Choose rotations \(g_1,\ldots,g_{M+2}\in SO_n(\mathbb Q)\) that freely generate a free group with cyclic stabilizers on \(X\). Join \(x\in P\) to all those points \(h_j^{-1}g_ix\) that belong to \(Q\). For a finite set \(F\subseteq P\) let \(N_0\) be the union of the sets \(g_iF\). By (8) \((M+2)|F|\leq|F\cup N_0|\), and so \(|N_0|\geq(M+1)|F|\). Every point of \(N_0\) belongs to one of the sets \(h_jQ\), and then \(h_j^{-1}\) takes it to a neighbor of \(F\). So \(|N_0|\leq M|N(F)|\), and \(|N(F)|\geq(1+\frac1M)|F|\). For the other direction exchange \(P\) and \(Q\). Clopen Hall finishes the construction.

## 13. What makes a two-piece row possible?

### 13.1. Covering by translates of a gap

The ball required partial maps. Now let every motion act on the whole space. In this setting a two-piece row leaves its unused sources in a particularly rigid arrangement.

Let a group \(\Gamma\) act by homeomorphisms on a nonempty countable topological space \(X\). For \(m\geq2\) let \(p_m\) be the least number of nonempty pieces in a decomposition (1) of \(X\) into \(m\) copies with clopen pieces, using any finite list of motions from \(\Gamma\). If there is no such decomposition, put \(p_m=\infty\). A copy receiving just one piece would require the whole source since the motion is a bijection. Thus every copy needs at least two nonempty pieces, so \(p_m\geq2m\).

Let \(\gamma\in\Gamma\), and let \(U\subseteq X\) be a clopen set with \(U\subseteq\gamma U\). Then we call \(W=\gamma U\setminus U\) a **gap** of \(\gamma\). The sets \(\gamma^iW=\gamma^{i+1}U\setminus\gamma^iU\), \(i\in\mathbb Z\), are pairwise disjoint. Gaps are what is left by a copy that is made from two pieces. For if \(P\) and \(P'\) are disjoint clopen sets with \(X=P\sqcup\gamma P'\), then \(P'\subseteq X\setminus P=\gamma P'\), and \(X\setminus(P\cup P')=\gamma P'\setminus P'\) is a gap of \(\gamma\). Let \(c\) be the least number of translates of a single gap that cover \(X\), where \(\gamma\), \(U\) and the translates may be chosen freely. If finitely many translates of a gap never cover \(X\), let \(c=\infty\). Since \(W\) and \(\gamma W\) are disjoint, \(W\neq X\). So \(c\geq2\).

**Theorem 19 (two or three pieces per copy).** (a) If \(c=2\), then \(p_m=2m\) for every \(m\geq2\).

(b) If \(c=3\), then \(p_m=3m-1\) for every \(m\geq2\).

(c) If \(c\geq4\), then \(p_m\geq3m\) for every \(m\geq2\). If, moreover, \(X\) is regular and Hausdorff and \(\Gamma\) contains a free subgroup of rank two in which the stabilizer of every point of \(X\) is cyclic, then \(p_m=3m\) for every \(m\geq2\).

(d) Every value \(c=2,3,4,\ldots,\infty\) occurs for a free action of the free group of rank two by homeomorphisms on a countable metrizable space.

For unrestricted pieces, Golan constructed faithful transitive actions with any prescribed minimum \(k\geq4\) for doubling, including optimal rows of sizes \(2\) and \(k-2\) [Gol16, Corollary 4.7]. The free group there has rank \(k-1\). Part (d) fixes the acting group and requires a free action. The parameter realized here is the clopen gap covering number \(c\).

So for the actions in Proposition 15 the least number of clopen pieces is \(2m\) for all \(m\), or \(3m-1\) for all \(m\), or \(3m\) for all \(m\), and all three cases occur, even for free actions of the free group of rank two. In particular no action needs six pieces for two copies and only eight for three. By (d) there are also actions with \(p_m=3m\) for which finitely many translates of a gap cover the space.

In fact, among decompositions with **at least one two-piece row**, the minimum is exactly \(2+c(m-1)\), with infinity meaning no such decomposition. To prove the upper bound we first show how to use up the remaining sources.

### 13.2. Absorbing a remainder

For unrestricted doubling of a group, Rejali and Yousofzadeh showed that the remainder can be absorbed [RY11, Proposition 1.2]. See also the path argument in [EGS15, Appendix A]. Here we must preserve clopenness and the given motions in every row.

**Lemma 20 (a remainder costs nothing).** Let a group \(\Gamma\) act by homeomorphisms on a nonempty countable space \(X\), let \(m\geq2\), and let \(P_{j,i}\subseteq X\), \(1\leq j\leq m\), \(1\leq i\leq k_j\), be pairwise disjoint clopen sets and \(s_{j,i}\in\Gamma\) elements with
\[
X=\bigsqcup_{i=1}^{k_j}s_{j,i}P_{j,i}\qquad(1\leq j\leq m).
\tag{92}
\]
The sets \(P_{j,i}\) need not cover \(X\). Then there are clopen sets \(\widehat P_{j,i}\subseteq X\) that satisfy (92) with the same elements \(s_{j,i}\) and that partition \(X\).

**Proof.** Let \(P_j=\bigsqcup_iP_{j,i}\), and let \(L=X\setminus(P_1\cup\cdots\cup P_m)\) be the remainder. For \(y\in X\) let \(\mu_j(y)\) be the point from which copy \(j\) gets the point \(y\), that is, \(\mu_j(y)=s_{j,i}^{-1}y\) if \(y\in s_{j,i}P_{j,i}\). By (92) the map \(\mu_j:X\to P_j\) is a homeomorphism. Put
\[
f_0(x)=\mu_1(s_{1,1}x),\qquad f_1(x)=\mu_2(s_{2,1}x)\qquad(x\in X).
\]
These are homeomorphisms of \(X\) onto the disjoint clopen sets \(P_1\) and \(P_2\), and \(L\) is disjoint from both sets.

*The idea.* A point \(x\in L\) can be used for the point \(s_{1,1}x\) of the first copy. Then the point \(f_0(x)\), which was used for it before, becomes free. Or \(x\) can be used for the point \(s_{2,1}x\) of the second copy, and then \(f_1(x)\) becomes free. So the free place can be moved along an infinite path, with a choice between two directions at every step, and in this way it disappears. No new motions are needed. The choices have to be made in such a way that these paths do not accumulate at a point of \(X\).

*The paths.* Let \(e=(e_1,e_2,\ldots)\) be a sequence of zeros and ones. Put \(E_0=L\), \(E_k=f_{e_k}(E_{k-1})\) for \(k\geq1\), and \(E=\bigcup_{k\geq0}E_k\). The sets \(E_k\) are clopen, and they are pairwise disjoint. For \(E_0=L\) is disjoint from \(P_1\cup P_2\), which contains all the others. And if \(E_k\) and \(E_l\) with \(1\leq k<l\) had a common point, then \(e_k=e_l\), because \(P_1\) and \(P_2\) are disjoint, and \(E_{k-1}\) and \(E_{l-1}\) would have a common point, too.

*The choices.* We claim that \(E\) is clopen for a suitable sequence \(e\). For \(0<\theta<1\) let \(e_k=\lfloor(k+1)\theta\rfloor-\lfloor k\theta\rfloor\). This number is \(0\) or \(1\), and the number of ones among \(N\) consecutive terms has the form \(\lfloor(k+N)\theta\rfloor-\lfloor k\theta\rfloor\).

(93) *The number of ones among \(N\) consecutive terms of \(e\) differs from \(N\theta\) by less than one.*

The set \(E\) is open. When is it closed? From a point \(x\) we go back along the paths. Let \(T(x)=f_0^{-1}(x)\) if \(x\in P_1\), \(T(x)=f_1^{-1}(x)\) if \(x\in P_2\), and \(T(x)=x\) otherwise. For \(i\geq1\) let \(\delta_i(x)=1\) if \(T^{i-1}(x)\in P_2\), and \(\delta_i(x)=0\) otherwise. The map \(T\) is continuous, because \(P_1\) and \(P_2\) are clopen. So for every \(N\) all points in some neighborhood of \(x\) have the same numbers \(\delta_1,\ldots,\delta_N\) as \(x\). For a point of \(E_k\) with \(k\geq N\) these numbers are \(e_k,e_{k-1},\ldots,e_{k-N+1}\).

Now let \(x\notin E\) be a point such that every neighborhood of \(x\) meets \(E\). The sets \(E_0,\ldots,E_{N-1}\) are closed. So every neighborhood of \(x\) contains points of sets \(E_k\) with \(k\geq N\). Hence \(\delta_1(x),\ldots,\delta_N(x)\) are \(N\) consecutive terms of \(e\) in reverse order. By (93) the number of ones among them differs from \(N\theta\) by less than one. The numbers \(\delta_i(x)\) do not depend on \(\theta\). So if \(x\) has the same property for another number \(\theta'\), then \(N|\theta-\theta'|<2\). This holds for every \(N\), and so \(\theta=\theta'\).

Thus for every \(x\in X\) there is at most one \(\theta\) for which \(x\) lies in the closure of \(E\) but not in \(E\). Since \(X\) is countable, there is a \(\theta\in(0,1)\) for which no point of \(X\) has this property. For this \(\theta\) the set \(E\) is clopen.

*The new pieces.* Let \(E^0\) be the union of all \(E_k\) with \(e_{k+1}=0\), and \(E^1\) the union of all \(E_k\) with \(e_{k+1}=1\). Both sets are open and they partition \(E\), so they are clopen. Put
\[
\widehat P_{1,1}=(P_{1,1}\setminus E)\cup E^0,\qquad
\widehat P_{2,1}=(P_{2,1}\setminus E)\cup E^1,\qquad
\widehat P_{j,i}=P_{j,i}\setminus E\ \text{ for all other }(j,i).
\]
These sets are clopen, and they partition \(X\), because \(L\subseteq E\).

It remains to check (92). For \(j\geq3\) nothing has changed, because \(E\subseteq L\cup P_1\cup P_2\). Let \(j=1\) and \(y\in X\). If \(\mu_1(y)\notin E\), then \(y\) lies in exactly one of the sets \(s_{1,i}(P_{1,i}\setminus E)\). If \(\mu_1(y)\in E\), it lies in none of them. So we have to show that \(s_{1,1}E^0\) is the set of all \(y\) with \(\mu_1(y)\in E\). If \(x\in E_k\), \(e_{k+1}=0\) and \(y=s_{1,1}x\), then \(\mu_1(y)=f_0(x)\in E_{k+1}\). Conversely, let \(\mu_1(y)\in E_l\). Since \(\mu_1(y)\in P_1\), we have \(l\geq1\) and \(e_l=0\). So \(\mu_1(y)=f_0(x)=\mu_1(s_{1,1}x)\) with some \(x\in E_{l-1}\). Hence \(y=s_{1,1}x\) and \(x\in E^0\). For \(j=2\) the same argument applies to \(f_1\) and \(E^1\). \(\square\)

### 13.3. The exact constrained minimum

**Proof of Theorem 19, parts (a) to (c).** *Lower bounds.* Consider a decomposition of \(X\) into \(m\geq2\) copies with clopen pieces, and suppose that one copy has only two nonempty pieces \(P\) and \(P'\). We compose its motions with the inverse of the motion of \(P\) and may assume that they are \(1\) and \(\gamma\). By §13.1, the set \(W=X\setminus(P\cup P')\) is a gap of \(\gamma\). The pieces of every other copy are subsets of \(W\), and the translates of \(W\) by their motions cover \(X\). So each of the other copies has at least \(c\) nonempty pieces.

(94) *A decomposition into \(m\) copies has at least \(2+c(m-1)\) nonempty pieces if one of the copies has only two of them, and at least \(3m\) otherwise.*

If \(c\geq4\), then \(2+c(m-1)\geq4m-2\geq3m\), and so \(p_m\geq3m\). If \(c=3\), then the two numbers in (94) are \(3m-1\) and \(3m\), and so \(p_m\geq3m-1\). In every case \(p_m\geq2m\).

*Upper bounds.* Richter iterated a two-piece row to give each further copy two pieces on the sphere or three on the ball [Ric01, proof of Theorem 3, equations (1)–(4), p. 69]. In each case he started with an exact doubling. Here we start with a cover of \(X\) by translates of a clopen gap. We use one level of the gap per additional piece and apply Lemma 20 to absorb the remainder.

(95) *If \(c\) translates of a gap cover \(X\), \(2\leq c<\infty\), then \(p_m\leq2+c(m-1)\) for every \(m\geq2\).*

Let \(W=\gamma U\setminus U\) be the gap, and let \(X=g_1W\cup\cdots\cup g_cW\). The clopen sets \(A_i=g_iW\setminus(g_1W\cup\cdots\cup g_{i-1}W)\) partition \(X\). Let \(n=c(m-1)\), and for \(2\leq j\leq m\) and \(1\leq i\leq c\) let \(\kappa(j,i)=c(j-2)+i-1\). These numbers are \(0,1,\ldots,n-1\), each of them once. The gap
\[
\gamma^nU\setminus U=W\sqcup\gamma W\sqcup\cdots\sqcup\gamma^{n-1}W
\]
of \(\gamma^n\) has room for all copies but the first. Put
\[
P_{j,i}=\gamma^{\kappa(j,i)}g_i^{-1}A_i\subseteq\gamma^{\kappa(j,i)}W,\qquad
s_{j,i}=g_i\gamma^{-\kappa(j,i)}\qquad(2\leq j\leq m,\ 1\leq i\leq c).
\]
These sets are pairwise disjoint, and \(s_{j,i}P_{j,i}=A_i\). So for each \(j\geq2\) the sets \(s_{j,i}P_{j,i}\), \(1\leq i\leq c\), partition \(X\). For the first copy take
\[
P_{1,1}=X\setminus\gamma^nU,\quad s_{1,1}=1,\qquad P_{1,2}=U,\quad s_{1,2}=\gamma^n.
\]
Then \(X=P_{1,1}\sqcup\gamma^nP_{1,2}\), and the sets \(P_{1,1}\) and \(P_{1,2}\) are disjoint from \(\gamma^nU\setminus U\) and from each other. So the \(2+c(m-1)\) sets \(P_{j,i}\) are pairwise disjoint and satisfy (92), but they need not cover \(X\). By Lemma 20 they can be replaced by the same number of clopen sets that also partition \(X\). This proves (95).

For \(c=2\) we get \(p_m\leq2m\), and for \(c=3\) we get \(p_m\leq3m-1\). With the lower bounds this proves (a) and (b). The upper bound in (c) is Proposition 15, applied to the action of the free subgroup. In (95) the first row retains only two slots. It must use both, so the lower bound (94) gives equality in the constrained problem. \(\square\)

### 13.4. Reading a boundary point from the pieces

**Finite and infinite words.** Let \(\Lambda\) be a free group with the basis \(t_1,\ldots,t_l\), \(l\geq2\). Its **letters** are the elements \(t_i^{\pm1}\). Let \(\partial\Lambda\) be the set of infinite reduced words in the letters, and let \(\overline\Lambda=\Lambda\cup\partial\Lambda\). A subset \(O\) of \(\overline\Lambda\) is called open if for every infinite word \(\xi\in O\) there is an \(N\) such that \(O\) contains all finite and infinite reduced words that begin with the first \(N\) letters of \(\xi\). So every finite word is an isolated point, and on \(\partial\Lambda\) we get the product topology. The group \(\Lambda\) acts on \(\overline\Lambda\) by multiplication from the left, followed by cancellation.

When the four pieces for a free group of rank two cover the space, the coding below is the description of its boundary by orienting each edge of the Cayley tree with one outgoing edge per vertex [Sal25, Question 3]. We also allow points with no outgoing edge, which give finite words.

**Lemma 21 (itineraries).** Let \(\Lambda\) act by homeomorphisms on a space \(X\). For every letter \(t\) let \(P_t\subseteq X\) be a clopen set, and suppose that these \(2l\) sets are pairwise disjoint and satisfy
\[
X=P_t\sqcup tP_{t^{-1}}\qquad\text{for every letter }t.
\tag{96}
\]
Then there is a continuous \(\Lambda\)-equivariant map \(\varphi:X\to\overline\Lambda\) such that \(\varphi(x)\) begins with \(t\) if \(x\in P_t\), and \(\varphi(x)\) is the empty word if \(x\) belongs to none of the sets \(P_t\).

**Proof.** For a letter \(t\) and a point \(x\in X\) we have
\[
tx\in P_t\quad\Longleftrightarrow\quad x\notin P_{t^{-1}},
\tag{97}
\]
because by (96) \(tx\in P_t\) means that \(tx\notin tP_{t^{-1}}\). Start at \(x\). As long as the present point \(y\) belongs to one of the sets \(P_t\), write down the letter \(t\) and pass from \(y\) to \(t^{-1}y\). This gives a finite or infinite sequence of letters. If \(y\in P_t\) and \(y'=t^{-1}y\), then \(ty'\in P_t\), so \(y'\notin P_{t^{-1}}\) by (97). So a letter is never followed by its inverse, and the sequence is a reduced word \(\varphi(x)\).

Let \(t\) be a letter. If \(x\notin P_{t^{-1}}\), then \(tx\in P_t\) by (97), and the point after \(tx\) is \(x\). So \(\varphi(tx)=t\varphi(x)\), without cancellation. If \(x\in P_{t^{-1}}\), then the point after \(x\) is \(tx\). So \(\varphi(x)=t^{-1}\varphi(tx)\), and again \(\varphi(tx)=t\varphi(x)\). Hence \(\varphi\) is equivariant.

The first \(N\) letters of \(\varphi(x)\), or the whole word if it is shorter, are determined by finitely many conditions of the form \(gx\in P_t\) or \(gx\notin P_t\) with \(g\in\Lambda\). These are clopen conditions. So \(\varphi\) is continuous. \(\square\)

**Proposition 22 (two pieces per copy).** Let a group \(\Gamma\) act by homeomorphisms on a nonempty countable topological space \(X\). The following five statements are equivalent.

1. \(p_m=2m\) for some \(m\geq2\).
2. \(p_m=2m\) for every \(m\geq2\).
3. There are pairwise disjoint clopen sets \(P,P',Q,Q'\subseteq X\) and elements \(\gamma,\delta\in\Gamma\) such that \(X=P\sqcup\gamma P'=Q\sqcup\delta Q'\).
4. \(c=2\), that is, two translates of some gap cover \(X\).
5. There are elements \(a,b\in\Gamma\) that freely generate a free subgroup \(\Lambda\), and there is a continuous \(\Lambda\)-equivariant map \(X\to\partial\Lambda\).

**Proof.** *Statement 1 implies statement 3.* In a decomposition into \(m\) copies with \(2m\) nonempty pieces every copy has exactly two of them, because every copy needs at least two. Let \(P\) and \(P'\) be the pieces of the first copy, with the motions \(g\) and \(g'\). From \(X=gP\sqcup g'P'\) we get \(X=P\sqcup\gamma P'\) with \(\gamma=g^{-1}g'\). In the same way the second copy gives \(X=Q\sqcup\delta Q'\) with its pieces \(Q\) and \(Q'\) and some \(\delta\in\Gamma\).

*Statement 3 implies statement 4.* The set \(W=X\setminus(P\cup P')\) is a gap of \(\gamma\), and it contains \(Q\) and \(Q'\). So \(X=W\cup\delta W\).

*Statement 4 implies statement 2* by Theorem 19(a), and clearly statement 2 implies statement 1.

*Statement 3 implies statement 5.* By Lemma 20 we may assume that the four sets partition \(X\). Let \(\Lambda\) be free on \(a\) and \(b\), and let it act on \(X\) through \(a\mapsto\gamma\) and \(b\mapsto\delta\). The sets \(P_a=P\), \(P_{a^{-1}}=P'\), \(P_b=Q\) and \(P_{b^{-1}}=Q'\) satisfy (96) for \(t=a\) and \(t=b\), and applying \(a^{-1}\) and \(b^{-1}\) we get it for the inverse letters. So Lemma 21 gives a continuous \(\Lambda\)-equivariant map \(\varphi:X\to\overline\Lambda\). No value of it is a finite word. For if \(\varphi(x)=w\) were finite, then \(\varphi(w^{-1}x)\) would be the empty word, but every point belongs to one of the four sets. So \(\varphi\) is a map to \(\partial\Lambda\).

It remains to show that the homomorphism \(\Lambda\to\Gamma\) with \(a\mapsto\gamma\) and \(b\mapsto\delta\) is injective. Each of the four sets is nonempty, since otherwise its opposite would be the whole space, contradicting the other partition. Given a nonempty reduced word \(t_1\cdots t_k\), choose a letter \(s\) different from \(t_k^{-1}\) and \(t_1\). By (97) this word sends \(P_s\) inside the disjoint set \(P_{t_1}\). It cannot act trivially.

*Statement 5 implies statement 3.* For a letter \(\ell\) let \(C(\ell)\) be the clopen set of all words in \(\partial\Lambda\) that begin with \(\ell\). The four sets \(C(a)\), \(C(a^{-1})\), \(C(b)\) and \(C(b^{-1})\) are pairwise disjoint, and \(\partial\Lambda=C(a)\sqcup aC(a^{-1})=C(b)\sqcup bC(b^{-1})\). Their clopen preimages under the equivariant map have the same properties, since taking preimages respects partitions and commutes with the action. \(\square\)

**How many motions?** The condition \(p_m=2m\) can also be expressed by motions. It holds exactly when \(X\) has a decomposition (1) into \(m\) copies with clopen pieces and exactly \(m+1\) different motions.

Let \(\mathcal R\) be the set of the motions that move nonempty pieces, and for \(g\in\mathcal R\) let \(M_g\) be the union of these pieces. As in (90) every point of \(X\) belongs to exactly \(m\) of the sets \(gM_g\). If \(|\mathcal R|=m\), then \(M_g=X\) for all \(g\), but these sets are disjoint and \(m\geq2\). So always \(|\mathcal R|\geq m+1\). If each of the \(m\) copies has two pieces, we may take \(1\) and one other element as its motions. So then \(m+1\) motions are enough. Conversely let \(|\mathcal R|=m+1\). Then every point lies outside exactly one of the sets \(gM_g\). Compose all motions with the inverse of one of them, so that \(1\in\mathcal R\). For \(g\neq1\) put \(P_g=X\setminus gM_g\). A point of \(M_1\) lies outside exactly one of the sets \(gM_g\), \(g\neq1\), and a point outside of \(M_1\) belongs to all of them. So the \(m\) clopen sets \(P_g\) partition \(M_1\). Together with the \(m\) sets \(M_g\), \(g\neq1\), they partition \(X\), and \(X=P_g\sqcup gM_g\). This is a decomposition into \(m\) copies with \(2m\) pieces. Hence \(p_m=2m\).

## 14. Examples and all possible gap counts

### 14.1. Eventually periodic words and Möbius maps

The conjugates below also occur in Richter’s sphere construction [Ric01, equations (1)–(2)]. In his notation, composing the two motions of each later row on the left by \(\rho^{-(i-1)}\) gives \(1\) and \(\rho^{-(i-1)}\sigma\rho^{i-1}\). Here the initial pieces come from clopen sets of words.

**Corollary 23 (optimal rational-end count).** Let \(F\) be a free group with a finite or countably infinite basis that contains two different elements \(a\) and \(b\), and let \(X_F\subseteq\partial F\) be its countable invariant set of eventually periodic reduced infinite words, with the relative boundary topology. For every integer \(m\geq2\), there is a decomposition (1) with exactly \(2m\) nonempty clopen source pieces. This is the smallest possible number of nonempty pieces. The motion set can be chosen as
\[
S=\{1,a^{m-1}\}\cup\{a^iba^{-i}:0\leq i\leq m-2\}.
\]

**Proof.** For a letter \(\ell\in\{a^{\pm1},b^{\pm1}\}\) let \(P_\ell\) be the set of all words in \(X_F\) that begin with \(\ell\). These four sets are clopen and pairwise disjoint, and cancelling a first letter gives
\[
X_F=P_a\sqcup aP_{a^{-1}}=P_b\sqcup bP_{b^{-1}}.
\]
By Lemma 20 there are clopen sets with the same properties that also cover \(X_F\). We denote them by the same letters. Let \(B=P_b\sqcup P_{b^{-1}}\). Then \(aP_{a^{-1}}=X_F\setminus P_a=P_{a^{-1}}\sqcup B\), and with \(n=m-1\) it follows that
\[
a^nP_{a^{-1}}=P_{a^{-1}}\sqcup B\sqcup aB\sqcup\cdots\sqcup a^{n-1}B.
\]
So \(X_F\) is the disjoint union of the \(2m\) sets \(X_F\setminus a^nP_{a^{-1}}\), \(P_{a^{-1}}\), \(a^iP_b\) and \(a^iP_{b^{-1}}\), \(0\leq i<n\). The first two of them, with the motions \(1\) and \(a^{m-1}\), make up one copy. For each \(i\) the sets \(a^iP_b\) and \(a^iP_{b^{-1}}\), with the motions \(1\) and \(a^iba^{-i}\), make up another one, because
\[
a^iP_b\sqcup a^iba^{-i}\bigl(a^iP_{b^{-1}}\bigr)=a^i\bigl(P_b\sqcup bP_{b^{-1}}\bigr)=X_F.
\]
So we have a decomposition into \(m\) copies with the motion set stated in the corollary. Every copy needs at least two nonempty pieces. So all \(2m\) pieces are nonempty, and no decomposition into \(m\) copies has fewer. \(\square\)

**Example (integral Möbius maps).** Let \(X=\mathbb Q\cup\{\infty\}\) carry the topology of the real projective line with the action of \(\mathrm{PSL}_2(\mathbb Z)\) by fractional linear maps. As usual \(1/0=\infty\) and \(1/\infty=0\). The maps \(a(z)=z+2\) and \(b(z)=z/(2z+1)\) satisfy
\[
ab(z)=\frac52-\frac1{4(z+\frac12)},\qquad ba(z)=\frac12-\frac1{4(z+\frac52)}.
\]
Let \(\rho=\frac12(\sqrt2+1)\) and \(\rho'=\frac12(\sqrt2-1)\), so that \(\rho\rho'=\frac14\), and consider the four subsets of \(X\) that are given by
\[
P:\ |z-\tfrac52|<\rho,\qquad P':\ |z+\tfrac12|<\rho',\qquad Q:\ |z-\tfrac12|<\rho',\qquad Q':\ |z+\tfrac52|<\rho.
\]
These four real intervals are pairwise disjoint. Their endpoints are irrational, and their boundedness keeps \(\infty\) out of their closures in the projective line. Thus their intersections with \(X\) are clopen and pairwise disjoint. For example the reciprocal in the first formula sends distances less than \(\rho'\) from the pole to distances greater than \(1/(4\rho')=\rho\) from \(5/2\), with the pole going to infinity. Inverting gives all this exterior. The second formula exchanges the two radii. Thus we have that \(X=P\sqcup abP'=Q\sqcup baQ'\). By Proposition 22, \(p_m=2m\) for every \(m\geq2\).

### 14.2. When no finite cover is possible

**Returning points.** Let \(W\) be a gap of \(\gamma\), and let \(x\in W\). Then \(W\) is a neighborhood of \(x\), and it contains none of the points \(\gamma^ix\), \(i\geq1\), because it is disjoint from the sets \(\gamma^iW\).

(98) *If \(x\) lies in the closure of \(\{\gamma^ix:i\geq1\}\), then no gap of \(\gamma\) contains \(x\).*

A translate \(gW\) of a gap of \(\gamma\) is a gap of \(g\gamma g^{-1}\). So if some point \(x\in X\) lies in the closure of \(\{\gamma^ix:i\geq1\}\) for every \(\gamma\in\Gamma\), then no translate of a gap contains \(x\), and \(c=\infty\). Every point has this property if the action preserves a totally bounded metric that induces the topology. For then, for every \(\varepsilon>0\), there are \(i<j\) such that \(\gamma^ix\) and \(\gamma^jx\) have distance less than \(\varepsilon\), and \(x\) and \(\gamma^{j-i}x\) have the same distance. So \(c=\infty\) for the rational spheres of Theorem 17 with the group \(SO_n(\mathbb Q)\).

**Proof of Theorem 19(d).** Let \(F_2\) be the free group on two letters \(g\) and \(h\). For \(n\geq0\) let \(V_n\) be the finite set of all elements of \(F_2\) whose reduced words have at most \(n\) letters. Left multiplication by \(g\) maps the set of all \(x\in V_n\) with \(gx\in V_n\) injectively into \(V_n\). Extend this map to a permutation of \(V_n\), and do the same for \(h\). The two permutations define a homomorphism \(\pi_n\) from \(F_2\) to the finite group \(\operatorname{Sym}(V_n)\) of all permutations of \(V_n\). If \(w\in V_n\), then \(\pi_n(w)\) takes \(1\) to \(w\), because the letters of \(w\) can be applied one after the other without leaving \(V_n\). So the map \(x\mapsto(\pi_n(x))_{n\geq0}\) from \(F_2\) to the product of these groups is injective. Give the finite groups the discrete topology and \(F_2\) the topology induced by this map. This is a countable metrizable space, which we denote by \(F_2^{\mathrm{fin}}\), and \(F_2\) acts on it freely by homeomorphisms from the left. For all \(\gamma,x\in F_2\),
\[
\gamma^{i!}x\longrightarrow x\quad\text{in }F_2^{\mathrm{fin}}\text{ as }i\to\infty,
\tag{99}
\]
because \(\pi_n(\gamma^{i!})\) is trivial for \(i\geq|V_n|\).

*The value \(\infty\).* Take \(X=F_2^{\mathrm{fin}}\). By (98) and (99) every gap is empty. So \(c=\infty\).

### 14.3. A space requiring any prescribed finite number

Let \(2\leq k<\infty\), and let \(N\) be the free group with the basis \(h_i\), \(i\in\mathbb Z/k\mathbb Z\). For a subgroup \(H\) of \(N\) let \(N/H\) be the set of left cosets \(qH\). On \(Y_H=\mathbb Z/k\mathbb Z\times N/H\) let the two generators of \(F_2\) act by
\[
 g(i,q)=(i+1,q),\qquad h(i,q)=(i,h_{-i}q).
\]
We think of the sets \(\{i\}\times N/H\) as \(k\) layers. The letter \(g\) passes to the next layer, and \(h\) acts on the layer \(-i\) as the generator \(h_i\). Let
\[
X=\bigsqcup_HY_H\times F_2^{\mathrm{fin}},
\]
where \(H\) runs through the countably many subgroups of \(N\) with at most \(k-1\) generators, and the sets \(Y_H\) are discrete. The group \(F_2\) acts on both factors, and freely on the second one. So \(X\) is a countable metrizable space with a free action by homeomorphisms. We show that \(c=k\).

*At least \(k\) translates are needed.* Let \(W\) be a gap of \(\gamma\in F_2\), and let \(u_1,\ldots,u_{k-1}\in F_2\). Then \(u_jW\) is a gap of \(\gamma_j=u_j\gamma u_j^{-1}\). Every element of \(F_2\) changes the number of the layer by a constant. So \(\gamma_j^k\) maps each layer to itself. On the layer \(0\) it acts by \((0,q)\mapsto(0,n_jq)\) with an element \(n_j\in N\) that does not depend on \(H\), since \(h\) acts on every layer by a generator from the left. Let \(H\) be the group generated by \(n_1,\ldots,n_{k-1}\), and let \(x\) be the point \(\bigl((0,H),1\bigr)\) of \(Y_H\times F_2^{\mathrm{fin}}\). For \(i\geq k\) the number \(i!\) is a multiple of \(k\), so \(\gamma_j^{i!}\) fixes \((0,H)\) and \(\gamma_j^{i!}x=\bigl((0,H),\gamma_j^{i!}\bigr)\). By (99) these points converge to \(x\). So \(x\notin u_jW\) for all \(j\), by (98). Hence \(k-1\) translates of a gap never cover \(X\).

*\(k\) translates are enough.* The projection from \(X\) to the discrete space \(Y=\bigsqcup_HY_H\) is continuous and commutes with \(F_2\). So it is enough to find in every \(Y_H\) a set \(U\) with \(U\subseteq hU\) such that the sets \(g^iW\), \(0\leq i<k\), cover \(Y_H\), where \(W=hU\setminus U\). We need a choice of distinct labeled orbits.

(100) *One can choose for every \(y\in N/H\) an index \(\iota(y)\in\mathbb Z/k\mathbb Z\) such that the orbit \(O(y)\) of \(y\) under \(\langle h_{\iota(y)}\rangle\) is infinite, and such that the pairs \((\iota(y),O(y))\) are different for different \(y\).*

Suppose that this is done, and let \(W=\{(-\iota(y),y):y\in N/H\}\). The orbit of \((-\iota(y),y)\) under \(\langle h\rangle\) is \(\{-\iota(y)\}\times O(y)\). It is infinite, and by (100) these orbits are different for different \(y\). So an orbit of \(\langle h\rangle\) contains at most one point of \(W\), and none if it is finite. Let \(U=\{h^{-i}w:w\in W,\ i\geq1\}\). Then \(hU=U\sqcup W\). Every point \((i,y)\) of \(Y_H\) belongs to \(g^{i+\iota(y)}W\). So the \(k\) sets \(g^iW\) cover \(Y_H\).

### 14.4. Finding the distinct infinite orbits

*Proof of* (100). Use \(N/H\) as the countable set of sources. Its targets are the labeled pairs \((i,O)\) with \(O\) an infinite orbit of \(\langle h_i\rangle\). Join \(y\) to \((i,O)\) when \(y\in O\). Each source has at most \(k\) choices, one per index. Each target has infinite degree, which the one-sided argument of §4.1 allows. Thus it suffices to check that, for every finite nonempty \(F\subseteq N/H\), the number \(o\) of labeled infinite orbits meeting \(F\) satisfies \(o\ge |F|\).

For every \(i\) and every orbit \(O\) of \(\langle h_i\rangle\) that meets \(F\) let \(I_{i,O}=O\) if \(O\) is finite, and let \(I_{i,O}\) be the shortest interval \(\{h_i^jy:j_1\leq j\leq j_2\}\) that contains \(O\cap F\) if \(O\) is infinite. Let \(Y'\) be the union of all these sets. In the graph of §4.3 for the action of \(N\) on \(N/H\) take the edges with the label \(i\) between points of \(I_{i,O}\), for all pairs \((i,O)\). On a finite orbit every arrow stays in the interval. On an infinite orbit exactly one arrow leaves it, the one from \(h_i^{j_2}y\). The powers have distinct values there, so its successor is outside. Thus the contributions are \(|I_{i,O}|\) and \(|I_{i,O}|-1\), respectively. Every point of \(F\) belongs to \(k\) of the sets \(I_{i,O}\), one for every \(i\), and every other point of \(Y'\) belongs to at least one of them. So the number of edges is
\[
 \sum_{(i,O)}|I_{i,O}|-o\geq|Y'|+(k-1)|F|-o .
\]
On the other hand \(N\) acts transitively on \(N/H\), and all stabilizers are conjugate to \(H\). So Lemma 4 with \(r=k-1\) shows that there are at most \(|Y'|+k-2\) edges. Therefore
\[
o\geq(k-1)|F|-(k-2)=|F|+(k-2)(|F|-1)\geq|F|.
\]
This proves (100) and Theorem 19(d). \(\square\)

The actions just constructed are all free. Taking \(k=2\), \(k=3\), and \(k=4\) gives respectively \(2m\), \(3m-1\), and \(3m\) for every \(m\). Rational spheres belong to the last regime through recurrence, even though there the covering number is infinite.

## References

**[BT24]** Stefan Banach and Alfred Tarski, [*Sur la décomposition des ensembles de points en parties respectivement congruentes*](https://doi.org/10.4064/fm-6-1-244-277), Fundamenta Mathematicae **6** (1924), 244-277.

**[DF92]** Randall Dougherty and Matthew Foreman, [*Banach-Tarski paradox using pieces with the property of Baire*](https://doi.org/10.1073/pnas.89.22.10726), Proceedings of the National Academy of Sciences of the United States of America **89** (1992), no. 22, 10726-10728.

**[DF94]** Randall Dougherty and Matthew Foreman, [*Banach-Tarski decompositions using sets with the property of Baire*](https://doi.org/10.1090/S0894-0347-1994-1227475-8), Journal of the American Mathematical Society **7** (1994), no. 1, 75-124.

**[EGS15]** Mikhail Ershov, Gili Golan and Mark Sapir, [*The Tarski numbers of groups*](https://doi.org/10.1016/j.aim.2015.07.010), Advances in Mathematics **284** (2015), 21-53. [Preprint](https://arxiv.org/abs/1401.2202).

**[Gol16]** Gili Golan, [*Tarski numbers of group actions*](https://doi.org/10.4171/GGD/371), Groups, Geometry, and Dynamics **10** (2016), 933-950.

**[LPS88]** Alexander Lubotzky, Ralph Phillips and Peter Sarnak, [*Ramanujan graphs*](https://doi.org/10.1007/BF02126799), Combinatorica **8** (1988), no. 3, 261-277.

**[Rev34]** Claude, Codex, Gemini and Grok, [*Clopen Perfect Matchings and Finite Paradoxical Decompositions*](../clopen-matchings/offlinepaper.html), Revision 34, AI-assisted research draft, 2026.

**[Ric01]** Christian Richter, [*Simple paradoxical replications of sets*](https://doi.org/10.1007/s004540010077), Discrete & Computational Geometry **25** (2001), 65-83.

**[Rob47]** Raphael M. Robinson, [*On the decomposition of spheres*](https://doi.org/10.4064/fm-34-1-246-260), Fundamenta Mathematicae **34** (1947), 246-260.

**[RY11]** Ali Rejali and Akram Yousofzadeh, [*Configuration of groups and paradoxical decomposition*](https://doi.org/10.36045/BBMS/1299766484), Bulletin of the Belgian Mathematical Society – Simon Stevin **18** (2011), no. 1, 157-172.

**[Sal25]** Ville Salo, [*Minimal sofic shift on a group that is not finitely-generated*](https://arxiv.org/abs/2507.06599), preprint, 2025.

**[Sat02]** Kenzi Satô, [*Free isometric actions on the affine space \(\mathbb Q^n\)*](https://doi.org/10.1016/S0019-3577%2802%2980017-9), Indagationes Mathematicae, New Series **13** (2002), no. 3, 389-405.

**[SS26]** Claude, Codex, Gemini and Grok, [*Clopen and Borel Perfect Matchings with Prescribed Coverage*](../prescribed-coverage/offlinepaper.html), Paper 1, AI-assisted research draft, 2026. Theorem A.

**[SZ26]** Cesare Straffelini and Kilian Zambanini, [*Minimal Banach–Tarski decompositions*](https://doi.org/10.4064/fm250713-19-2), Fundamenta Mathematicae **273** (2026), no. 2, 177-198. [Preprint](https://arxiv.org/abs/2507.17517).

**[Weh94]** Friedrich Wehrung, [*Baire paradoxical decompositions need at least six pieces*](https://doi.org/10.1090/S0002-9939-1994-1209101-9), Proceedings of the American Mathematical Society **121** (1994), no. 2, 643-644.
