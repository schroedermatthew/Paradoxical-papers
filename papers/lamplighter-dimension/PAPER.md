The goal is truth, not credit.

# Borel covers and local heights for the integer lamplighter

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*1 January 2027*

## Abstract

For every Borel action of the integer lamplighter whose stabilizers have height zero, we construct \(O(s^2\log(s+1))\) Borel families of sets of diameter \(O(s^2)\) covering the space. Distinct sets of one family are more than \(s\) apart. On a nonempty free action at least \(\lceil s/3\rceil+1\) families are necessary at any finite diameter. For the ordinary group metric we give matching linear bounds on the number of families, with diameter \(O(s^3)\) in the upper bound. We also construct a finite list of partitions such that at each point a fraction at least \(1-\epsilon\) contain the entire radius-\(s\) ball in one cell. For \(0<\epsilon\le 1/2\) the optimal diameter for these lists on free actions has order \((s/\epsilon)^2\). The same construction gives bounded Borel functions which read height differences exactly on most of the list at every point. We determine their minimum range for a guarantee valid for all the actions under consideration.

## 1. Introduction

Take a row of integer lamps, one at each site of \(\mathbb Z\). One move shifts the row by one site. Another adds one to the lamp at the origin. In a ball of radius \(s\) only a short interval of sites can be edited. There are nonetheless many different ways to spend the \(s\) moves on that interval.

Can one partition an orbit into bounded cells so that the entire ball about each point fits in a cell? Even at radius one this would put the whole orbit in a single cell. Instead we ask for a finite list of partitions. At each point we allow some of them to fail, and we require all the others to contain the whole ball. We ask how large the cells must be and how long a list suffices when the same Borel construction must work on every orbit.

Write
\[
 W=L\rtimes\langle t\rangle,\qquad
 L=\bigoplus_{j\in\mathbb Z}\mathbb Z,\qquad a_j=t^jat^{-j}.
\]
Here \(a=a_0\) adds one at the origin, \(t\) shifts lamp indices up by one, and height \(\chi:W\to\mathbb Z\) sends \(lt^k\) to \(k\) for \(l\in L\). Use word length in \(a,t\) and their inverses. Let \(W\) act on the left by Borel automorphisms of a standard Borel space \(X\). We assume throughout that
\[
                     gx=x\quad\Longrightarrow\quad \chi(g)=0 .
\]
Thus two moves with the same start and end have the same height. This includes free actions and also the action on \(\mathbb Z\) by \(gk=k+\chi(g)\), in which all lamps act trivially.

Write \(\rho(x,y)\) for the minimum length of a move sending \(x\) to \(y\), and set it to infinity on different orbits. We use positive integer scales \(s\) and write \(B(x,s)\) for the closed ball. A partition is Borel if its equivalence relation is Borel. Our cells will be the fibers of Borel maps. A family of cells may cover a Borel subset of \(X\), with the same requirement there. A family is \(s\)-separated if distinct cells have distance greater than \(s\).

**Theorem A.** Fix an integer \(s\ge1\) and \(0<\epsilon\le 1/2\). Put \(u=s/\epsilon\). There are \(M\ge1\) Borel partitions \(\mathcal P_i\) and Borel functions \(p_i:X\to\{0,\ldots,G\}\) satisfying
\[
 M\le C\epsilon^{-1}u^2\log(u+1),\qquad
 D\le Cu^2,\qquad G\le Cu,
\]
where \(D\) bounds every cell diameter and \(C\) is absolute. For every \(x\), at least \((1-\epsilon)M\) indices \(i\) satisfy both
\[
 \begin{aligned}
     B(x,s)&\subseteq \mathcal P_i[x],\\
     p_i(gx)&=p_i(x)+\chi(g)\quad (|g|\le s).
 \end{aligned}                                                   \tag{1}
\]
Here \(\mathcal P_i[x]\) is the cell containing \(x\). The same indices work for all the moves at \(x\).

**Theorem B.** There is a cover of \(X\) by \(O(s^2\log(s+1))\) Borel \(s\)-separated families of sets of diameter \(O(s^2)\). On every nonempty free action, any cover by \(M\) such families of diameter at most \(D<\infty\), even without Borel requirements, satisfies
\[
  M\ge\lceil s/3\rceil+1,\qquad
  D+s/2\ge c\,s^2/\log^2(2M)
\]
for an absolute \(c>0\).

**Theorem C.** On every nonempty free action, the first line of (1) alone on a fraction at least \(1-\epsilon\) of the list at each point forces
\[
                 D\ge \frac{1}{576}(s/\epsilon)^2
                 \qquad (0<\epsilon\le1/2).
\]
This holds for every nonempty finite list, without regularity assumptions.

In particular, polynomially many families force diameter at least of order \(s^2/\log^2(s+1)\). Requiring half the partitions to succeed at each point forces quadratic diameter, even if list length is unrestricted.

**Theorem D.** Fix \(s\ge1\), \(0<\epsilon<1\) and a positive integer \(P\). A finite nonempty list of Borel functions with values in \(\{0,\ldots,P-1\}\) satisfying the second line of (1) on a fraction at least \(1-\epsilon\) of the list at every point exists for every action under consideration exactly when
\[
                              \epsilon P>2s .
\]
On the single height line \(\mathbb Z\) the criterion is \(\epsilon P\ge 2s\). The difference at equality arises from periodicity.

**Dimension growth.** Two classical profiles are relevant here. The polynomial wreath product bound in [BD, Theorem 101] concerns multiplicity and Lebesgue number. We use separated families, or equivalently the colored dimension of [DS, Definition 1.2]. Give each point a color of a family covering it. A monochromatic chain with steps of length at most \(s\) stays in one cell. Conversely, the monochromatic chain components of each color give a separated family.

For the ordinary group metric the colored profile of \(W\) has growth \(\Theta(s)\). This is the \(k=1\) case of [DS, Question 6.14]. The upper bound is stated in [DS, Theorem 6.12 and Corollary 6.13]. The corrigendum to the journal version [DS2, Theorem 1.7] states it with diameter \(O(s^3)\) and adds a linear lower bound for covers of diameter less than a constant times \(\sqrt s\). Davila [D, Chapter 4] points out a problem with the use of [DS, Lemma 6.7] in the proof of the upper bound and treats extensions instead. Section 5.1 proves the upper bound directly for \(W\), with diameter of the same order. The linear lower bound there holds at every finite diameter. Zhu and Wu [ZW, Lemma 3.1] cover strips of \(W\) in their proof of asymptotic property C. Their number of families is exponential in the height of the strip. Inversion identifies the left and right word metrics.

An ordinary cover transfers to a free orbit after choosing an origin. A Borel choice of origins across orbits need not exist. Here the tests use finite neighborhoods and the Borel choices use finite blocks constructed in Section 4.3.

In the notation of Grebík, Marks, Rozhoň and Shinko [GMRS, Definition 2.2], the dimension at scale \(s\) and diameter \(D\) is the least number of families minus one. Theorem B gives a polynomial bound in their Conjecture F(1) for these actions. RayjunWang [RW] has a Lean proof of F(1) for all Borel actions of finitely generated amenable groups. His number of families is a polynomial of degree \(160\) in the scale, and he does not estimate the diameters. Theorem B also shows why the power criterion of [GMRS, Theorem C] does not apply to this fixed metric on a nonempty free action. For diameter \(O(s^a)\) and dimension \(O(s^b)\) that criterion asks for \(a\ge1\) and \(ab\le1/4\), while the family lower bound forces \(b\ge1\). Hyperfiniteness alone gives no estimates here for the sizes of the cells at prescribed scales.

**Plan.** Count descriptions of moves, including all the ways of reaching the same destination. Give a destination one ticket for each description reaching it. Number these tickets in order from zero at each destination, so that a larger count keeps all earlier tickets. Most of the tickets available near a point are common to its entire ball. One priority comparison then finds a destination for the whole ball with high probability. Section 2 supplies the Borel choice argument, Sections 3 and 4 construct the list, Section 5 proves the lower bounds for cells and Section 6 settles the height range. Section 7 lists what remains open.

**Formal verification.** The [Lean proofs](lean/README.md) cover Theorems A–D, Lemmas 1–3 and the ordinary linear profile. Both versions use the same arguments, including the horizontal blocks and the simultaneous ticket comparison. Lean checks formal statements and does not read this text.

## 2. Choosing finite labels everywhere

The probabilities in our construction concern finite sets of independent labels. We put no probability measure on \(X\). A Borel list of finite sets gives, at each point, the valid entries of a sequence of Borel maps into \(X\). Validity at each index is a Borel test. Repetitions are allowed, and a list may be empty. Existence of an entry with a Borel property is a countable union of Borel tests. We can also list the union of lists attached to the entries of another list, by using pairs of indices. Below, finite sets of group elements give such lists directly, and finite components can be listed by enumerating paths.

For a Borel graph with finite neighbor lists of this kind, take a countable basis of a Polish topology giving the Borel structure on \(X\). Color each point by the first basic open set containing it and none of its distinct neighbors. Finiteness gives existence and the list tests give a countable proper Borel coloring. Processing one color at a time and admitting points with no previously admitted neighbor gives a maximal Borel independent set.

**Lemma 1.** Fix positive integers \(N,K\). At the points of \(X\) put independent labels with a common law on a finite alphabet. For each \(x\) let \(A_x\) be an event determined by the labels on a finite set \(U_x\). Assume that the supports \(U_x\), the reverse lists \(V_y=\{x:y\in U_x\}\) and the blocks of a partition into finite blocks are given by Borel lists. Assume also that for every Borel labeling the set of \(x\) where \(A_x\) occurs is Borel. Suppose each support meets at most \(N\) supports counting indices, including itself when nonempty, and meets at most \(K\) blocks. If
\[
                         \Pr(A_x)(4N)^K<1
\]
at every \(x\), a Borel assignment of labels avoids all the events.

**Proof.** Join distinct points in the same block. Also join every point of one block to every point of another if a support meets both blocks. To list these neighbors start with the block of the point, follow the reverse lists to the events, then the supports to the sites and finally the blocks of those sites. The resulting lists are finite. Give the points integer tags by the countable coloring above. The tags are distinct within each block and within each support. Use the least tag of a block as its stage. Two blocks meeting a common support have different stages.

We process the stages in order starting at zero. At each stage keep the labels already fixed and average over fresh independent labels at the remaining sites. For an event \(A_x\) write \(p_x\) for this probability. It is defined even if a previous choice had probability zero. We will allow \(p_x\) to increase by a factor of at most \(4N\) when a block meeting \(U_x\) is processed.

Fix a block at the current stage. Only finitely many events read a label there. If we draw the labels of the block independently, the new probability \(p'_x\) for each such event has mean \(p_x\), by summing over the remaining coordinates first. Thus the violation \(E_x=\{p'_x>4Np_x\}\) has probability at most \(1/(4N)\) by Markov's inequality. When \(p_x=0\) the violation has probability zero. Each violation is independent of the collection of violations reading disjoint sets of block labels. At most \(N\) indices, including its own, share a label with it.

Here is the finite argument giving a simultaneous choice. Write \(F_T\) for avoidance of the violations in a set \(T\) of indices. For \(i\notin T\) we claim
\[
                \Pr(E_i\cap F_T)\le \Pr(F_T)/(2N).
\]
Induct on \(|T|\). Delete from \(T\) the indices sharing a block label with \(i\), leaving \(S\). If \(S\ne T\), the induction bound for \(S\) and the union bound give
\[
      \Pr(F_S)-\Pr(F_T)
        \le \sum_{j\in T\setminus S}\Pr(E_j\cap F_S)
        \le \Pr(F_S)/2 .
\]
Thus \(\Pr(F_S)\le2\Pr(F_T)\), also when \(S=T\), which includes the initial case. Independence gives
\(\Pr(E_i\cap F_T)\le\Pr(E_i)\Pr(F_S)\), proving the claim. Starting at \(F_\varnothing\) and adding one index at a time now retains positive probability. Some choice on the block satisfies all the bounds.

To make the choice Borel, enumerate all finite strings of labels, extending each by a fixed default label. Read a string at the integer tags of the points. These countably many Borel labelings realize every vector on each block and on each support. For a fixed candidate string at this stage, temporarily use it on all blocks of the stage. Each affected support meets only one of them. Both \(p_x\) and the resulting \(p'_x\) are Borel in \(x\). Indeed, group points according to the finite set of tags of their unassigned support sites. On each such Borel set, sum over the possible labels at those tags with their product probabilities. Each summand uses the event test on a Borel labeling, keeping earlier choices and using the default elsewhere.

For each block take the first string passing the tests on its reverse lists. The tests are identical from every point of the block, so this gives one Borel update for the stage. Every site keeps its label from its finite stage onward, and the final labeling is Borel. A support passes through at most \(K\) stages that affect it. Its final probability is zero or one and is bounded by \(\Pr(A_x)(4N)^K<1\), so the event fails. The same bound covers empty supports without any updates. \(\square\)

## 3. Counting lamp edits with multiplicity

Fix \(s,\epsilon\) as in Theorem A and put \(u=s/\epsilon\). We will use
\[
 \begin{aligned}
    h&=\lceil16u\rceil,\qquad m=h+2s,\qquad v=2m+1,\\
    d&=2v,\qquad r=\lceil16du\rceil .
 \end{aligned}                                                     \tag{2}
\]
Thus \(m,d=O(u)\) and \(r=O(u^2)\). The interval of lamps \([-m,m]\) stays fixed throughout this construction.

### 3.1. Descriptions of moves

For nonnegative integers \(b\le m\) and \(R\), a description in \(\mathcal D(b,R)\) consists of a height \(j\in[-b,b]\) and \(d+1\) nonnegative integer counts of sum \(R\). There is a positive and a negative count at each lamp, and one unused count for the whole description. Subtracting the negative counts from the positive counts gives a lamp configuration \(l\). The described move is \(lt^j\). In particular
\[
             |\mathcal D(b,R)|=(2b+1)\binom{d+R}{d}.
\]
Every such move has length at most \(R+4m+b\). To write the lamp part as a word, walk from zero to one end of the interval, then to the other end and back to zero, making the edits along the way. The total number of edits is at most \(R\).

**Appending a letter.** Suppose \(b+1\le m\). Right multiplication by a generator or its inverse lifts to an injection from \(\mathcal D(b,R)\) into \(\mathcal D(b+1,R+1)\). For \(t^{\pm1}\) change \(j\) by one in the indicated direction and increase the unused count by one. For \(a^{\pm1}\) increase the corresponding count at site \(j\), since \(t^ja^{\pm1}=a_j^{\pm1}t^j\). Each rule is reversible on its image. The identity can also use one step, by increasing just the unused count.

At a point \(x\), let \(w_x(y)\) be the number of descriptions in this set sending \(x\) to \(y\). Give \(y\) the tickets \((y,0),\ldots,(y,w_x(y)-1)\), with none if \(w_x(y)=0\). Write \(E_x(b,R)\) for the set of all these tickets. Its cardinality is exactly \(|\mathcal D(b,R)|\), even when several moves agree at \(x\).

### 3.2. Tickets common to a whole ball

Put
\[
 I_x=E_x(h,r),\qquad J_x=E_x(h+s,r+s),\qquad
 O_x=E_x(m,r+2s),\qquad H=|O_x|.
\]
For every \(|g|\le s\) we have
\[
                     I_x\subseteq J_{gx}\subseteq O_x.             \tag{3}
\]
Indeed append \(g^{-1}\) to the descriptions at \(x\), using unused counts to fill out the word to length \(s\). Each description reaching \(y\) gives a distinct description at \(gx\) reaching \(y\). This proves the first inclusion by comparing multiplicities. Appending \(g\) to the middle descriptions gives the second. Numbering the tickets separately at each destination makes these comparisons work simultaneously for every neighbor.

We claim that \(|I_x|\ge(1-\epsilon/4)H\). The relative loss from the height interval is \(4s/(2m+1)\le\epsilon/8\). By Pascal’s identity the difference between the outer and inner binomial coefficients is at most
\[
                   2s\binom{d+r+2s}{d-1}.
\]
Dividing by \(\binom{d+r+2s}{d}\) gives at most \(2sd/(r+2s+1)\le\epsilon/8\). The two fractional losses add to at most \(\epsilon/4\).

### 3.3. A separate estimate for random delays

The earlier proof of Theorem A chose competing centers within each horizontal orbit. We retain its local estimate, which can be useful when a set of centers is prescribed. Section 4 uses the ticket inclusions and size bound of Section 3.2.

In this subsection let \(d\) instead denote distance on a horizontal orbit, measured by the minimum total number of edits on \([-m,m]\). Suppose every point is within an integer radius \(r\ge s\) of a set \(Z\) of centers. Every finite-radius ball is finite, since each lamp count ranges over a finite interval. For \(\beta>0\) give the centers independent integer delays with \(\Pr(D_z\ge j)=e^{-\beta j}\) for nonnegative integers \(j\). At \(y\) let \(c(y)\) maximize \(\min(D_z,r)-d(y,z)\), breaking ties in a fixed order. A center within \(r\) scores at least \(-r\), so every winner is within \(2r\). Random shifts for decompositions go back, in particular, to [MPX].

**Lemma 2.** Fix \(y\). Use untruncated scores \(D_z-d(y,z)\) on the nonempty finite set \(Z\cap B_d(y,3r)\). Let \(J(y)\) be the set of centers whose score is within \(2s\) of the maximum. Then
\[
                       \mathbb E|J(y)|\le e^{\beta(2s+1)} .
\]
If all delays in \(Z\cap B_d(y,3r)\) are at most \(r\), then \(c(y')\in J(y)\) for every \(d(y,y')\le s\).

**Proof.** For a fixed \(z\), on the event \(z\in J(y)\) raise only \(D_z\) by \(2s+1\). This gives a unique winner \(z\). The map on configurations is injective, and each image has probability \(e^{-\beta(2s+1)}\) times the original probability. The images for different \(z\) are disjoint. Summing proves the estimate.

For the last assertion every potential winner at \(y'\) is within \(2r+s\le3r\) of \(y\). Without truncation in this ball every score changes by at most \(s\) between \(y\) and \(y'\). A deficit greater than \(2s\) is therefore impossible for a winner at \(y'\). \(\square\)

## 4. A Borel list of partitions

### 4.1. The cells and the height reading

Give every point \(y\) a priority array indexed by \(0,\ldots,H-1\). Take all entries at all points independently and uniformly in \(\{0,\ldots,Q-1\}\), where
\[
                     Q=1+\left\lceil4H^2/\epsilon\right\rceil .
\]
The priority of \((y,i)\) is entry \(i\) at \(y\). For each \(x\) choose a ticket of lowest priority in \(J_x\) and a middle description reaching its destination. Write \(\zeta(x)\) for that destination and \(j(x)\) for the height in the description. These are Borel choices for any Borel assignment of finite arrays. For example, list all pairs of a description and an index, score a pair by its priority if the ticket exists and by \(Q\) otherwise, and choose the first minimizer. Computing the multiplicity takes only finitely many tests of equality.

The fibers of \(\zeta\) form the partition and \(p(x)=m-j(x)\) is the height reading. For every assignment we have
\[
                   D\le 2(r+2s+4m+m),\qquad 0\le p(x)\le 2m.
\]
Indeed two points of one fiber can be joined by going to their common destination and reversing the second move.

Call a trial good at \(x\) if a ticket of \(I_x\) has strictly lower priority than every other ticket of \(O_x\). By (3) that ticket wins simultaneously at every \(gx\) with \(|g|\le s\). In particular \(\zeta(gx)=\zeta(x)\). The move from \(x\) to this destination and the move through \(gx\) have equal height by the stabilizer hypothesis. Hence
\[
                      j(x)=\chi(g)+j(gx),\qquad
                      p(gx)=p(x)+\chi(g).
\]
This proves both requirements in (1) on the same trial.

### 4.2. Failure probability and support

For fixed \(x\), the chance of a repeated priority in \(O_x\) is at most \(H^2/Q\le\epsilon/4\), by summing over ordered pairs of distinct tickets. The priority coordinates are independent even for distinct tickets at the same point. Swapping two coordinates shows that each ticket has the same probability of being the strict minimum. The total chance of a strict minimum outside \(I_x\) is at most \(1-|I_x|/H\le\epsilon/4\). Thus the failure probability is at most \(\epsilon/2\).

Take \(M\) independent copies and let \(F_x\) count trials that are not good at \(x\). Give each site the common finite alphabet of all \(M\) priority arrays. Let \(A_x\) be the event \(F_x>\epsilon M\). The elementary exponential moment bound gives
\[
    \mathbb E\,2^{F_x}\le (1+\epsilon/2)^M,\qquad
    \Pr(A_x)\le\exp(-\epsilon M/6),
\]
since \(\log2-1/2>1/6\).

Take \(U_x\) to be the destinations of the outer descriptions from \(x\). Each such support has at most \(H\) points. Inverting the same moves lists at most \(H\) supports containing any given site. Hence \(N=H^2\) works in Lemma 1. The finite enumerations are Borel and the tests on any Borel labeling are Borel by the same finite comparisons as in Section 4.1.

### 4.3. The horizontal blocks

We need a Borel partition into finite blocks such that each horizontal box of a given radius \(R\) meets at most two blocks. The following is the box version of the enlargement argument of [CJMST, Lemmas 4.5 and 4.7, Corollary 4.6 and Theorem 4.8(a)]. We give details to handle stabilizers and to make the Borel choices explicit.

Write \(x\sim_b y\) when one can get from \(x\) to \(y\) by editing the lamps on \([-m,m]\) by at most \(b\) per site. This symmetric relation has finite sections and the radii add under composition. Write \(N_b(Y)\) for the union of these boxes about the points of \(Y\). Fix \(t=2R\).

**Covers with a fixed number of colors.** For any integer \(a\ge1\) let \(q=6a+1\), \(L(a)=4q\) and \(J(a)=2a+L(a)\). Take a maximal Borel set of markers no two distinct members of which are related by \(\sim_{L(a)}\). Such markers exist by Section 2. Each point has a move to a marker with every coefficient in \([-4q,4q]\). Record the floor of each coefficient divided by \(q\). These color vectors belong to the same finite set \(\{-4,\ldots,4\}^v\) for all \(a\).

For each color take the Borel set \(A\) of points admitting such a move of that color and choose one of its target markers \(p(x)\) by finite enumeration. The sets cover \(X\). If \(x,y\in A\) and \(x\sim_{6a} y\), then \(p(x)=p(y)\). Indeed the two recorded moves differ by at most \(6a\) at each lamp. Composing the reverse of the first, a move from \(x\) to \(y\), and the second gives a move between the markers of size at most \(12a\le L(a)\) per lamp.

**Enlargement.** Put \(b_0=0,\ a_n=b_n+4t+1,\ b_{n+1}=b_n+2J(a_n)\), and make the preceding covers at scales \(a_n\). Fix one color for a moment and write \(A_n,p_n\) for its sets and marker maps. At level \(n\) enlarge a set \(Y\) to
\[
      Y\ \cup\ N_{2a_n}\{w\in A_n:p_n(w)\in N_{J(a_n)}(Y)\}.
\]
Every added point is within \(2J(a_n)\) of \(Y\). Start from \(A_k\) and apply these operations at levels \(k-1,k-2,\ldots,0\) in this order. The resulting \(U_k\) lies in \(N_{b_k}(A_k)\).

If \(n<k,\ x\in U_n\) and \(N_{4t}(\{x\})\) meets \(U_k\), then the whole box \(N_{4t}(\{x\})\) lies in \(U_k\). To see this take \(w\in A_n\) within \(b_n\) of \(x\). At the end of the level \(n\) enlargement for \(U_k\), some point \(u\) within \(4t+b_n\) of \(x\) was already present, since later enlargements move at most \(b_n\). Thus \(w\sim_{2a_n}u\). If \(u\) was present before this operation then \(p_n(w)\) was within \(J(a_n)\) of the earlier set. Otherwise \(u\) was added from a point \(w'\in A_n\) within \(2a_n\) of \(u\). Then \(p_n(w')=p_n(w)\), so in both cases the level \(n\) operation includes the entire \(2a_n\) box about \(w\). This contains the required box.

**A partition.** Denote the enlarged sets by \(U_{n,i}\), restoring the color \(i\). Each point belongs to one of these sets at every level. Let \(i(x)\) be the least color for which \(x\in U_{n,i(x)}\) infinitely often. This is a Borel choice from a fixed finite set. If \(x\sim_{4t}y\), any color recurring at \(x\) recurs at \(y\), since each visit after the first includes the whole box about \(x\) by the preceding paragraph. By symmetry \(i(x)=i(y)\). Thus the sets
\[
                   V_n=\{x:x\in U_{n,i(x)}\}
\]
cover \(X\) and have the same containment property.

Mark \(x\) red if some \(V_n\) meets the radius-\(t\) box about \(x\) without containing it. Choose the first such \(n\). Otherwise mark \(x\) blue and choose the first \(n\) whose set meets the box. Points \(x\sim_t y\) of the same mark choose the same index. For blue points each chosen set contains both points, so use minimality. If red points chose indices \(n<k\), take a point of \(V_n\) in the first box. It would have points of \(V_k\) and of its complement within distance \(3t\), contrary to containment.

For the chosen index \(n\) select a point of the original set \(A_{n,i(x)}\) within \(t+b_n\) of \(x\) and take its marker. Points of the same mark within distance \(t\) have the same color and index. Their selected points are within \(3t+2b_n\le6a_n\) of each other, so their markers agree. Take the fibers of the mark, index and marker as blocks. Each block lies in the finite box of radius \(t+b_n+L(a_n)\) about its marker. All the choices are Borel by countable search and we list the block by enumerating group moves and testing equality of the three labels. Each box of radius \(R\) meets at most one block of each mark, as required.

### 4.4. The size of the list

All destinations from a fixed height \(j\in[-m,m]\) lie in the horizontal box of radius \(r+2s\) about \(t^j x\). With the preceding blocks we can take \(K=2(2m+1)=d\) in Lemma 1. Put
\[
                  M=\left\lfloor
                   6K\log(4N)/\epsilon\right\rfloor+1.
\]
Then \(\Pr(A_x)(4N)^K<1\). The Borel assignment given by Lemma 1 works at every \(x\), so at least \((1-\epsilon)M\) of the partitions and their height readings satisfy (1).

Here \(m\le18u,\ d\le74u,\ r\le1185u^2\) and \(d+r+2s\le2048u^2\) by (2) and \(u\ge1\). The description count gives \(H\le(d+r+2s)^{d+1}\). Since \(\log(2048u^2)\le13\log(u+1)\), we get \(\log(4N)\le2000u\log(u+1)\). Substitution gives the bounds in Theorem A, for instance with \(C=10^6\).

For Theorem B take \(\epsilon=1/2\). In each partition retain only the points \(x\) for which \(B(x,s)\) is in their cell. The test is Borel and the retained domains cover \(X\). If two retained points of the same partition are at distance at most \(s\), they have the same destination. The retained parts of distinct cells are therefore more than \(s\) apart. \(\square\)

## 5. Lower bounds on a free orbit

Fix one free orbit. After choosing an origin we identify it with \(W\), so that \(\rho(x,y)=|yx^{-1}|\). None of the arguments in this section use Borel regularity.

### 5.1. How many families?

Let \(n=\lceil s/3\rceil\) and vary just the lamps \(0,\ldots,n-1\) at height zero. This gives a copy of \(\mathbb Z^n\). Its sup norm distance is bounded above by \(\rho\). Adding one to every lamp in any subset of these \(n\) sites costs at most
\[
                       2(n-1)+n=3n-2\le s
\]
by a trip to the last site and back. The reverse moves have the same bound.

Put \(d=\lfloor D\rfloor\) and \(H=2d+1\). At every lattice vertex \(x\) of \([0,H]^n\) choose a covering family and its cell. Use one fixed representative \(y\) per cell, possibly outside the cube. Write \(y=lt^q\) and read coordinate \(i\) of the representative as \(r_i(y)=l(q+i)\). Indeed, the lamp at \(i\) in \(xy^{-1}\) is \(x_i-r_i(y)\), so
\[
                          |x_i-r_i(y)|\le d .
\]
Label the vertex by the largest \(i+1\) for which \(r_i(y)\le d\), using zero when there is no such \(i\). Each lower face \(x_i=0\) excludes label zero. The upper face \(x_i=H\) excludes label \(i+1\).

We show by induction that an odd number of grid simplices carry all \(n+1\) labels. To form the grid start with a point. At each new coordinate stack unit prisms above the preceding grid. Over an ordered simplex \(v_0,\ldots,v_j\) take the simplices
\[
       v_0^-,\ldots,v_i^-,v_i^+,\ldots,v_j^+
                       \qquad (0\le i\le j),
\]
where the signs denote the bottom and top copies. Vertices in the displayed order increase coordinatewise, with total change at most one in each coordinate. The subdivision agrees on adjacent prisms. Indeed, deleting a vertex other than one of the two copies of \(v_i\) gives the same construction over a face of the original simplex. Deleting one of the two copies gives a face shared with the preceding or following simplex, except for the top and bottom faces at the ends. Consequently interior facets occur twice and boundary facets once.

The single vertex in dimension zero has label zero, starting the induction. In dimension \(n\ge1\), count incidences with facets carrying exactly \(0,\ldots,n-1\). A fully labeled simplex contributes one. A simplex missing label \(n\) but carrying all the other labels has one repeated label and contributes two. All others contribute zero. Modulo two only boundary facets matter. Each lower face misses zero and each upper face except \(x_{n-1}=H\) misses a required label. On \(x_{n-1}=H\) label \(n\) is absent and the remaining face conditions are precisely those in dimension \(n-1\). The count there is odd by induction.

In a fully labeled simplex any two vertices differ, up to sign, by the indicator of a subset of sites. Their distance is at most \(s\). If they used the same family, separation would give the same cell, the same representative and hence the same label. The \(n+1\) vertices therefore require \(n+1\) distinct families.

**A matching ordinary cover.** We give the upper bound on this single orbit. Divide the heights into strips \([js,js+s-1]\) for \(j\in\mathbb Z\), using two colors for the parity of \(j\). Distinct strips of one parity are more than \(s\) apart. In one strip move each \(x\) to \(x'=t^{js-\chi(x)}x\) at the bottom height. If \(y=gx\) in the same strip and \(|g|\le s\), then
\[
           y'(x')^{-1}=t^{js-\chi(y)}g\,t^{\chi(x)-js}.
\]
This element has height zero. Each lamp edit in the word for \(g\) occurs at a site within \(s\) of zero before shifting by \(js-\chi(y)\). Thus the normalized lamp configurations agree outside \([-2s,2s]\) and differ by at most \(s\) in total absolute value.

Let \(v=4s+1\) and \(L=(v+1)s\). For each \(0\le i\le v\), delete from each of the \(v\) integer coordinate lines all the intervals
\[
              [hL+is,hL+is+s-1]\qquad(h\in\mathbb Z).
\]
Each coordinate excludes exactly one choice of \(i\). Thus some common choice survives at every point. For fixed strip parity and \(i\), group surviving points by strip, by all the outside normalized lamps and by the surviving interval in each inside coordinate. Two points at distance at most \(s\) in this family lie in one cell, since distinct surviving intervals have distance at least \(s+1\).

Within one cell the normalized lamps differ by at most \(vL\) in total. A tour of the sites and back costs at most \(8s\) shifts, and normalization at both ends costs at most \(2s\) more. The resulting \(2(v+1)\) families have diameter at most \(vL+10s=O(s^3)\). This proves the claimed linear order when any finite diameter is allowed. The construction uses the chosen origin to define the strips and read individual lamp values.

### 5.2. A diameter estimate from probability measures

We write \(\|\mu-\nu\|_{\mathrm{TV}}\) for half the sum of the absolute differences of the masses. The following argument converts control on an orbit into estimates for single lamp coordinates.

**Lemma 3.** Suppose that to each \(x\in W\) we assign a probability measure \(\lambda_x\) supported on \(B(x,R)\). Let \(b\ge1\) be an integer and \(0<\eta\le1/2\). If
\[
           \rho(x,y)\le b\quad\Longrightarrow\quad
           \|\lambda_x-\lambda_y\|_{\mathrm{TV}}\le\eta ,
\]
then \(R\ge(b/\eta)^2/576\).

**Proof.** We first record the finite sets used for averaging. For any finite \(T\subset W\) containing \(1\) and \(0<\delta<1\) there are nonempty finite \(L_0,Q,U\subset W\) with
\[
     |L_0|\ge (1-\delta)|U|,\qquad
     L_0g^{-1}\subseteq Q,\qquad Qg\subseteq U\qquad(g\in T).
\]
In particular \(L_0\subseteq Q\subseteq U\). We will also use this fact in Section 6.

To see it, take a finite set \(S\) of commuting increments. Products of powers of its elements with exponents from \(0\) to \(r\) form a set \(B_r\) of size at most \((r+1)^{|S|}\). We have \(B_r S\subseteq B_{r+1}\). For some \(r\),
\[
                  |B_r|\ge(1-\delta/2)|B_{r+1}|,
\]
since the reverse strict inequalities at every step would force exponential growth.

Put \(R_0=T^{-1}T\). Apply this observation first to the powers \(t^{\chi(g)}\), \(g\in R_0\), obtaining consecutive sets \(I,J\) of powers of \(t\). For \(i\in I\), \(g\in R_0\) the corrections
\[
                       ig(it^{\chi(g)})^{-1}
\]
have height zero and hence commute. Apply the observation to them to obtain consecutive lamp sets \(B,C\). Then \(L_0=BI\) and \(U=CJ\) satisfy \(L_0 R_0\subseteq U\) by the displayed factorization. Each product has unique lamp and height factors, giving \(|L_0|/|U|\ge(1-\delta/2)^2\). Take \(Q=L_0 T^{-1}\).

Now put \(l=\lfloor1/(2\eta)\rfloor\) and \(k=\lceil bl/3\rceil\). Since \(1/(2\eta)\ge1\), we have \(l\ge1/(4\eta)\) and \(l\eta\le1/2\). For \(0\le j<k\) let \(g_j=a_j^k\). This costs at most \(2j+k\le 3k-2\le bl\) moves. Write \(c_j(w)\) for the absolute value of lamp \(j\) of \(w\), and put
\[
               m_j(x)=\sum_z\lambda_x(z)c_j(xz^{-1}).
\]
These are finite sums. Since absolute lamp sum is bounded by word length, \(\sum_{j<k}m_j(x)\le R\).

We claim \(m_j(x)+m_j(g_jx)\ge k/2\). For fixed \(x,j\) test both laws against
\[
                f(z)=\min\{k,c_j(g_jxz^{-1})\}.
\]
The edit adds \(k\) at \(j\), so \(c_j(xz^{-1})+f(z)\ge k\). The averages of a test in \([0,k]\) differ by at most \(k\) times total variation, as one sees by subtracting \(k/2\) from the test. Splitting the word for \(g_j\) into \(l\) parts of length at most \(b\) therefore gives
\[
       k\le m_j(x)+\lambda_x(f)
         \le m_j(x)+m_j(g_jx)+kl\eta .
\]
This proves the claim.

Use the finite sets above for \(T=\{1,g_0,\ldots,g_{k-1}\}\). For \(a\in L_0\) both maps \(a\mapsto a\) and \(a\mapsto ag_j^{-1}\) are injections into \(U\). Sum the claim at \(x=a^{-1}\) and then over the \(k\) lamps. We get
\[
     |L_0|k^2/2 \le 2\sum_{a\in U}\sum_{j<k}m_j(a^{-1})\le 2|U|R .
\]
Thus \(4R\ge(1-\delta)k^2\) for every \(0<\delta<1\). Since \(k\ge b/(12\eta)\), the result follows. \(\square\)

For Theorem C use \(b=s\), \(\eta=\epsilon\) and choose a representative of each cell in each partition. In \(m_j(x)\) average over the list, taking \(z\) to be the representative of \(x\)'s cell. The sum of the \(m_j(x)\) is at most \(D\). Across each of the \(l\) steps above, at most an \(\epsilon\) fraction of indices change representative. Thus at least half of the indices give the same representative at both ends. Each such index contributes at least \(k\) to the sum of the two lamp costs before averaging. This gives the same paired bound, so the same finite sum proves Theorem C.

### 5.3. Arbitrary covers

Suppose \(M\) families give a cover as in Theorem B. We will put most of a probability measure near families whose cell representatives persist under a short move. Choose a representative in each nonempty cell. Write \(L_1=\log(2M)\ge1/2\) and let \(d_i(x)\) be the distance from \(x\) to the union of family \(i\), capped at \(s+1\). Use \(s+1\) for an empty family. Set
\[
   w_i(x)=
   \begin{cases}
     \exp(-8L_1d_i(x)/s),& d_i(x)\le s/2,\\
     0,&d_i(x)>s/2,
   \end{cases}
   \qquad Z(x)=\sum_i w_i(x).
\]
The covering gives \(Z(x)\ge1\). When \(w_i(x)>0\), take a nearest point of the family and put mass \(w_i(x)/Z(x)\) at the representative of its cell. This defines a probability \(\lambda_x\) supported in \(B(x,D+s/2)\).

Put \(b=\lfloor s/(32L_1)\rfloor\). For \(\rho(x,y)\le b\), assume by symmetry that \(Z(x)\ge Z(y)\). If \(d_i(x)\le s/4\), then \(d_i(y)\le d_i(x)+b\le s/2\). The two nearest points are at distance at most \(2d_i(x)+2b\le s\), so they give the same representative. Also
\[
         \frac{w_i(y)}{Z(y)}\ge
           e^{-1/4}\frac{w_i(x)}{Z(x)}
           \ge \frac34\frac{w_i(x)}{Z(x)} .
\]
If \(d_i(x)>s/4\), the mass from this family at \(x\) is at most \(e^{-2L_1}\le1/(4M)\). On any set the excess of \(\lambda_x\) over \(\lambda_y\) is therefore at most \(1/4\) from the first group of families and at most \(1/4\) from the second. Taking the set of \(z\) with \(\lambda_x(z)>\lambda_y(z)\) bounds the total variation by \(1/2\).

Lemma 3 with \(\eta=1/2\) gives \(b^2\le144(D+s/2)\) for \(b\ge1\), and this holds also for \(b=0\). Since \(s/L_1<32(b+1)\) and \(1\le s\), we obtain
\[
      (s/L_1)^2\le 2048(b^2+1)\le 600000(D+s/2).
\]
This completes Theorem B. \(\square\)

## 6. The exact range of majority clocks

We call each bounded height function in the second line of (1) a clock. Theorem A constructs clocks with range of order \(s/\epsilon\). We now prove Theorem D, including the borderline case.

### 6.1. Overlapping intervals

On any \(t\)-orbit write one clock as \(f(n)=p(t^n x)\). Call \(n\) good for this clock on the line if
\[
                f(n+r)=f(n)+r\qquad (|r|\le s).
\]
If the full second line of (1) holds at \(t^n x\), then \(n\) is good. A good position requires \(s\le f(n)\le P-1-s\), so on a nonempty space we must have \(P\ge2s+1\).

Two good positions at distance at most \(2s\) give overlapping intervals on each of which \(f(k)-k\) is constant. These offsets agree on the overlap and every intermediate position is good.

In any interval of \(P\) consecutive positions, if all good positions have the same offset, their values are distinct in \([s,P-1-s]\). Otherwise let \(j\) be the first good position whose offset differs from that of the first good position. Then \(j\) is more than \(2s\) steps from the first one. The \(2s\) positions just before \(j\) are all bad, since any good one would have to share both offsets. In either case at most \(P-2s\) positions are good. Counting pairs of a position and a good clock on such an interval gives
\[
                  (1-\epsilon)MP\le M(P-2s).
\]
This proves the necessary inequality.

On the height line take the \(P\) clocks
\[
              f_i(n)=(n+i)\bmod P,\qquad 0\le i<P,
\]
using representatives \(0,\ldots,P-1\). At every \(n\) exactly \(P-2s\) start in the safe interval \([s,P-1-s]\) and give correct increments for all moves of length at most \(s\). This proves sufficiency there. Their pointwise average is the constant \((P-1)/2\). Even at the optimal range the average can lose all height information.

### 6.2. Equality forces a period

If \(\epsilon P=2s\), the counting inequality is an equality on every interval. Each clock individually must therefore have exactly \(P-2s\) good positions on every interval of length \(P\). Subtract the counts on two successive intervals. For each clock the indicator of being good on the line is invariant under \(t^P\).

On \(\{0,1\}^W\) take the fair product measure \(\mu\) and the action \((gx)(w)=x(wg)\). Each group element permutes the coordinates and preserves the measure. A Borel set \(A\) invariant under infinitely many group elements has measure zero or one. Indeed, approximate it within \(\alpha>0\) in measure by a cylinder \(C\) on finitely many coordinates. Such approximations exist since the cylinder algebra generates the Borel sets and the sets admitting arbitrarily close approximations form a sigma algebra by continuity of measure. Choose \(g\) preserving \(A\) so that the coordinates of \(C\) and \(g^{-1}C\) are disjoint. Only finitely many choices can give an overlap. Independence gives \(\mu(C\cap g^{-1}C)=\mu(C)^2\), so
\[
                     |\mu(A)-\mu(A)^2|\le 4\alpha .
\]
Let \(\alpha\) decrease to zero.

Every nonidentity element \(g\) has infinite order, by height if \(\chi(g)\ne0\) and by the integer lamp values otherwise. Its fixed set is invariant under every power of \(g\), and has measure less than one since the coordinates at \(1\) and \(g\) can disagree. The fixed set is therefore null. Removing all these countably many fixed sets leaves a free invariant Borel set of full measure.

On this free action, fix one clock and consider the Borel set where position zero is good on the line. At equality it is invariant under \(t^P\) and hence is null or conull. Intersecting all \(t\)-translates of whichever set has full measure, the good set or its complement, gives a line on which every position is good or every position is bad. Neither is compatible with the exact count \(0<P-2s<P\). Thus equality cannot suffice for all actions.

### 6.3. Every strict inequality suffices

Suppose \(\epsilon P>2s\). Choose \(0<\delta\le1/2\) small enough that
\[
                  (1-\delta)(1-2s/P)\ge 1-\epsilon .
\]
We need clocks of arbitrary finite range that succeed on a fraction \(1-\delta\) of their list. This follows from Theorem A. Here is a direct construction using only the finite sets in Section 5.2 and Borel coloring.

Take \(T=\{g:|g|\le s\}\) and \(L_0,Q,U\) as there. Give the points of \(X\) finitely many Borel colors distinguishing the distinct points of every \(Ux\). Indeed, join distinct points related by a move in \(UU^{-1}\). This graph has degree at most \(|U|^2\). Start with a countable proper coloring as in Section 2. Process its color classes in order, giving each point the first of \(|U|^2+1\) colors unused by its neighbors. The points of each class can be processed simultaneously.

For \(V\subseteq U\) and \(x\in X\), count the addresses \(v\in V\) giving each color at \(vx\). For a color occurring \(h\) times take the pairs of this color with the integers \(1,\ldots,h\). Call the resulting set \(F(V,x)\). It has size \(|V|\), even when several addresses give the same point. For every \(g\in T\) we have
\[
                   F(L_0,x)\subseteq F(Q,gx)\subseteq F(U,x).
\]
Indeed, the injections \(a\mapsto ag^{-1}\) from \(L_0\) to \(Q\) and \(a\mapsto ag\) from \(Q\) to \(U\) preserve the points being counted.

Use one clock for each total order of all color and integer pairs with integers from \(1\) to \(|U|\). For a given order select the first pair of \(F(Q,x)\). Choose an address \(a(x)\in Q\) giving its color, using a fixed order on \(Q\). Put
\[
                 p(x)=\max_{a\in Q}|\chi(a)|-\chi(a(x)).
\]
These clocks are Borel by finite tests. At each \(x\), the first pair of \(F(U,x)\) lies in \(F(L_0,x)\) for a fraction \(|L_0|/|U|\ge1-\delta\) of the orders, by symmetry. For any such order the selected pair is the same at every \(gx\), \(g\in T\). The chosen points all lie in \(Ux\) and have the same color, so \(a(gx)gx=a(x)x\). The stabilizer hypothesis gives \(\chi(a(gx))+\chi(g)=\chi(a(x))\). This is precisely the required increment for \(p\).

Finally replace each resulting clock \(p\) by the \(P\) clocks \((p+i)\bmod P\), \(0\le i<P\). Whenever \(p\) gives all the required increments at \(x\), exactly \(P-2s\) shifts start in the safe interval at \(x\). For each such shift every increment lies in \([-s,s]\) and causes no wrap around the endpoints. The displayed inequality at the start of this section proves the required fraction, completing Theorem D. \(\square\)

## 7. Scope

For Borel covers on all free actions there remains a gap between the linear lower bound and the \(O(s^2\log(s+1))\) upper bound on the number of families. For lists protecting a fixed positive majority at every point the diameter question has a matching answer. For ordinary covers by polynomially many families the bounds on diameter still differ by a logarithmic factor squared. The partitions are constructed separately at each scale. No nesting or eventual agreement of a selected sequence of clocks follows from the pointwise counts alone.

## References

[BD] G. Bell and A. Dranishnikov. [*Asymptotic Dimension*](https://arxiv.org/pdf/math/0703766#page=44). Theorem 101.

[CJMST] Clinton T. Conley, Steve C. Jackson, Andrew S. Marks, Brandon Seward and Robin D. Tucker-Drob. [*Borel asymptotic dimension and hyperfinite equivalence relations*](https://arxiv.org/abs/2009.06721v3). Lemmas 4.5 and 4.7, Corollary 4.6 and Theorem 4.8(a).

[D] Trevor Davila. [*Infinite dimensional coarse geometry of groups and spaces*](https://ufdcimages.uflib.ufl.edu/UF/E0/05/64/17/00001/Davila_T.pdf#page=28). PhD dissertation, University of Florida, 2020, Chapter 4.

[DS] Alexander Dranishnikov and Mark Sapir. [*On the dimension growth of groups*](https://arxiv.org/pdf/1008.3868v4#page=20). Definition 1.2, Theorem 6.12, Corollary 6.13 and Question 6.14.

[DS2] Alexander Dranishnikov and Mark Sapir. [*Corrigendum to “On the dimension growth of groups”*](https://doi.org/10.1016/j.jalgebra.2012.07.048). Journal of Algebra **370** (2012), 407–409. Theorem 1.7.

[GMRS] Jan Grebík, Andrew S. Marks, Václav Rozhoň and Forte Shinko. [*Borel dimension growth and hyperfiniteness*](https://arxiv.org/abs/2608.22565v1). Definition 2.2, Theorem C and Conjecture F.

[MPX] Gary L. Miller, Richard Peng and Shen Chen Xu. [*Parallel Graph Decompositions Using Random Shifts*](https://arxiv.org/abs/1307.3692).

[RW] RayjunWang. [*The Weiss problem in Lean*](https://github.com/RayjunWang/weiss-problem/tree/783879fd5200cac5414be1d744ae9bbae8bfe975). Lean proof, 31 December 2026, theorem `FOne.polynomial_F_one` in the file `FOne/Theorem.lean`.

[ZW] Jingming Zhu and Yan Wu. [*Asymptotic property C of the wreath product \(\mathbb Z\wr\mathbb Z\)*](https://arxiv.org/abs/1607.07599v4). Groups, Geometry, and Dynamics **17** (2023), 601–612. Lemma 3.1.
