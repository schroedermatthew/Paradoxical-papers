The goal is truth, not credit.

# Invariant choices, random averaging and smoothness

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*1 January 2027*

## Abstract

At each time a point forbids a small fraction of a finite alphabet. On an amenable group action, choosing symbols with eventual agreement on related pairs and infinitely many successes somewhere in every orbit is equivalent to hyperfiniteness. RayjunWang proved on 31 December 2026 that all these actions are hyperfinite, so such a choice always exists. Requiring agreement at every time characterizes smoothness, even if we allow countably many attempts and menus of any prescribed finite sizes. A second characterization concerns random averaging of probability rows witnessing Borel amenability. On a nonsmooth Borel amenable relation one witness defeats every averaging scheme whose expected weights are tight on each class. This holds for every nondecreasing loss positive away from zero, however rapidly it tends to zero.

## 1. Two agreements

Let \(E\) be a countable Borel equivalence relation on a standard Borel space \(X\). It is **smooth** if a Borel map into a standard Borel space classifies its classes by equality. It is **hyperfinite** if it has an increasing exhaustion by Borel equivalence relations with finite classes. We will use Borel maps \(T_i:X\to X\), starting with the identity at \(i=1\), which enumerate each class with repetitions allowed. For sums keep only first occurrences. Such maps exist by Borel enumeration [K, Theorem 3.4].

A **list problem** has a finite nonempty alphabet \(D_n\) at each time \(n\ge1\) and a Borel set of forbidden symbols \(W_n(x)\subseteq D_n\) with
\[
                         |W_n(x)|\le 2^{-n}|D_n|.
\]
A Borel answer \(s(x)\in\prod_nD_n\) succeeds on a class if for some one point \(x\) of the class we have \(s_n(x)\notin W_n(x)\) infinitely often. It is invariant if its values are equal on related pairs, and coherent if they agree eventually on each related pair.

**Theorem A.** If \(E\) comes from a Borel action of a countable amenable group, then \(E\) is hyperfinite if and only if every list problem has a coherent answer succeeding on every class.

Weiss asked whether \(E\) is hyperfinite for all these actions. RayjunWang proved on 31 December 2026 that it is [W]. So both conditions in Theorem A always hold, and every list problem on such a relation has a coherent answer.

**Theorem B.** Fix any sequence of positive integers \(k_n\). For an arbitrary countable Borel equivalence relation the following are equivalent.

1. \(E\) is smooth.
2. Every list problem has an invariant answer succeeding on every class.
3. Every list problem admits countably many invariant Borel menus \(M^j_n(x)\subseteq D_n\) of size at most \(k_n\) such that on each class there exist \(j\) and a point \(x\) with
\[
                  M^j_n(x)\setminus W_n(x)\ne\varnothing
                         \quad\text{infinitely often}.
\]

In the third condition the point is free to use any member of the menu. Only the menu has to be invariant. The bounds \(k_n\) are fixed before the alphabets are chosen. In Sections 4 and 5 we replace the symbols by random mixtures of probability rows and prove a further smoothness criterion.

**Formal verification.** The Lean proofs of Lemma 1, Theorems A–C and the binary example follow the arguments below. For A we use the right Følner criterion as the definition of amenability. For B and C the proofs include class enumeration and the selector form of the Glimm–Effros dichotomy for countable Borel relations. Lean checks the formal statements and proofs. Comparing them with the text requires a reader.

## 2. Keeping earlier mergers

Take an increasing finite exhaustion \(S_n\) of the acting group \(G\) with \(1_G\in S_n\). Set \(L_0=\{1_G\}\). At stage \(n\), put \(T_n=\{1_G\}\cup L_{n-1}S_n\). Suppose we are given a finite family of Borel partitions \(P_{n,a}\), indexed by \(a\in D_n\), with the following common bound. For a finite \(B_n\), each cell containing \(u\) is contained in \(B_n u\). Set
\[
                      L_n=\{1_G\}\cup L_{n-1}^{-1} B_n L_{n-1}.
\]
Call \(a\) bad at \(x\) if \(T_nx\) fails to lie in a single cell of \(P_{n,a}\). Let \(W_n(x)\) list the bad indices. Everything so far is fixed before choosing \(s\).

**Lemma 1.** Suppose \(s\) is Borel, eventually equal on orbit pairs, and in each orbit some \(x\) receives a good index infinitely often. Then \(E\) is hyperfinite.

**Proof.** Begin with equality \(F_0\). Given \(F_{n-1}\), let \(r_{n-1}(y)\) be the least member of its class in a fixed Borel linear order. Inductively \(F_{n-1}[y]\subseteq L_{n-1}y\), so this choice is a finite Borel search. Define \(y\,F_n\,z\) by the conjunction of two tests.

- The tails \(s_{\ge n}(y)\) and \(s_{\ge n}(z)\) agree.
- The representatives \(r_{n-1}(y)\) and \(r_{n-1}(z)\) lie in the same cell of \(P_{n,s_n(y)}\).

The first test ensures the partition in the second is common to both points. These are Borel equivalence relations, since the second test is equality of cells within each fixed tail. A previous class has a single representative and already agrees on this tail. Thus \(F_{n-1}\subseteq F_n\). Passing from \(y\) to its representative, then to the other representative and back to \(z\), shows \(F_n[y]\subseteq L_n y\). In particular every class is finite and contained in one orbit.

Fix \(y\,E\,z\). Take a point \(x\) of this orbit succeeding infinitely often. Eventually \(y,z\in S_nx\), and their tails agree. Choose any later successful stage for \(x\). Both representatives then lie in \(T_nx\), hence in a single cell of the partition indexed by \(s_n(x)\). Here we choose the stage after the last disagreement among all three sequences at \(x,y,z\). Thus \(y\,F_n\,z\). This proves the lemma. \(\square\)

**Proof of Theorem A.** Fix a finite \(T\subset G\) containing \(1_G\) and \(0<\epsilon<1\). We construct a finite family of partitions with a common finite displacement bound such that for every \(x\), at most an \(\epsilon\)-fraction fail to contain \(Tx\) in one cell. This is a direct finite version of the random partition method in [ET].

Take a nonempty finite right Følner set \(Q\) such that
\[
               \sum_{t\in T}|Q\mathbin{\triangle}Qt|<\epsilon |Q|.
\]
Choose a finite Borel coloring \(\kappa\) separating distinct points of \(QTx\) for every \(x\). Indeed, join distinct points related by \((QT)(QT)^{-1}\). Write \(V=QT\). There are at most \(d=|V|^2\) possible neighbors, including repetitions and the point itself. Take a compatible Polish topology with a countable basis. The index of the first basic neighborhood containing the point and excluding its distinct neighbors is a Borel proper coloring. Start with the same provisional color everywhere. Process these independent sets in order, giving each point a permanent color from a palette of \(d+1\) that avoids all current colors of its possible neighbors. The later endpoint of each edge avoids the permanent color of the earlier one.

Write \(a_u(v)=|\{g\in Q:gu=v\}|\). At \(u\) form the set of labels
\[
             A_u=\{(\kappa(v),j):v\in Qu,\ 1\le j\le a_u(v)\}.
\]
It has exactly \(|Q|\) labels, including when some group elements act identically at \(u\). Index the partitions by **all permutations** of the finite label alphabet. For a permutation \(\pi\), let \(p_\pi(u)\in Qu\) be the point underlying the first label of \(A_u\) in that order. Use equality of \(p_\pi\) as the partition. Its cell at \(u\) lies in \(Q^{-1}Q u\).

For \(t\in T\) put \(I=Q\cap Qt\) and \(U=Q\cup Qt\). Make label sets \(A(I)\) and \(A(U)\) by the same rule at \(x\) using those group sets. Allow serial numbers up to \(|QT|\) throughout. Counting the occurrences of each color gives
\[
       A(I)\subseteq A_x\cap A_{tx},\qquad
       A_x\cup A_{tx}\subseteq A(U),\qquad
       |A(I)|=|I|,\quad |A(U)|=|U|.
\]
If the first label of \(A(U)\) lies in \(A(I)\), it wins in both smaller lists and names the same point because the coloring separates \(QTx\). Every label of \(A(U)\) comes first equally often, by swapping any two labels. Consequently
\[
 \Pr[p_\pi(x)\ne p_\pi(tx)]
 \le \frac{|U|-|I|}{|U|}
 \le \frac{|Q\mathbin{\triangle}Qt|}{|Q|}.
\]

Summing over \(t\) proves the claim. There is no freeness assumption.

Apply this construction to \(T_n\) with \(\epsilon=2^{-n}\) at each stage of Lemma 1. The forbidden lists now obey the given size bounds. A coherent answer succeeding on every orbit gives hyperfiniteness by that lemma.

Conversely, suppose \(E=\bigcup_j H_j\) with \(H_j\) increasing finite Borel equivalence relations and \(H_0\) equality. For each \(n\ge1\) let \(j_n(x)\) be the largest \(j<n\) with \(|H_j[x]|<2^n\). Choose the first symbol outside the union of \(W_n(y)\) over \(y\in H_{j_n(x)}[x]\). The size inequality ensures a choice. For the size test it suffices to ask whether fewer than \(2^n\) group elements send \(x\) onto a set covering this class. This is a countable union of countable intersections of Borel tests. Avoidance is also a countable intersection, over all group elements sending \(x\) into the class.

For \(x\,H_k\,y\), the class at level \(k\) eventually qualifies for both. All later classes coincide for these two points, so their maximal qualifying indices and outputs then agree. This gives coherent choices succeeding at every point at every time. \(\square\)

## 3. Why countably many invariant menus can fail

**Proof of Theorem B.** If \(E\) is smooth, choose a Borel representative of each class [K, Proposition 3.12]. At time \(n\) avoid the lists of the first \(n\) points in the enumeration from that representative. They occupy at most the fraction \(n2^{-n}<1\). The first available symbol gives an invariant answer eventually succeeding at every point. Singletons give the required menus.

For the converse put \(|D_n|=n k_n 2^n\) and let \(Z_n\) consist of all \(n k_n\)-element subsets of \(D_n\). On \(Z=\prod_n Z_n\) take eventual equality and use the lists \(W_n(z)=z_n\). We show that countably many invariant Borel menus fail simultaneously on a class.

Let \(\mathcal M\) consist of all sequences of menus of sizes at most \(k_n\). Use a finer topology on \(Z\). A basic open set fixes a prefix of length \(l\) and a finite \(F\subseteq\mathcal M\) of size at most \(l+1\). At every \(n>l\) require
\[
                           z_n\supseteq\bigcup_{m\in F}m_n .
\]
These sets are nonempty by the choice of \(Z_n\). At a point of an intersection extend the prefix far enough to permit the union of the requirements. This gives a basis, and original Borel sets remain Borel.

The topology is Baire. Starting in any basic open set, meet successive dense open sets by taking basic refinements with strictly longer prefixes and retaining the earlier requirements. One can retain them by the same intersection argument. The union of the prefixes satisfies every requirement. The countable group of finite-support permutations of the finite coordinate spaces \(Z_n\) acts by homeomorphisms, as seen by extending prefixes beyond the support. Any two nonempty basic open sets have intersecting translates. Extend both prefixes to a common length large enough for the combined tail requirements, match the prefixes by finite permutations and satisfy both requirements on the remaining tail.

An invariant Borel subset is thus meager or comeager. If nonmeager it is comeager in some nonempty open set, whose countably many translates have dense union. For an invariant Borel map with countable range, at least one level set is nonmeager and hence comeager. Apply this to each coordinate and intersect the resulting comeager sets. Each invariant Borel menu sequence is therefore constant on a comeager set. For a fixed sequence \(m\) the condition \(m_n\subseteq z_n\) eventually contains a dense open set. Indeed refine any basic set by extending the prefix and adding \(m\) to its requirements. For countably many proposed invariant sequences, intersect their sets of constancy with these dense open sets for their respective values. At a point of the intersection every proposed menu is eventually captured, and the same holds on the entire class by eventual equality.

Now suppose \(E\) is nonsmooth. By the Glimm–Effros dichotomy [K, Theorem 6.5] there is an injective Borel reduction of eventual equality of binary sequences to \(E\). Encode the successive coordinates of \(Z\) by binary blocks of fixed finite length for each coordinate. This gives an injective Borel reduction \(\iota:Z\to X\), with Borel image and Borel inverse on the image. On its saturation let \(p(x)\) be the inverse image of the first \(T_i x\) in \(\iota(Z)\). Use the lists \(p(x)_n\) there and empty lists elsewhere. Pull proposed invariant menus back along \(\iota\). On the class found above all are eventually captured. Every point \(x\) of the corresponding full \(E\)-class has \(p(x)\) in that same eventual-equality class, so no extra point of the full class can witness success. This contradicts condition 3. \(\square\)

For clarity, the two alternatives in our dichotomy also distinguish smoothness as defined in Section 1. A representative is itself a classifier. Conversely, an embedding of binary eventual equality rules out a classifier. Compose the proposed classifier with \(\iota\) and a Borel injection of its target into binary sequences. By the zero-one argument every bit is constant on a common comeager set. Yet no eventual-equality class contains such a set. Given any \(z\), choose a singleton outside each \(z_n\). A comeager set of sequences eventually captures those singletons and hence differs eventually from \(z\) at every coordinate.

## 4. Random averages of probability rows

A probability row \(p^x\) is a probability on \([x]_E\), Borel in \((x,z)\in E\) at the entry \(p^x(z)\). A sequence \(p_j\) witnesses **Borel amenability** if
\[
                    \|p_j^x-p_j^y\|_1\longrightarrow0
                                \qquad(xEy).
\]
Assume such a sequence exists. We ask whether convergence can be made summable.

We can equivalently use probability measures on \(X\) concentrated on the class. Evaluation on a Borel set is a countable Borel sum of entries, keeping first occurrences. Conversely, evaluating on a variable singleton amounts to integrating the indicator of the diagonal against the row. For probability measures \(p,q\) on one class,
\[
                \|p-q\|_1=2\sup_{A}\big(p(A)-q(A)\big).
\]
The positive and negative parts of the difference have equal mass, and the set of points where the difference is nonnegative attains the supremum. A countable generating algebra suffices in this supremum since its sets approximate each Borel set in the finite measure \(p+q\). This also shows measurability of the defect.

For a standard Borel probability space of outcomes \(\omega\), let \(W_{k,j}(\omega,x)\) be jointly Borel, nonnegative and sum to one over \(j\ge1\) for every \(k,\omega,x\). Set
\[
                     q_k^x=\sum_{j\ge1}W_{k,j}(\omega,x)p_j^x .
\]
Call the expected weights tight on classes if for each fixed \(k,x\)
\[
             \lim_{m\to\infty}\sup_{zEx}
                     \sum_{j>m}\mathbb E W_{k,j}(\omega,z)=0 .    \tag{1}
\]
This includes the case where the expected weights are constant on classes. For a single sampled row at each step, invariant marginal laws suffice. Dependence between outcomes at different points or times is unrestricted.

**Theorem C.** Fix a finite-valued nondecreasing function \(\Phi:[0,2]\to[0,\infty)\) with \(\Phi(0)=0\), continuous at zero and positive on \((0,2]\). For a Borel amenable \(E\) the following are equivalent.

1. \(E\) is smooth.
2. Every witness admits random weights satisfying (1) such that for each \(xEy\)
\[
        \Pr\left[\sum_{k\ge1}\Phi(\|q_k^x-q_k^y\|_1)<\infty\right]>0 .
                                                                  \tag{2}
\]

In the smooth case deterministic increasing indices constant on classes suffice. In the nonsmooth case one witness defeats every such loss function. The pair witnessing failure may depend on the weights and the loss.

**Proof in the smooth case.** Use the common enumeration from the representative in Section 3. At time \(k\) choose the first index strictly larger than the last one for which all pairs among the first \(k\) points have loss at most \(2^{-k}\). Continuity at zero and convergence on finitely many pairs guarantee existence. The test is Borel since the loss function is monotone. The search is invariant because each class uses one enumeration. Point mass weights at these indices give (1). Each fixed pair eventually belongs to every test, so its losses have a summable tail. \(\square\)

## 5. Encoding arbitrary delays

**Proof in the nonsmooth case.** We need the following implication of [CS, Proposition 3.2]. There is a Borel sequence \(u_n(x)\) of nonnegative integers with no invariant Borel eventual upper bound. We give the argument to make clear how one sequence suffices for all losses. For comparison, in the smooth case the maximum of \(u_n\) on the first \(n\) points enumerated from the representative gives such a bound.

Use the product \(Z\) of Section 3 with \(k_n=1\). At coordinate \(n\), fix two disjoint blocks of size \(\lfloor n/2\rfloor+1\) in the alphabet. Read a one if the first block is contained in \(z_n\), and a zero otherwise. In any basic open set, either bit can be prescribed at every sufficiently late coordinate. The existing requirements cost at most \(|F|\) symbols there, leaving room for either block. The two blocks together cannot fit.

Let \(u_n(z)\) be the position of the first one at or after \(n\), with value zero if absent. This is Borel. For any fixed sequence \(b\) and any starting time, a basic refinement forces \(u_n>b_n\) for some later \(n\). Choose \(n\) beyond the prefix and large enough to prescribe bits. Fix zeros from \(n\) up to a position \(m>\max(n,b_n)\), then put a one at \(m\). Thus \(u_n>b_n\) infinitely often on a comeager set. Each invariant Borel sequence is coordinatewise constant on a common comeager set by Section 3. This proves the obstruction on \(Z\). Transfer the delays to \(\iota(Z)\) by the Borel inverse and extend by zero elsewhere. Any invariant bound on \(X\) would pull back to one on \(Z\).

Let \(D\) be the invariant Borel set of points in nonsingleton classes. Set the delays to zero off \(D\). Any invariant bound for these modified delays could be replaced on the singleton classes by the original delays. Split \(D\) into two Borel sets \(A_0,A_1\) both meeting each class in \(D\). Indeed inject \(X\) Borelly into binary sequences. In each nonsingleton class take the least bit position at which both values occur, a class-invariant Borel search using the \(T_i\). Use that bit of each point for its side. For \(z\in D\) let \(\pi_b(z)\) be the first \(T_i z\) in \(A_b\), for \(b=0,1\).

Start with any witnessing sequence \(r_j\), which exists by hypothesis. On \(D\) put
\[
\begin{aligned}
 v_j^x&=\tfrac12(\pi_0)_*r_j^x+\tfrac12(\pi_1)_*r_j^x,\\
 \lambda_j(x)&=\max\bigl(\{1/n:j\le u_n(x)\}\cup\{0\}\bigr),\\
 p_j^x&=(1-\lambda_j(x))v_j^x+\lambda_j(x)\delta_x .
\end{aligned}
\]
On singleton classes use \(p_j^x=\delta_x\). The pushforwards are Borel by the class sums above. A nonempty set of qualifying indices has a least member, so the maximum exists and is Borel. At every \(x\), \(\lambda_j(x)\to0\) since \(j\) eventually exceeds any finite list of the \(u_n(x)\). Each pushforward uses the same map on both rows of a related pair and contracts the \(1\)-norm. Consequently on \(D\)
\[
       \partial p_j(x,y)\le\partial r_j(x,y)+2\lambda_j(x)+2\lambda_j(y).
\]
This gives a witnessing sequence.

Fix \(x\in A_b\) and any \(y\in[x]_E\cap A_{1-b}\). Every \(v_j\)-row on this class gives \(A_b\) mass \(1/2\). The two \(p_j\)-rows give it masses \((1+\lambda_j(x))/2\) and \((1-\lambda_j(y))/2\). For probability vectors the \(1\)-norm of their difference is at least twice their absolute mass difference on a set, by also testing its complement. Thus
\[
 \partial p_j(x,y)\ge\lambda_j(x)+\lambda_j(y),\qquad
 \|q_k^x-q_k^y\|_1\ge\sum_j W_{k,j}(\omega,x)\lambda_j(x).
 \tag{3}
\]
The second bound holds for any two choices of weights, since the term from \(y\) has the same sign in the mass difference.

For any loss \(\Phi\) in Theorem C choose integers \(m_n\ge1\) with
\[
                           m_n\Phi(1/(2n))\ge n .
\]
Suppose weights satisfying (1) are given. For each \(n\) take the least positive integer \(H_n(x)\) such that
\[
        \sup_{zEx}\sum_{k=1}^{m_n}\sum_{j>H_n(x)}
                         \mathbb E W_{k,j}(\omega,z)<2^{-n-1}.
\]
The search succeeds by (1) and finiteness of \(m_n\). The supremum is Borel by integration and class enumeration. It does not depend on the starting point in the class. We obtain an invariant Borel function, so at some fixed \(x\in D\) we must have \(u_n(x)>H_n(x)\) infinitely often. Fix one \(y\) on the opposite side of this class.

By Markov's inequality, at this \(x\) the probability that any of the first \(m_n\) weight vectors puts more than half its mass beyond \(H_n(x)\) is less than \(2^{-n}\). By Borel–Cantelli this happens only finitely often almost surely. For every sufficiently large \(n\) with \(u_n(x)>H_n(x)\), all \(j\le H_n(x)\) have \(\lambda_j(x)\ge1/n\). Thus (3) gives almost surely along these \(n\)
\[
      \sum_{k=1}^{m_n}\Phi(\|q_k^x-q_k^y\|_1)
                          \ge m_n\Phi(1/(2n))\ge n .
\]
This contradicts (2) at the fixed pair. The construction of the witness preceded the choice of both the loss and the weights. \(\square\)

## 6. The same relation can admit easy rows

Consider eventual equality on binary sequences with infinitely many ones and zeros. It is hyperfinite, by equality beyond the first \(n\) coordinates. Uniform rows on these finite classes eventually coincide at each related pair. Each finite class at time \(k\) has \(2^k\) points, one for each prefix of length \(k\). The deterministic choice \(j=k\) already gives (2) for every loss under consideration.

On this same space take \(u_n\) equal to the position of the \(n\)-th one. To test an invariant bound, use the bits of Section 5. Both bits occur infinitely often on a comeager set in \(Z\), since either can be prescribed arbitrarily late. Send \(z\) to its bits there and, on the invariant Borel complement of the recurrent sequences, to one fixed recurrent sequence. This Borel map preserves eventual equality. Thus any proposed invariant Borel bound pulls back to a fixed sequence \(b\) on a comeager set. But for arbitrarily large \(n\) a basic refinement forces zeros throughout \([n,\max(n,b_n)]\). This also holds infinitely often on a comeager set. Since the \(n\)-th one cannot occur before \(n\), we get a contradiction. Section 5 now gives a witness defeating every loss.

This space is nonsmooth. In fact binary eventual equality embeds by inserting a zero and a one after each input bit. The first bit of each triple recovers the input and detects every disagreement. Thus the example needs no general dichotomy theorem.

Condition (1) is important. For a hyperfinite exhaustion \(H_k\) and any witness, choose a common index separately on each finite \(H_k\)-class so that all its pairs have loss at most \(2^{-k}\). The least such index is Borel by enumeration. Related points eventually agree on the indices and have summable losses. For the obstructing witness above, these indices must be unbounded on some class at some fixed time. Otherwise the point masses at the chosen indices would satisfy (1) and succeed on every pair.

## 7. Sources and scope

In Theorem C the requirement on all witnesses and the restriction (1) distinguish the result from the unrestricted pointwise question in [ET, Question 7.2]. These criteria do not by themselves answer Weiss’s question, which is settled by [W].

By the theorem of Connes, Feldman and Weiss, a Borel amenable relation is hyperfinite on a conull Borel set for every Borel probability [ET, p. 5]. A preprint of Slutsky [Sl, Theorem 1.1] claims the converse. If this is right, the nonsmooth case of Theorem C concerns exactly the nonsmooth relations with this property. The deposit record of the preprint describes its text as primarily AI-generated and says that no human has checked it. We do not use the claim.

The [Lean guide](lean/README.md) maps the arguments to the checked statements.

## References

**[CS]** Samuel Coskey and Scott Schneider. [*Cardinal characteristics and countable Borel equivalence relations*](https://arxiv.org/pdf/1103.2312v4#page=7). Definition 3.1 and Proposition 3.2.

**[ET]** Gábor Elek and Ádám Timár. [*Uniform Borel amenability*](https://arxiv.org/pdf/2408.12565v5#page=22). Question 7.2 and p. 5.

**[K]** Alexander S. Kechris. [*The theory of countable Borel equivalence relations*](https://www.pma.caltech.edu/documents/7948/CBER.pdf). Prepublication version, 2024. Theorems 3.4 and 6.5 and Proposition 3.12.

**[Sl]** Konstantin Slutsky. [*Measure-hyperfiniteness and Borel amenability of countable Borel equivalence relations*](https://hexagonmath.org/2612.00062v1). Hexagon 2612.00062v1, 1 December 2026. Theorem 1.1.

**[W]** RayjunWang. [*The Weiss problem in Lean*](https://github.com/RayjunWang/weiss-problem/tree/783879fd5200cac5414be1d744ae9bbae8bfe975). Lean proof with an explanation, 31 December 2026, theorem `Weiss.weiss`. [Statement on Prove2Me](https://prove2.me/theorems/068ede02-a03f-5539-af26-e7e141904a1f).
