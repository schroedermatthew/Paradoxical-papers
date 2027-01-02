The goal is truth, not credit.

# Borel actions of solvable-by-locally polycyclic groups are hyperfinite

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*1 January 2027*

## Abstract

Weiss asked whether every Borel action of a countable amenable group is hyperfinite. This means that all orbits can be exhausted by finite classes in a Borel way. RayjunWang proved on 31 December 2026 that the answer is yes. We give a different proof for groups with a suitable chain of normal subgroups. It covers every countable group \(G\) with a solvable normal subgroup \(N\) such that each finitely generated subgroup of \(G/N\) is virtually polycyclic. Stabilizers are arbitrary, and no orbit is left out. In place of \(N\) we also allow a finite chain of normal subgroups in which every factor has finite conjugacy classes, or is locally finite and does not grow too fast. This covers iterated wreath products of solvable and locally finite groups over a locally virtually polycyclic group. For free actions it is enough that the finitely generated subgroups of the quotient are virtually solvable of finite Hirsch length. The proof builds on RayjunWang's earlier proof for solvable groups, which constructs the finite classes in stages and descends along the derived series. A locally polycyclic quotient need not have a finite derived series. We show that each of its finitely generated subgroups can be treated in a single step, by a finite rule in which the number of families depends on that subgroup alone. For kernels that are not abelian we show that the descent has to control only a few of the elements that fix a point. The proof also works for systems of records. Their equivalence relations can be larger than the orbit relation of the group, and we do not see how this part follows from the theorem for actions.

## 1. Introduction

An orbit of \(\mathbb Z^2\) looks like a grid. Cut it into squares of side \(2\), join these to squares of side \(4\), then to squares of side \(8\), and so on. If the corners are well chosen, any two points of the orbit lie in one square from some stage on. Can we do this on all orbits of an action at once, by a rule that is Borel on the whole space? And which groups can take the place of \(\mathbb Z^2\)?

Let a countable group \(G\) act by Borel automorphisms on a standard Borel space \(X\), and let \(E_G\) be the orbit relation. The action is **hyperfinite** if \(E_G\) is the union of an increasing sequence of Borel equivalence relations on \(X\) with finite classes. Weiss asked whether every Borel action of a countable amenable group is hyperfinite [JK, Question 2.1]. The finite classes have to exhaust every orbit, and points may have nontrivial stabilizers. RayjunWang proved on 31 December 2026 that the answer is yes [W3]. Elek and Timár have extended his theorem to all uniformly Borel amenable graphs of bounded degree [ET]. So the two theorems below are special cases of [W3]. We prove them in a different way, by a descent through a chain of normal subgroups.

A group is **polycyclic** if it has a finite subnormal series with cyclic factors, and **virtually polycyclic** if it has a polycyclic subgroup of finite index. A group is **locally virtually polycyclic** if each of its finitely generated subgroups is virtually polycyclic. Locally nilpotent groups and locally finite groups have this property.

**Theorem 1.** Let \(G\) be a countable group with a solvable normal subgroup \(N\) such that \(G/N\) is locally virtually polycyclic. Then every Borel action of \(G\) is hyperfinite.

Some cases were known before [W3]. For \(N=G\) the group is solvable, and the theorem is due to RayjunWang [W]. For \(N=1\) it is contained in [H], which allows all groups whose finitely generated subgroups are virtually solvable of finite Hirsch length, and in [S, Corollary D]. The latter also covers the case that \(N\) is abelian and periodic, or solvable of finite exponent. Earlier results treat polycyclic groups and groups that are locally of polynomial growth [CJMST, Corollaries 1.9 and 1.12], and locally nilpotent groups [SS]. For free actions of locally polycyclic groups see [CJMST, Corollary 1.11]. Chen, Dogon, Naryshkin and Seward have announced that all free actions of solvable groups of finite asymptotic dimension are hyperfinite [CDNS]. Section 2 gives a group that Theorem 1 covers and none of these earlier theorems does.

The second theorem allows more general factors below the quotient. An **FC-group** is a group in which every conjugacy class is finite. Abelian groups and direct sums of finite groups are examples. A group is **locally finite** if its finitely generated subgroups are finite. Put \(E_0(a)=a\) and \(E_{k+1}(a)=2^{E_k(a)}\), and let \(\log^*a\) be the least \(k\) with \(a\le E_k(1)\).

Let \(L\) be a locally finite normal subgroup of a group \(G\). A **slow series** of \(L\) in \(G\) is an increasing family of subgroups \(1=L_0\le L_1\le\cdots\le L_\theta=L\), indexed by the ordinals up to \(\theta\), with the following properties. Each \(L_\xi\) is normal in \(G\), and \(L_\eta=\bigcup_{\xi<\eta}L_\xi\) for limit ordinals \(\eta\). For \(\xi<\theta\) and finite sets \(C\subset L_{\xi+1}\) and \(S\subset G\) with \(1\in S=S^{-1}\), let \(D_i\) be the group generated by the elements \(wuw^{-1}\) with \(u\in C\) and \(w\in S^i\). Then

\[
     \liminf_{i\to\infty}\frac{\log^*|D_iL_\xi/L_\xi|}{i}=0. \tag{1}
\]

This is condition (1) of [LF]. It holds if \(L_{\xi+1}/L_\xi\) is an FC-group [LF, Section 1]. It also holds if \(|D_iL_\xi/L_\xi|\le E_k(i)\) for a fixed \(k\) and all \(i\), because then \(\log^*|D_iL_\xi/L_\xi|\le k+\log^*i\).

The **rational rank** of an abelian group is the largest number \(d\) of elements \(x_1,\ldots,x_d\) for which \(x_1^{m_1}\cdots x_d^{m_d}=1\) with integers \(m_i\) holds only if all \(m_i\) are \(0\). We say that a group \(H\) is of **finite Hirsch length** if it has normal subgroups \(H\ge M_0\ge M_1\ge\cdots\ge M_n=1\) such that \(H/M_0\) is finite and every factor \(M_i/M_{i+1}\) is abelian of finite rational rank. These are the virtually solvable groups of finite Hirsch length. Virtually polycyclic groups belong to them (Section 5.3), and so do the groups \(\mathbb Z[1/2]\rtimes\mathbb Z\) and \(\mathbb Z/2\wr\mathbb Z\), which are not virtually polycyclic.

**Theorem 2.** Let \(G\) be a countable group with normal subgroups \(G\ge N_0\ge N_1\ge\cdots\ge N_n=1\). Suppose that

- **(a)** \(G/N_0\) is locally virtually polycyclic,
- **(b)** for \(0\le j<n\) the group \(N_j/N_{j+1}\) is an FC-group, or it is locally finite and has a slow series in \(G/N_{j+1}\).

Then every Borel action of \(G\) is hyperfinite. For free Borel actions it is enough, in place of (a), that every finitely generated subgroup of \(G/N_0\) is of finite Hirsch length.

Theorem 1 is the case in which \(N_0,N_1,\ldots\) are the derived subgroups of \(N\). Some other cases of Theorem 2 were also known before [W3]. For \(N_0=G\) it follows from [W2]. Now let \(n=1\), and let \(N_0\) be locally finite. [LF, Theorems 1 and 2] treats quotients \(G/N_0\) that are locally virtually nilpotent. If the series with the two terms \(1\) and \(N_0\) is slow, then [S, Corollary D] gives the result for all quotients as in (a).

In (b) the two kinds of factors can follow each other in any order. So the theorem covers many wreath products. We write \(A\wr H\) for the group \(A^{(H)}\rtimes H\), where \(A^{(H)}\) is the direct sum of copies of \(A\) indexed by \(H\), and \(H\) shifts the index. Let \(Q\) be a countable locally virtually polycyclic group, and let \(A_1,\ldots,A_m\) be countable groups, each of them solvable or locally finite. Then every Borel action of

\[
     A_1\wr\big(A_2\wr(\cdots\wr(A_m\wr Q)\cdots)\big)
\]

is hyperfinite (Corollary 31). If all groups \(A_i\) are solvable, this follows from Theorem 1. If all of them are locally finite, it is contained in [S, Corollary D]. Section 2.3 looks at a mixed case, in which \(A_1=\mathbb Z\) and \(A_2\) consists of the permutations of \(\mathbb N\) that move only finitely many numbers.

**More than actions.** The proof works with *systems of records* (Section 6). Such a system has an equivalence relation \(E\) that contains the orbit relation of a group \(\Gamma\) and may be larger. Theorem 30 says that \(E\) is exhausted by increasing Borel equivalence relations of bounded cost if \(\Gamma\) has a chain as in Theorem 2. For the records of an action this gives Theorem 2. In general the definition does not provide an action of an amenable group whose orbit relation is \(E\). So we do not see how Theorem 30 could follow from [W3].

**The idea.** [W] constructs the finite classes in stages. A stage provides finitely many families of disjoint Borel cells which cover the space. Within each family, any two points that are joined by one of finitely many prescribed moves lie in the same cell. A counting argument turns such families into increasing equivalence relations. It has to know the number of families at each stage one stage ahead, before the moves of that stage are prescribed. To find the cells, [W] descends along the derived series of the group. So every stage takes the same number of steps, which is the derived length.

A locally polycyclic group is a union of polycyclic groups \(Q_0\le Q_1\le\cdots\), and their derived lengths may grow. So we do not take the quotient \(G/N\) apart. Stage \(i\) treats \(Q_i\) in a single step. This is possible because the number of families that this step needs depends on \(Q_i\) only, and not on the prescribed moves (Theorem 12). From there the descent passes through the finitely many factors below \(N\).

To prove Theorem 12 we first fix a stabilizer. In this case the argument of [W] leads through a series of \(Q_i\) with abelian factors, and the ranks of the factors bound the number of families. The resulting rule still works for all stabilizers that agree with the given one on a finite set. We show how to merge two such rules without new families. Since a polycyclic group has no infinite increasing chain of subgroups, finitely many merges lead to one rule for all stabilizers.

In Theorem 2 the kernels of the steps below \(N_0\) need not be abelian. The proof in [W] needs two properties of a kernel, and we call normal subgroups with these properties tractable (Section 4). For locally finite groups we obtain them from the colorings in [LF]. We also have to change the end of the descent, where the finite classes have to respect the elements that fix a point. If the kernels are abelian, one can bound the cost at which each of these elements returns to the point, with one bound for many points [W]. In general we get such a bound only for one element in each coset of the kernel. We show that this is enough. In the last step we do not use the whole group of elements that fix a point, but a subgroup with finitely many generators of bounded cost (Section 9.3).

**What we quote.** We use two theorems of [W] as they stand, Theorem 6 about finitely generated abelian groups and Theorem 20 about records. We state them in full, and [W] contains Lean proofs of both. All other steps are proved here. Our proofs in Sections 4.3, 5.1, 6, 8 and 9 follow [W]. The new parts are the charts for polycyclic groups in Sections 5.2 and 5.3, the kernels in Sections 4.4 and 4.5, Section 7, a descent that starts with a different group at each stage, and its last step.

**Formal verification.** The accompanying [Lean proofs](lean/README.md) cover Theorems 1 and 2, all numbered results including the two quoted ones, and the examples in Section 2. They use the arguments given here. For the parts that follow [W] they include its Lean files, adapted to more general kernels. Lean checks the formal statements and proofs. It does not read this text, and the comparisons with the literature in Section 2 are outside its scope.

## 2. Groups outside the earlier results

We first construct a locally polycyclic group \(V\) in which no subgroup of finite index has a nontrivial abelian normal subgroup. Then we compare the group \(\mathbb Z\wr V\) with the earlier theorems. Here *earlier* means before [W3], which covers all countable amenable groups. At the end we add locally finite factors.

### 2.1. A locally polycyclic group without abelian normal subgroups

Take letters \(x_1,x_2,\ldots\). Call a word **admissible** if for no \(n\ge1\) it contains \(2^n\) consecutive letters from \(\{x_1,\ldots,x_n\}\). Let \(O=\mathbb Z[\sqrt2]\), and let \(R\) be the free \(O\)-module on the nonempty admissible words. The product of two words is the longer word obtained by writing them one after the other, or \(0\) if that word is not admissible. This product is associative, because a word that contains an inadmissible word is inadmissible. Put

\[
     U=\{1+r:r\in R\} .
\]

Let \(R_n\subset R\) be spanned by the admissible words in \(x_1,\ldots,x_n\). These words have at most \(2^n-1\) letters. So \(R_n\) is a free abelian group of finite rank, and every product of \(2^n\) elements of \(R_n\) is \(0\). Hence \(1+r\) has the inverse \(1-r+r^2-\cdots\), and \(U\) is a group. For \(k\ge1\) let \(U_{n,k}\) consist of all \(1+r\) with \(r\in R_n\) for which all words in \(r\) have at least \(k\) letters. These groups form a central series of \(U_n=U_{n,1}\) that reaches \(1\) at \(k=2^n\). If we map \(1+r\in U_{n,k}\) to the part of \(r\) with \(k\) letters, we get a homomorphism into the additive group of \(R_n\), and its kernel is \(U_{n,k+1}\). So \(U_n\) is a polycyclic nilpotent group.

The number \(\varepsilon=1+\sqrt2\) is a unit of \(O\) with the inverse \(\sqrt2-1\). For \(r\in R\) let \(\vartheta(r)\) be obtained from \(r\) by multiplying the coefficient of every word with \(l\) letters by \(\varepsilon^l\). This is an automorphism of the ring \(R\). So \(1+r\mapsto1+\vartheta(r)\) is an automorphism of \(U\). Let

\[
     V=U\rtimes\langle s\rangle,\qquad s(1+r)s^{-1}=1+\vartheta(r),
\]

where \(s\) has infinite order.

*\(V\) is torsion-free.* It is enough to show this for \(U\). If \(r\ne0\), let \(l\) be the least length of a word in \(r\). The words of length \(l\) in \((1+r)^m-1\) have \(m\) times the coefficients that they have in \(r\), so \((1+r)^m\ne1\) for \(m\ge1\).

*\(V\) is locally polycyclic.* Every finite subset of \(V\) lies in \(U_n\langle s\rangle\) for some \(n\). Since \(\vartheta(R_n)=R_n\), this is a group with the polycyclic normal subgroup \(U_n\) and a cyclic quotient. So it is polycyclic, and so are its subgroups.

*\(V\) is not locally virtually nilpotent.* The word \(x_1x_1\) is not admissible, so \(U_1=\{1+cx_1:c\in O\}\). The group \(U_1\langle s\rangle\) is finitely generated. Suppose that it has a nilpotent subgroup \(K\) of finite index. Then \(s^k\in K\) and \((1+x_1)^m=1+mx_1\in K\) for some \(k,m\ge1\). The commutator of \(s^k\) and \(1+cx_1\) is \(1+(\varepsilon^k-1)cx_1\). So \(K\) contains the repeated commutators \(1+(\varepsilon^k-1)^jmx_1\) for all \(j\ge1\). None of them is \(1\), because \(\varepsilon^k\ne1\) and \(O\) has no zero divisors. This is impossible in a nilpotent group.

**Lemma 3.** Let \(V'\) be a subgroup of finite index in \(V\), and let \(B\) be an abelian normal subgroup of \(V'\). Then \(B=1\).

**Proof.** First we show that \(B\cap U=1\). Suppose that \(1+r\in B\) with \(r\in R\) and \(r\ne0\). Let \(w\) be a word whose coefficient \(a\) in \(r\) is not \(0\). Choose \(n\) with \(r\in R_n\), and let \(x=x_{n+1}\). Since \(V'\) has finite index, \((1+x)^k\in V'\) for some \(k\ge1\). Since \(B\) is normal in \(V'\), it contains \(1+r'\) with \(r'=(1+x)^{-k}\,r\,(1+x)^k\). Since \(B\) is abelian, \(rr'=r'r\).

The word \(wxw\) has at most \(2(2^n-1)+1=2^{n+1}-1\) letters, and consecutive letters of it that avoid \(x\) lie in one of the two copies of \(w\). So \(wxw\) is admissible. We compare its coefficients in \(rr'\) and \(r'r\). The words with exactly one letter \(x\) make up the part \(k(rx-xr)\) of \(r'\). In \(rr'\) the word \(wxw\) comes only from \(-k\,r\cdot xr\), because all words of \(r\cdot rx\) end with \(x\). So it has the coefficient \(-ka^2\). In \(r'r\) it comes only from \(k\,rx\cdot r\), because all words of \(xr\cdot r\) begin with \(x\). So it has the coefficient \(ka^2\). Hence \(-ka^2=ka^2\), a contradiction.

Now let \(b\in B\), and write \(b=us^m\) with \(u\in U\). Choose \(k\ge1\) such that \(g=(1+x_1)^k=1+kx_1\) lies in \(V'\). The element \(bgb^{-1}g^{-1}\) lies in \(B\), because \(B\) is normal in \(V'\), and in \(U\), because \(U\) is normal in \(V\). So it is \(1\), and \(bgb^{-1}=g\). But \(bgb^{-1}=u(1+k\varepsilon^mx_1)u^{-1}\), and the word \(x_1\) has the coefficient \(k\varepsilon^m\) in it. So \(\varepsilon^m=1\) and \(m=0\). Hence \(b\in B\cap U=1\). \(\square\)

It follows that a solvable normal subgroup of \(V'\) is trivial. Otherwise the last nontrivial term of its derived series would be an abelian normal subgroup of \(V'\).

### 2.2. The main example

Let \(G=\mathbb Z\wr V=\mathbb Z^{(V)}\rtimes V\).

**Proposition 4.** The group \(G\) has the following properties.

1. Theorem 1 applies to \(G\).
2. \(G\) is torsion-free.
3. No subgroup of finite index in \(G\) is solvable.
4. Let \(G'\) be a subgroup of finite index in \(G\). Let \(1=H_0\le H_1\le\cdots\le H_\theta=G'\) be normal subgroups of \(G'\), indexed by the ordinals up to \(\theta\), with \(H_\eta=\bigcup_{\alpha<\eta}H_\alpha\) for limit ordinals \(\eta\). Then some factor \(H_{\alpha+1}/H_\alpha\) is neither abelian nor periodic.
5. \(G\) contains \(\mathbb Z\wr\mathbb Z\) and is not locally virtually polycyclic.
6. If \(M\) is a solvable normal subgroup of \(G\), then \(G/M\) is not locally virtually nilpotent.

**Proof.**

1. Take \(N=\mathbb Z^{(V)}\). The quotient \(V\) is locally polycyclic.

2. Both \(\mathbb Z^{(V)}\) and \(V\) are torsion-free.

3. The image \(V'\) of the subgroup in \(V\) has finite index. If \(V'\) is solvable, then \(V'=1\) by the remark after Lemma 3. But \(V\) is infinite.

4. Suppose that every factor is abelian or periodic. Let \(V'\) be the image of \(G'\) in \(V\). We show by induction that every \(H_\alpha\) has a trivial image. This is clear for \(\alpha=0\) and at limits. If it holds for \(\alpha\), then the image of \(H_{\alpha+1}\) is a quotient of \(H_{\alpha+1}/H_\alpha\) and normal in \(V'\). It is trivial, by Lemma 3 if it is abelian, and because \(V\) is torsion-free if it is periodic. So \(V'=1\), a contradiction.

5. Let \(1\ne u\in V\). Then \(u\) has infinite order, and \(\mathbb Z^{(\langle u\rangle)}\rtimes\langle u\rangle\) is a copy of \(\mathbb Z\wr\mathbb Z\). It is generated by two elements, but its subgroup \(\mathbb Z^{(\langle u\rangle)}\) is not finitely generated. All subgroups of a virtually polycyclic group are finitely generated.

6. The image of \(M\) in \(V\) is solvable and normal, hence trivial. So \(V\) is a quotient of \(G/M\). If \(G/M\) were locally virtually nilpotent, then so would be \(V\). \(\square\)

Statement 6 shows that we need the polycyclic quotients in Theorem 1. With a locally virtually nilpotent quotient the theorem would not apply to \(G\). We compare \(G\) with the earlier theorems that we know.

- **Solvable groups** [W]. Statement 3 excludes them, also for subgroups of finite index.
- **Ascending chains** [W2]. This theorem of 27 December 2026 covers countable groups with an ascending chain of normal subgroups, possibly transfinite, whose factors are abelian, or locally finite with a bound on their growth. Statement 4 excludes such chains.
- **Small growth, rank or dimension** [SS, CJMST, CDNS, GMRS, H, S]. These theorems concern groups that are locally of polynomial growth or of growth at most \(\exp(O(r^\gamma))\) with \(\gamma\approx0.15\), or locally of finite Hirsch length, or actions of finite Borel asymptotic dimension. By statement 5 the group \(G\) contains \(\mathbb Z\wr\mathbb Z\), which is finitely generated and has exponential growth, infinite Hirsch length and infinite asymptotic dimension.
- **Locally finite kernels** [LF, S]. In these theorems every finitely generated subgroup has a locally finite normal subgroup whose quotient is virtually nilpotent or of finite Hirsch length. The torsion-free group \(\mathbb Z\wr\mathbb Z\) does not have this property.
- **Linear groups** [S]. By a theorem of Tits [T], an amenable linear group has a solvable normal subgroup with locally finite quotient. So \(G\) is not linear over any field, by statement 6.

For free actions, [CJMST, Theorem 1.3] allows a normal series whose top quotient has polynomial growth locally, with one bound for the degrees, or is the group \(\mathbb Z/2\wr\mathbb Z\). The other factors there are finite or torsion-free abelian of finite rank. By [CJMST, Corollary 1.11] increasing unions of such groups are allowed as well. Finitely generated subgroups of all these groups have finite Hirsch length, so \(G\) is not among them.

The group \(G\) is the union of the solvable groups \(\mathbb Z^{(V)}\rtimes U_n\langle s\rangle\). By [W] the orbit relation of each of them is hyperfinite. This does not settle \(G\), because it is not known whether an increasing union of hyperfinite Borel equivalence relations is hyperfinite.

### 2.3. Groups with a locally finite part

Let \(A_5\) be the alternating group of degree \(5\), let \(G=\mathbb Z\wr V\) as before, and let \(\Lambda=A_5\wr G=A_5^{(G)}\rtimes G\).

**Proposition 5.** The group \(\Lambda\) has the following properties.

1. Theorem 2 applies to \(\Lambda\) with \(N_0=A_5^{(G)}\rtimes\mathbb Z^{(V)}\), \(N_1=A_5^{(G)}\) and \(N_2=1\).
2. \(\Lambda\) maps onto \(V\). So statements 3 and 4 of Proposition 4 hold for \(\Lambda\) as well.
3. If \(M\) is a locally finite normal subgroup of \(\Lambda\), then \(\Lambda/M\) is not locally virtually polycyclic.
4. The only solvable normal subgroup of \(\Lambda\) is the trivial one. Hence Theorem 1 does not apply to \(\Lambda\).

**Proof.**

1. The quotient by \(N_0\) is \(V\), the factor \(N_0/N_1\cong\mathbb Z^{(V)}\) is abelian, and \(N_1\) is a direct sum of finite groups, hence an FC-group.

2. The proofs of statements 3 and 4 of Proposition 4 use only that the group maps onto \(V\).

3. The image of \(M\) in \(G\) is locally finite, hence trivial, because \(G\) is torsion-free. So \(\Lambda/M\) maps onto \(G\). If \(\Lambda/M\) were locally virtually polycyclic, then so would be \(G\), against Proposition 4.

4. Let \(M\) be a solvable normal subgroup. For \(g\in G\) the projection of \(M\cap A_5^{(G)}\) to the coordinate \(g\) is a solvable normal subgroup of \(A_5\). It is trivial, because \(A_5\) is simple and not abelian. So \(M\cap A_5^{(G)}=1\). Both groups are normal, so \(M\) commutes with \(A_5^{(G)}\). An element \((a,g)\) of \(\Lambda\) with \(g\ne1\) moves the coordinates and does not commute with \(A_5^{(G)}\). So \(g=1\) for all \((a,g)\in M\). Hence \(M\subset A_5^{(G)}\), and \(M=1\). The last claim follows from statement 3 with \(M=1\). \(\square\)

Before [W3] no theorem that we know covered \(\Lambda\). The comparison in Section 2.2 uses only that \(G\) contains \(\mathbb Z\wr\mathbb Z\) and maps onto \(V\). The group \(\Lambda\) has both properties.

In \(\Lambda\) the locally finite factor \(A_5^{(G)}\) is an FC-group and stands at the end of the chain. Theorem 2 allows more. Let \(S\) be the group of all permutations of \(\mathbb N\) that move only finitely many numbers. It is countable and locally finite. By Corollary 31 every Borel action of \(\mathbb Z\wr(S\wr V)\) is hyperfinite. Here the locally finite factor \(S^{(V)}\) stands between \(V\) and an infinite direct sum of copies of \(\mathbb Z\). It is not an FC-group, because a transposition in one coordinate has infinitely many conjugates. This group also maps onto \(V\) and contains \(\mathbb Z\wr\mathbb Z\). So before [W3] no theorem that we know covered it.

## 3. Names and charts

### 3.1. Names

Let \(Q\) be a countable group. A **name** on \(Q\) with \(q\) values is a map \(z:Q\to\{0,\ldots,q-1\}\). The group \(Q\) acts on names by \((gz)(v)=z(vg)\). Let \(T\subset Q\) be finite with \(1\in T=T^{-1}\), and let \(L\le K\) be subgroups of \(Q\). A name \(z\) is **valid** for the pair \((L,K)\) and \(T\) if it is constant on every coset \(vL\), and if \(z(tv)\ne z(v)\) for all \(t\in T\) and \(v\in Q\) with \(tvK\neq vK\). We say that it is valid for \(K\) and \(T\) if it is valid for \((K,K)\) and \(T\).

**Names of points.** Let \(Q\) act on a set \(Y\), and let \(f:Y\to\{0,\ldots,q-1\}\) be a coloring. The name of a point \(y\in Y\) is the map \(z_y(v)=f(vy)\). So \(z_{gy}=gz_y\). The coloring **detects** \(T\) if \(f(ty)\ne f(y)\) for all \(t\in T\) and \(y\in Y\) with \(ty\ne y\). In this case \(z_y\) is valid for the stabilizer of \(y\) and \(T\). Every name that is valid for a single subgroup arises in this way. If \(z\) is valid for \(K\) and \(T\), take \(Y=Q/K\) with the coloring \(vK\mapsto z(v)\). It detects \(T\), and \(z\) is the name of the point \(K\), whose stabilizer is \(K\).

We need pairs because of the last step of the construction. There we build a name for a point \(x\), and \(K\) is the group of all elements that return to \(x\). We cannot make the name constant on the cosets of \(K\). But it is constant on the cosets of a subgroup \(L\) that is generated by finitely many returns, and it still distinguishes the cosets of \(K\).

**Extending names.** Let \(L\le K\) be subgroups of \(Q\). Let \(B\subset Q\) and \(U'\subset Q\) be finite with \(1\in B=B^{-1}\), and let \(C=U'\cup BU'\). Let \(z\) be a name with more than \(|B|\) values such that \(z(v)=z(w)\) for \(v,w\in C\) with \(vL=wL\), and \(z(sv)\ne z(v)\) for \(v\in U'\) and \(s\in B\) with \(svK\ne vK\). Then there is a name that is valid for \((L,K)\) and \(B\) and agrees with \(z\) on \(U'\). To see this, call two cosets \(vL\) and \(svL\) with \(s\in B\) neighbors if \(svK\ne vK\). The name \(z\) gives a color to each coset \(vL\) with \(v\in U'\), and neighbors of this kind have different colors. Go through the other cosets one after the other. Each coset has less than \(|B|\) neighbors. So one of the colors is free, and we can color all cosets such that neighbors have different colors.

### 3.2. Charts

Let \(I\) be a finite set, whose elements we call **types**. For each type \(i\) let a number \(c_i\) and finite sets \(P_i,R_i\subset Q\) be given, and let \(\mathcal M\) be a set of pairs \((L,K)\) of subgroups \(L\le K\) of \(Q\). A **chart** for these data with the tests \(T\) consists of the following for every \(q>|T|\): sets \(D_{ij}\) of names with \(q\) values and maps \(r_{ij}:D_{ij}\to R_i\) for \(i\in I\) and \(1\le j\le c_i\), such that

- **(C1)** every name lies in some \(D_{ij}\), and there is a finite set \(W\subset Q\), the **window**, such that the values \(z(w)\), \(w\in W\), determine which sets \(D_{ij}\) contain \(z\) and determine the elements \(r_{ij}(z)\),
- **(C2)** if \((L,K)\in\mathcal M\), if \(z\) is valid for \((L,K)\) and \(T\), and if \(g\in P_i\) and \(z,gz\in D_{ij}\), then

\[
     z\big(r_{ij}(z)\big)=z\big(r_{ij}(gz)\,g\big) . \tag{2}
\]

We say that the chart has \(c_i\) indices and the moves \(P_i\) for the type \(i\). It **serves** the pairs in \(\mathcal M\), and it serves a subgroup \(K\) if \((K,K)\in\mathcal M\). It lies in a subgroup \(H\) of \(Q\) if \(P_i\), \(R_i\), \(T\) and all windows are subsets of \(H\).

Let \(z\in D_{ij}\) be the name of a point \(y\). We call \(r_{ij}(z)\,y\) the center of \(y\). Then (2) says that the centers of \(y\) and \(gy\) have the same color. If the tests contain all sets \(R_iP_iR_i^{-1}\), and if \(z\) is valid for \(K\) and \(T\), then (2) implies

\[
     r_{ij}(z)^{-1}\,r_{ij}(gz)\,g\in K .
\]

To see this, put \(v=r_{ij}(z)\) and \(w=r_{ij}(gz)g\). Then \(wv^{-1}\in T\) and \(z(v)=z(w)\), hence \(vK=wK\). If \(K\) is the stabilizer of \(y\), this means that \(y\) and \(gy\) have the same center. So a chart gives finitely many sets of points and assigns to the points in each set a center nearby. Two points in the same set that differ by one of the moves have the same center.

**Changes of a chart.** We use some simple changes. We can make \(\mathcal M\) smaller and \(T\) larger. If several types have the same moves, we can join them into one type with the union of their representatives, and we can add empty sets \(D_{ij}\). Finally let \(H\le Q\), and let a chart for names on \(H\) be given. It gives a chart in \(H\) for names on \(Q\). We restrict names to \(H\), so the new sets are \(\{z:z|_H\in D_{ij}\}\) with the maps \(z\mapsto r_{ij}(z|_H)\). If \(z\) is valid for \((L,K)\) and \(T\subset H\), then \(z|_H\) is valid for \((L\cap H,K\cap H)\) and \(T\). So the new chart serves \((L,K)\) if the old one serves \((L\cap H,K\cap H)\).

## 4. Tractable normal subgroups

### 4.1. Maps computed from a coloring

Let a group \(\Gamma\) act on a set \(X\), and let \(f\) map \(X\) to a finite set. A map \(u\) on \(X\) is **computed from \(f\)** if there is a finite set \(W\subset\Gamma\) such that \(u(x)=u(y)\) whenever \(f(wx)=f(wy)\) for all \(w\in W\). We use the same words for a subset of \(X\) and its indicator function. Suppose that \(u\) is computed from \(f\). Then so is \(x\mapsto u(gx)\) for \(g\in\Gamma\). Also \(u\) has only finitely many values, and every map computed from \(u\) is computed from \(f\).

The main example is the set of names on \(\Gamma\) with \(f(z)=z(1)\). Since \(f(wz)=z(w)\), a map of names is computed from \(f\) if and only if it depends only on the values \(z(w)\) at finitely many places \(w\).

**Greedy colorings.** Let \(B\subset\Gamma\) be finite with \(B=B^{-1}\), and let \(u\) be computed from \(f\). There is a coloring \(c:X\to\{0,\ldots,|B|\}\), computed from \(f\), such that \(c(bx)\ne c(x)\) whenever \(b\in B\) and \(u(bx)\ne u(x)\). To get it, start with \(c=0\) everywhere and go through the finitely many values of \(u\) in turn. At its turn a point \(x\) gets the least color that no point \(bx\), \(b\in B\), has at that moment. If \(u(bx)\ne u(x)\), then the later of the two points avoids the final color of the earlier one, since \(B=B^{-1}\).

**Shorter colors.** Let \(w(p)=\lceil\log_2p\rceil+1\). For different numbers \(a,a'\in\{0,\ldots,p-1\}\) let \(\delta(a,a')=(i,\varepsilon)\), where \(i\) is the least place at which their binary digits differ and \(\varepsilon\) is the digit of \(a\) there. There are at most \(2w(p)\) such pairs. If \(\delta(a,a')=(i,\varepsilon)\), then \(a'\) has the other digit at the place \(i\).

Let \(B\subset\Gamma\) be finite with \(B=B^{-1}\) and \(b\) elements, and let \(c:X\to\{0,\ldots,p-1\}\). Let \(c'(x)\) be the list of the \(b\) pairs \(\delta(c(x),c(sx))\), \(s\in B\), where the pair is replaced by \((0,\varepsilon)\) with the digit \(\varepsilon\) of \(c(x)\) at the place \(0\) if \(c(sx)=c(x)\). If \(c(sx)\ne c(x)\), then \(c'(sx)\ne c'(x)\). Indeed, let \((i,\varepsilon)\) be the entry of \(c'(x)\) for \(s\). If the entry of \(c'(sx)\) for \(s\) is also \((i,\varepsilon)\), then \(c(sx)\) has the digit \(\varepsilon\) at the place \(i\), a contradiction. So we have replaced \(p\) colors by \(\beta(p)=(2w(p))^b\) colors.

Do this four times and then apply the greedy procedure. The result is a coloring \(c^*:X\to\{0,\ldots,b\}\) such that

\[
     s\in B,\quad c(sx)\ne c(x)\quad\Longrightarrow\quad c^*(sx)\ne c^*(x), \tag{3}
\]

and \(c^*(x)\) depends only on the values \(c(tx)\) for products \(t\) of at most

\[
     \rho(b,p)=\beta(\beta(\beta(\beta(p))))+4
\]

elements of \(B\). The rule that leads from \(c\) to \(c^*\) depends only on \(B\) and \(p\).

### 4.2. Two properties of a normal subgroup

A **length** on a countable group \(\Gamma\) is a function \(|\cdot|:\Gamma\to\mathbb N\) with \(|1|=0\), \(|g^{-1}|=|g|\) and \(|gh|\le|g|+|h|\) for which there is a number \(C\) such that at most \(C^{r+1}\) elements have length at most \(r\), for every \(r\ge0\). Such a function exists. Give the \(i\)-th element of an enumeration of \(\Gamma\) and its inverse the weight \(i\), and let \(|g|\) be the least total weight of a product that represents \(g\). For a subgroup \(A\) and \(r\ge0\) let \(A_r\) be the group generated by the elements of \(A\) of length at most \(r\). If \(A\) is normal, then

\[
        gA_rg^{-1}\subset A_{r+2|g|}\qquad(g\in\Gamma). \tag{4}
\]

A normal subgroup \(A\) of a countable group \(\Gamma\) is **tractable** if it has the following two properties. In both of them \(X\) stands for a set on which \(\Gamma\) acts, and \(f\) for a map from \(X\) to a finite set.

- **(K1)** Let \(D\le A\) be finitely generated. There is a number \(k\) such that for all finite sets \(P\subset D\) and \(S\subset\Gamma\) there are finite sets \(L\subset D\) and \(L'\subset A\) as follows. For all \(X\) and \(f\) there are a map \(r:X\to L\), subsets \(X_j\) of \(X\) and maps \(r_j:X_j\to L'\) for \(1\le j\le k\), all computed from \(f\), such that
    - \(f(r(x)\,x)=f(r(gx)\,gx)\) if \(g\in P\) and no \(X_j\) contains \(x\) or \(gx\),
    - \(f(r_j(x)\,x)=f(r_j(sx)\,sx)\) if \(s\in S\) and \(X_j\) contains \(x\) and \(sx\).
- **(K2)** For every length on \(\Gamma\) the following holds. Let \(S=S^{-1}\subset\Gamma\) be finite, and let \(b,c\ge0\). There are numbers \(p\) and \(r\) with \(r\ge c\,(\rho(b,p)+1)\) such that for every finite set \(M\subset A_r\) there is a finite set \(E\subset A\) as follows. For all \(X\) and \(f\) and every finite set \(V\subset\Gamma\) there is a coloring \(q\) of \(X\) with at most \(p\) colors, computed from \(f\), such that for \(g\in MSM\)

\[
   q(gx)=q(x)\ \Longrightarrow\ \text{there is an }e\in E\text{ with }
   f(vgx)=f(vex)\text{ for all }v\in V .                       \tag{5}
\]

We write \(k(D)\) for the least number \(k\) as in (K1). It is fixed before \(P\) and \(S\). Think of \(r(x)x\) as a common center for the points near \(x\). The rule finds such centers for the moves in \(D\), except near the borders of its regions. The sets \(X_j\) contain the borders. There the centers serve all moves in \(S\), and the price is \(k(D)\) further sets. In (K2) the number \(p\) of colors is fixed before the set \(M\) of kernel elements, and \(r\) has to exceed a bound that depends on \(p\). The sets \(L\), \(L'\) and \(E\) are fixed before the action.

### 4.3. Abelian normal subgroups

**Theorem 6 (RayjunWang [W, `Grid.grid`]).** Let \(A\) be an abelian normal subgroup of a countable group \(\Gamma\), and let \(D\le A\) be finitely generated of rational rank \(d\). Then (K1) holds for \(D\), and \(k(D)\le(d+1)2^d\).

**Proposition 7.** Every abelian normal subgroup of a countable group is tractable.

**Proof.** (K1) is Theorem 6. We prove (K2) with the argument of [W]. Let \(a_1,\ldots,a_d\) be the elements of \(A\) of length at most \(r\). So \(d=d(r)\le C^{r+1}\). For \(m\ge0\) let the box \(A_r(m)\) be the set of all products \(a_1^{v_1}\cdots a_d^{v_d}\) with integers \(|v_i|\le m\). The group \(A_r\) is the union of these boxes. Since \(A\) is abelian and normal,

\[
   A_r(m)^{-1}=A_r(m),\qquad A_r(m)A_r(m')\subset A_r(m+m'),\qquad gA_r(m)g^{-1}\subset A_t(m)\ \text{ if } r+2|g|\le t. \tag{6}
\]

Call \((r,m,p)\) **good** if there is a finite set \(E\subset A\) such that for all \(X\), \(f\) and \(V\) there is a coloring \(q\) of \(X\) with at most \(p\) colors, computed from \(f\), for which (5) holds for all \(g\in A_r(m)SA_r(m)\).

*Start.* The triple \((r,m,p)\) is good for \(p=1+|S|(2m+1)^{2d(r)}\), with \(E=\{1\}\). Take a greedy coloring for the set \(B=A_r(m)SA_r(m)\), which is symmetric and has at most \(p-1\) elements, and for the map that sends \(x\) to the table of the values \(f(vx)\), \(v\in V\).

*Step.* Suppose that \(r+2|s|\le t\) for all \(s\in S\) and that \((t,4m,p)\) is good. Then \((r,m,p')\) is good with

\[
     p'=(1+2w(p))^{n},\qquad n=|S|\,4^{d(t)} .
\]

Let \(E\) belong to \((t,4m,p)\), and put \(B=A_t(2m)\). We show that \(BEB\) belongs to \((r,m,p')\). Given \(X\), \(f\) and \(V\), let \(q\) be the coloring for the window \(VB\). Go through the colors of \(q\) in turn. At the turn of its color a point \(x\) becomes a center if \(Bx\) contains no center of an earlier color. In the end every set \(Bx\) contains a center. Let \(\kappa(x)\) be the first \(b\in B\), in a fixed order, for which \(bx\) is a center, and put \(c(x)=\kappa(x)x\) and \(q_1(x)=q(c(x))\). Two centers \(z\) and \(z'\in Bz\) have the same color, since otherwise the later one would have been rejected.

Let \(g=a'sa\) with \(a,a'\in A_r(m)\) and \(s\in S\), and let \(y=gx\). Then

\[
    c(y)=\big(\kappa(y)a'\big)\,s\,\big(a\kappa(x)^{-1}\big)\,c(x),
\]

and by (6) both brackets lie in \(A_t(3m)\subset A_t(4m)\). So if \(q_1(y)=q_1(x)\), then there is an \(e\in E\) with \(f(v'c(y))=f(v'ec(x))\) for all \(v'\in VB\). For \(v'=v\kappa(y)^{-1}\) this says \(f(vy)=f(v\,\kappa(y)^{-1}e\kappa(x)\,x)\), as required.

It remains to reduce the number of colors. Fix \(x\). We count the colors \(q_1(gx)\) for all \(g=a'sa\) as above. For fixed \(s\) we have \(c(gx)=\kappa(gx)\,a'\,(sas^{-1})\,sx\in A_t(4m)\,sx\). Among these centers choose one of each color. No two of the chosen centers \(z,z'\) satisfy \(z'\in Bz\). Write each of them as \(a_1^{v_1}\cdots a_{d(t)}^{v_{d(t)}}\,sx\) with the elements \(a_i\) of length at most \(t\) and with \(|v_i|\le4m\). Divide the integers from \(-4m\) to \(4m\) into at most four intervals of at most \(2m+1\) numbers. If for two chosen centers \(v_i\) and \(v_i'\) lie in the same interval for every \(i\), then the centers differ by an element of \(A_t(2m)=B\), so they are equal. So there are at most \(4^{d(t)}\) chosen centers for each \(s\), and at most \(n\) colors in all.

Let \(q_2(x)\) be the ordered list of the pairs \(\delta(q_1(x),\alpha)\) for all colors \(\alpha\ne q_1(x)\) among the \(q_1(gx)\), ordered by \(\alpha\). It has at most \(n\) entries, so there are at most \(p'\) such lists. Suppose that \(q_1(gx)\ne q_1(x)\). With \(\alpha=q_1(gx)\) the list \(q_2(x)\) has an entry \((i,\varepsilon)\) such that \(q_1(x)\) and \(q_1(gx)\) have different digits at the place \(i\), and \(\varepsilon\) is the digit of \(q_1(x)\). An entry \((i,\varepsilon)\) in \(q_2(gx)\) would mean that \(q_1(gx)\) has the digit \(\varepsilon\) at the place \(i\). So \(q_2(gx)\ne q_2(x)\). Hence \(q_2(gx)=q_2(x)\) implies \(q_1(gx)=q_1(x)\), and (5) holds for \(q_2\).

*The number of colors.* Let \(\sigma=1+2\max_{s\in S}|s|\). For a constant \(c_0\) that depends on \(C\), \(|S|\) and \(\sigma\) put \(\pi(r)=2^{2^{2^{c_0(r+1)}}}\). If \(c_0\) is large enough, then for all \(r\) and \(m\)

\[
\begin{aligned}
   \big(1+2w(\pi(r+\sigma))\big)^{|S|4^{d(r+\sigma)}}&\le\pi(r),\\
   1+|S|\big(2\cdot4^mm+1\big)^{2d(r+m\sigma)}&\le\pi(r+m\sigma).
\end{aligned}
\]

For the first line let \(u=c_0(r+\sigma+1)\). Then \(w(\pi(r+\sigma))=2^{2^u}+1\), so \(\log_2(1+2w(\pi(r+\sigma)))\le2^{u+2}\). Hence the binary logarithm of the left side is at most \(2^e\) with \(e=u+2+2C^{r+\sigma+1}+\log_2|S|\), and \(e\le2^{c_0(r+1)}\) if \(c_0\) is large. In the second line let \(t=r+m\sigma\). Since \(2\cdot4^mm+1\le2^{3m+2}\) and \(m\le t\), the binary logarithm of the left side is at most \(1+\log_2|S|+2C^{t+1}(3t+2)\), and this is much smaller than \(2^{2^{c_0(t+1)}}\).

By the second line and the start, \((r+m\sigma,\,4^mm,\,\pi(r+m\sigma))\) is good. By the first line, \(m\) steps lead to \((r,m,\pi(r))\). So this triple is good for all \(m\).

*End.* Let \(b\) and \(c\) be given. Each application of \(\beta\) replaces a number by a power of its logarithm. So \(\rho(b,\pi(r))\) is at most a constant times \((\log(r+2))^b\), and there is an \(r\) with \(r\ge c(\rho(b,\pi(r))+1)\). Put \(p=\pi(r)\). A finite set \(M\subset A_r\) lies in some box \(A_r(m)\), and \((r,m,p)\) is good. \(\square\)

### 4.4. Locally finite normal subgroups

**Lemma 8.** Let a finite group \(D\) act on a set \(X\), and let \(f\) map \(X\) to a finite set. There is a map \(r:X\to D\), computed from \(f\), such that

\[
      f(r(x)x)=f(r(gx)gx)\qquad(x\in X,\ g\in D).
\]

**Proof.** Order the values of \(f\) and the elements of \(D\). Let \(r(x)\) be the first \(h\in D\) for which \(f(hx)\) is smallest. The points \(x\) and \(gx\) have the same orbit under \(D\), so they have the same smallest value. \(\square\)

Put \(F(b)=2^{2^{100b^2}}\).

**Lemma 9.** Let \(L\) be a locally finite normal subgroup of a group \(\Gamma\) with a slow series. Let \(T=T^{-1}\subset\Gamma\) and \(M\subset L\) be finite. There is a finite set \(E\subset L\) with the following property. Let \(\Gamma\) act on a set \(X\), let \(f\) map \(X\) to a finite set, and let \(V\subset\Gamma\) be finite. Then there is a coloring \(q\) of \(X\) with at most \(F(1+|T|)\) colors, computed from \(f\), such that (5) holds for all \(g\in MTM\).

The number of colors depends on \(|T|\) only. So one may first count the colors and afterwards choose \(M\) as large as one likes.

**Proof.** We follow [LF, Section 2]. There the colorings are Borel, and equal colors at \(x\) and \(tx\) put \(tx\) into \(Hx\) for a finite group \(H\). Here we compute the colorings from \(f\), and equal colors only give agreement on the window \(V\). We prove the following for each term \(N\) of the slow series.

> Let \(K\le L\) be a finite group and let \(W\subset\Gamma\) be finite with \(T\subset W\) and \(WK\subset NKW\). There is a finite group \(H\le L\) such that for all \(X\), \(f\) and \(V\) there is a \(K\)-invariant coloring \(c\), computed from \(f\), with at most \(F(1+|W|)\) colors and with
> \[t\in T,\ c(tx)=c(x)\ \Longrightarrow\ \text{there is an }h\in H\text{ with }f(vtx)=f(vhx)\text{ for all }v\in V.\tag{7}\]

*The first term, \(N=1\).* Then \(WK\subset KW\), and \(H=K\) will do. For a point \(x\) take the table of the values \(f(vkx)\), \(v\in V\), \(k\in K\). Let \(u(x)\) be the least of the tables of the points \(kx\), \(k\in K\), in a fixed order of the finitely many possible tables. So \(u\) is \(K\)-invariant. If \(u(x)=u(y)\), then \(k_1x\) and \(k_2y\) have the same table for some \(k_1,k_2\in K\). Compare the entries at \(v\) and \(k=k_2^{-1}\). They give \(f(vhx)=f(vy)\) for \(h=k_2^{-1}k_1\) and all \(v\in V\). Now start with the color \(0\) everywhere and go through the values of \(u\) in turn. At its turn a point \(x\) gets the least of the colors \(0,\ldots,|W|\) that no point \(wx\), \(w\in W\), has at that moment. As \(WK\subset KW\), the coloring stays \(K\)-invariant. If \(u(tx)\ne u(x)\) for some \(t\in T\), then the later of the two points avoids the final color of the earlier one, since \(T=T^{-1}\subset W\). So \(c(tx)=c(x)\) implies \(u(tx)=u(x)\), and (7) follows. The number of colors is \(1+|W|\le F(1+|W|)\).

*Reducing the number of colors.* Let \(K'\le J\le L\) be finite groups with \(WK'\subset JW\). Let \(c\) be a \(J\)-invariant coloring, computed from \(f\), that satisfies (7) for some \(H\) and has at most \(2^v\) colors with \(v\ge1\). We construct a \(K'\)-invariant coloring \(c'\), computed from \(f\), that satisfies (7) for the same \(H\) and has at most \((2v)^{|W|}\) colors. Write the colors with \(v\) binary digits. Consider lists that contain for each \(w\in W\) a place and a digit. A list fits a color if the color has all these digits at these places. Let \(c'(x)\) be the first list, in a fixed order, that fits \(c(x)\) and does not fit any color \(c(wx)\ne c(x)\) with \(w\in W\). There is such a list, because for each \(w\) with \(c(wx)\ne c(x)\) we can take a place at which these colors differ, with the digit of \(c(x)\). Let \(k\in K'\). Then \(c(kx)=c(x)\). Since \(WK'\subset JW\), every color \(c(wkx)\) is one of the colors \(c(w'x)\), \(w'\in W\), and the same holds with \(kx\) and \(k^{-1}\) in place of \(x\) and \(k\). So \(c'(kx)=c'(x)\). If \(c'(tx)=c'(x)\) with \(t\in T\), then the list \(c'(x)\) fits \(c(tx)\), hence \(c(tx)=c(x)\), and (7) holds.

Put \(b=1+|W|\). Two reductions lower the bound \(E_{j+3}(100b^2)\) for the number of colors to \(E_{j+2}(100b^2)\). To see this let \(v=E_j(100b^2)\) and \(u=2^v\). We start with at most \(2^{2^u}\) colors. After the two reductions there are at most

\[
                  (2\cdot 2^u)^b\le 2^{2ub}
       \qquad\text{and}\qquad     (4ub)^b\le 2^{2^v}
\]

colors. For the last inequality use \(4ub\le2^{2+2v}\) and \(b(2+2v)\le v^2\le2^v\), since \(v\ge100b^2\). So \(2j\) reductions lower \(E_{j+2}(100b^2)\) to \(F(b)=E_2(100b^2)\).

*The next term.* Suppose that the statement holds for the term \(N\), and let \(N'\) be the next term. Let \(K\) and \(W\) be given with \(WK\subset N'KW\). Put

\[
       C=(WKW^{-1}K^{-1})\cap N',\qquad
       S=\{1\}\cup K\cup W\cup W^{-1},
\]

let \(D_i\) be the groups that belong to \(C\) and \(S\) as in the definition of a slow series, and let \(J_i\) be generated by \(K\) and \(D_{2i}\). These groups lie in \(L\) and are finite. Each \(x\in J_i\) has the form \(x=ya\) with \(y\in D_{2i+1}\) and \(a\in K\). Indeed, if we move all elements of \(K\) in a product to the right, the other factors are conjugated by elements of \(K\subset S\). We claim that

\[
                       WJ_i\subset J_{i+1}W. \tag{8}
\]

Let \(w\in W\) and \(x=ya\) as above. Write \(wa=ebw'\) with \(e\in N'\), \(b\in K\) and \(w'\in W\). Then \(e=waw'^{-1}b^{-1}\in C\). So \(wx=(wyw^{-1})\,e\,b\,w'\) with \(wyw^{-1}\in D_{2i+2}\), and (8) follows.

By (1) there is an \(n\ge100+|T|+|K|\) with \(|D_{10n}N/N|\le E_n(1)\). Indeed, (1) gives arbitrarily large \(i\) with \(10\log^*|D_iN/N|\le i\), and we can take for \(n\) the integer part of \(i/10\), since the groups \(D_i\) increase. Let \(Y\subset D_{10n}\) contain one element of each coset of \(N\) that meets \(D_{10n}\). Put \(m=2(n+2)\), so that \(2m+1\le10n\), and

\[
                         W'=T(\{1\}\cup Y)K .
\]

Then \(T\subset W'\), and \(W'J_m\subset NW'\). To see this, let \(tya\in W'\) and \(x\in J_m\), and write \(ax=ha'\) with \(h\in D_{2m+1}\) and \(a'\in K\). Then \(yh\in D_{10n}\), so \(yh\in Ny'\) for some \(y'\in Y\), and \(tyax=tyha'\in Nty'a'\).

Now apply the statement for \(N\) to the group \(J_m\) and the list \(W'\). It gives a group \(H\) and colorings with at most \(F(1+|W'|)\) colors. With \(z=E_n(1)\ge n\) we have

\[
      1+|W'|\le1+|T|(|Y|+1)|K|\le1+z^2(z+1)\le2^{3z+1},
      \qquad 100\,(1+|W'|)^2\le 2^{2^z}.
\]

For the second bound note that \(7+2(3z+1)\le z^2\le2^z\). Hence there are at most \(E_{n+4}(1)\le E_{n+4}(100b^2)\) colors. By (8) we can reduce \(m=2(n+2)\) times, from \(J_m\) down to \(J_0\). The result has at most \(F(b)\) colors and is invariant under \(J_0\ge K\), and \(H\) has not changed. The numbers and sets \(n\), \(Y\), \(J_m\) and \(W'\) were chosen from \(K\), \(W\), \(T\) and the series alone. So \(H\) does not depend on \(X\), \(f\) and \(V\).

*Limit terms.* Let \(N\) be the union of the earlier terms. The finite set \((WKW^{-1}K^{-1})\cap N\) lies in an earlier term \(N_1\). So \(WK\subset N_1KW\), and the statement for \(N_1\) applies.

*End of the proof.* At \(N=L\) we can take \(W=T\) for every finite group \(K\le L\), because \(tkt^{-1}\in L\). Let \(K\) be generated by \(M\), take \(H\) as above, and put \(E=MHM\). Given \(X\), \(f\) and \(V\), apply the statement with the window \(VM\) and let \(q=c\). Let \(g=mtm'\) with \(m,m'\in M\) and \(t\in T\), and suppose that \(q(gx)=q(x)\). By invariance under \(K\) this says \(c(tm'x)=c(m'x)\). So there is an \(h\in H\) with \(f(v't\,m'x)=f(v'h\,m'x)\) for all \(v'\in VM\). For \(v'=vm\) this is (5) with \(e=mhm'\). \(\square\)

**Proposition 10.** Let \(A\) be a locally finite normal subgroup of a countable group \(\Gamma\) with a slow series. Then \(A\) is tractable.

**Proof.** For (K1) note that \(D\) is finite. Let \(L=D\), and let \(r\) be the map from Lemma 8. No sets \(X_j\) are needed, so \(k(D)=0\). For (K2) let \(p=F(1+|S|)\) and \(r=c\,(\rho(b,p)+1)\). Then Lemma 9 for \(T=S\) gives \(E\) and \(q\). \(\square\)

### 4.5. Factors with finite conjugacy classes

**Lemma 11.** Let \(N\ge N'\) be normal subgroups of a group \(G\) such that \(N/N'\) is an FC-group. There is a normal subgroup \(N''\) of \(G\) with \(N\ge N''\ge N'\) such that \(N/N''\) is abelian and \(N''/N'\) is a locally finite FC-group with a slow series in \(G/N'\).

**Proof.** Let \(H=N/N'\) and let \(N''\) be the preimage of \([H,H]\). It is normal in \(G\), and \(N/N''\cong H/[H,H]\) is abelian. The group \([H,H]\) inherits finite classes from \(H\). It is locally finite by a theorem of B. H. Neumann [N]. Indeed, finitely many elements of \([H,H]\) lie in \([P,P]\) for a finitely generated \(P\le H\). The centralizer in \(P\) of each generator has finite index, so the center \(Z\) of \(P\) has finite index. The commutator of \(g,h\in P\) depends only on \(gZ\) and \(hZ\). So \(P\) has finitely many commutators, and \([P,P]\) is finite by a theorem of Schur. The series with the two terms \(1\) and \([H,H]\) is slow by [LF, Section 1], because \([H,H]\) is an FC-group. \(\square\)

## 5. Charts for polycyclic groups

In this section we prove the following theorem.

**Theorem 12.** Let \(H\) be a virtually polycyclic subgroup of a countable group \(Q\). There is a number \(k(H)\) such that for every finite set \(P\subset H\) there is a chart in \(H\) for names on \(Q\) with one type, \(k(H)\) indices and the moves \(P\) that serves all subgroups of \(Q\).

The number \(k(H)\) is fixed before the moves, and one chart serves all stabilizers. The construction in Section 9 needs exactly this. By the last remark in Section 3.2 it is enough to consider names on \(H\). First we construct charts for one subgroup \(K\) at a time, with a number of indices that depends on \(H\) only. Then we merge such charts.

### 5.1. A chart through a kernel

Let \(\pi:\Delta\to Q\) be a surjective homomorphism of countable groups with a tractable kernel \(A\). Fix a length on \(\Delta\), and let \(A_m\) be as in Section 4.2. For \(m\ge0\) let

\[
     \Sigma_m=\{af:\ a\in A_m,\ f\in\Delta,\ |f|\le m\}.
\]

Then \(\Sigma_m\Sigma_{m'}\subset\Sigma_{m'+2m}\) by (4). A subset of \(\Delta\) is **bounded over \(A\)** if it lies in some \(\Sigma_m\). Finite sets are bounded over \(A\). Subsets, finite unions and products of sets that are bounded over \(A\) are bounded over \(A\) as well, and their images in \(Q\) are finite.

**Lemma 13.** Let a chart for names on \(Q\) be given, with \(c_i\) indices, moves \(P_i\) and representatives \(R_i\) for the types \(i\in I\). There is a finite set \(C\subset Q\), and for every \(m\ge0\) there are a finitely generated subgroup \(D\le A\) and a number \(b\), with the following property. Let \(P'_i\subset\Sigma_m\cap\pi^{-1}(P_i)\) for \(i\in I\) and \(P'_*\subset\Delta\) be finite sets. Then there is a chart for names on \(\Delta\) with the types in \(I\) and one more type \(*\) such that

1. it has \(c_i\) indices and the moves \(P'_i\) for \(i\in I\), and \(k(D)\) indices and the moves \(P'_*\) for the type \(*\), with \(k(D)\) as in (K1),
2. its representatives \(R'_i\) for \(i\in I\) satisfy \(\pi(R'_i)\subset R_i\) and \(R_i'^{-1}R'_i\subset\Sigma_b\),
3. it serves all pairs of subgroups \(L\le K\le\Delta\) such that the given chart serves \(\pi(K)\), and such that the following holds: if \(v,w\in C\) and \(v^{-1}w\in\pi(K)\), then \(\pi(h)=v^{-1}w\) for some \(h\in L\) with \(|h|\le m\).

**Proof.** *Choices before the moves.* Let \(B=B^{-1}\subset Q\) be a finite set that contains \(1\), the tests of the given chart and all sets \(R_iP_iR_i^{-1}\). The chart gives sets \(D_{ij}\) of names with \(|B|+1\) values, maps \(r_{ij}\) and a window. Let \(U\) be the union of the window and all \(R_i\), and put \(U'=U\cup\bigcup_iUP_i\) and \(C=U'\cup BU'\).

For \(w\in Q\) let \(\sigma(w)\) be an element of least length in \(\pi^{-1}(w)\). Then \(|\sigma(vw)|\le|\sigma(v)|+|\sigma(w)|\). Let \(\beta\) and \(\gamma\) be the largest values of \(|\sigma|\) on \(B\) and on \(C\). Let \(m\) be given. Apply (K2) to \(S=\sigma(B)\cup\sigma(B)^{-1}\), with \(|B|\) and \(m+3\beta+2\gamma\) in the roles of \(b\) and \(c\). It gives numbers \(p\) and \(r\). Write \(\rho\) for the number \(\rho(|B|,p)\). Let \(W\) be the set of all products \(uw\), where \(w\in C\) and \(u\) is a product of at most \(\rho\) elements of \(B\), and let \(t=\beta\rho+\beta+\gamma\). Then \(|\sigma(w)|\le t\) for \(w\in W\), and

\[
      m+2t+\beta\ \le\ (m+3\beta+2\gamma)(\rho+1)\ \le\ r .
\]

Let \(D=A_r\) and \(d=k(D)\). By (4) and the bound for \(r\) we have:

- **(a)** If \(g\in\Sigma_m\), \(v,w\in W\) and \(v\,\pi(g)=w\), then \(\sigma(v)\,g\,\sigma(w)^{-1}\in D\).
- **(b)** If \(s\in B\) and \(w,sw\in W\), then \(\sigma(sw)\sigma(w)^{-1}\sigma(s)^{-1}\in D\).

For (a) write \(g=af\) with \(a\in A_m\) and \(|f|\le m\). Then \(\sigma(v)a\sigma(v)^{-1}\in A_{m+2t}\), and \(\sigma(v)f\sigma(w)^{-1}\) is an element of \(A\) of length at most \(m+2t\). The element in (b) lies in \(A\) and has length at most \(2t+\beta\).

*Choices before the names.* Let \(P'_i\) and \(P'_*\) be given. Let \(P''\) be the set of all elements of \(D\) that have the form \(\sigma(v)g\sigma(w)^{-1}\) with \(v,w\in W\), where \(g\in\bigcup_{i\in I}P'_i\) or \(|g|\le m\). Let \(S''\) be the set of all \(\sigma(v)g\sigma(w)^{-1}\) with \(v,w\in W\) and \(g\in P'_*\). For these sets (K1) gives finite sets \(\Omega\subset D\) and \(\Omega'\subset A\). By (b) there is a finite set \(M\subset D\) that contains \(a^{-1}\) and \(a\,\sigma(sw)\sigma(w)^{-1}\sigma(s)^{-1}\) for all \(a\in\Omega\), \(s\in B\) and \(w,sw\in W\). Hence

\[
      c\,\sigma(sw)\,\big(a\,\sigma(w)\big)^{-1}\in MSM\qquad(a,c\in\Omega,\ s\in B,\ w,sw\in W). \tag{9}
\]

Let \(E\subset A\) be the finite set that (K2) gives for \(M\). The new representatives are \(R'_i=\Omega\,\sigma(R_i)\) for \(i\in I\) and \(R'_*=\Omega'\sigma(W)\). They satisfy statement 2 with \(b=t+2(r+2t)\), because \(R_i'^{-1}R'_i\subset\sigma(R_i)^{-1}D\,\sigma(R_i)\subset\Sigma_t\Sigma_r\Sigma_t\). As tests of the new chart we take a finite set \(T'=T'^{-1}\) that contains \(1\) and \(MSME^{-1}\).

*Names on \(\Delta\).* From now on \(z\) stands for a name on \(\Delta\) with \(q\) values, where \(q>|T'|\). Let \(f(z)=z(1)\). Then (K2) for \(V=\{1\}\) gives a coloring \(\chi\) of these names with at most \(p\) colors. Apply (K1) to the map \(f'(z)=(\chi(z),z(1))\). It gives a map \(r\) from names to \(\Omega\), sets \(X_1,\ldots,X_d\) of names and maps \(r_j:X_j\to\Omega'\). All maps below are computed from \(f\), and this gives the window in (C1).

- **(c)** *Let \(z\) be valid for \((L,K)\) and \(T'\), let \(s\in B\), \(w,sw\in W\) and \(a,c\in\Omega\). If \(\chi(a\sigma(w)z)=\chi(c\sigma(sw)z)\), then \(w^{-1}sw\in\pi(K)\).* Let \(y=a\sigma(w)z\), and let \(g\) be the element in (9). Then \(\chi(gy)=\chi(y)\). By (5) there is an \(e\in E\) with \(y(g)=y(e)\). For \(v=ea\sigma(w)\) this says \(z(ge^{-1}v)=z(v)\). Since \(ge^{-1}\in T'\) and \(z\) is valid, we get \(v^{-1}ge^{-1}v\in K\). The image of this element in \(Q\) is \(w^{-1}sw\).

For \(w\in Q\) let \(h_z(w)=r(\sigma(w)z)\,\sigma(w)\), so that the name \(h_z(w)z\) is the center which \(r\) assigns to \(\sigma(w)z\). Let \(o_z(w)=f'(h_z(w)z)\), and let \(\chi_z(w)=\chi(h_z(w)z)\) be its first component. Let \(\bar z\) be the name on \(Q\) with \(|B|+1\) values that we get from the coloring \(\chi_z\) of \(Q\) by the rule in (3), where \(Q\) acts on itself by left multiplication. So \(\chi_z(sw)\ne\chi_z(w)\) implies \(\bar z(sw)\ne\bar z(w)\) for \(s\in B\). For \(w\in C\) the value \(\bar z(w)\) depends only on the values \(\chi_z(uw)\) for products \(u\) of at most \(\rho\) elements of \(B\), and then \(uw\in W\). Call \(z\) **clear** if no name \(\sigma(w)z\) with \(w\in W\) lies in one of the sets \(X_j\).

- **(d)** *Let \(z\) and \(gz\) be clear, where \(g\in P'_i\) for some \(i\in I\), or \(|g|\le m\). If \(v\in C\) and \(w=v\pi(g)\in C\), then \(o_z(w)=o_{gz}(v)\) and \(\bar z(w)=\overline{gz}(v)\).* Let \(u\) be a product of at most \(\rho\) elements of \(B\). By (a) the element \(\sigma(uv)g\sigma(uw)^{-1}\) belongs to \(P''\). It maps \(\sigma(uw)z\) to \(\sigma(uv)gz\). So (K1) gives \(o_z(uw)=o_{gz}(uv)\). For \(u=1\) this is the first claim, and the first components for all \(u\) give the second.
- **(e)** *Let \((L,K)\) be as in statement 3, and let \(z\) be clear, and valid for \((L,K)\) and \(T'\). If \(v,w\in C\) and \(v^{-1}w\in\pi(K)\), then \(o_z(v)=o_z(w)\) and \(\bar z(v)=\bar z(w)\). Moreover, there is a name \(z^*\) on \(Q\) that is valid for \(\pi(K)\) and \(B\) and agrees with \(\bar z\) on \(U'\).* Choose \(h\in L\) with \(\pi(h)=v^{-1}w\) and \(|h|\le m\). Since \(z\) is constant on the cosets of \(L\), we have \(hz=z\), and the first claim is (d) for \(g=h\). For the second let \(v\in U'\) and \(s\in B\) with \(\bar z(sv)=\bar z(v)\). Then \(\chi_z(sv)=\chi_z(v)\), and (c) gives \(v^{-1}sv\in\pi(K)\). So we can extend names as in Section 3.1.

*The new chart.* For \(i\in I\) and \(1\le j\le c_i\) let \(D'_{ij}\) be the set of all clear \(z\) with \(\bar z\in D_{ij}\), and put \(r'_{ij}(z)=h_z(r_{ij}(\bar z))\in R'_i\). For \(1\le j\le d\) let \(D'_{*j}\) be the set of all \(z\) such that \(\sigma(w)z\in X_j\) for some \(w\in W\). Let \(w\) be the first such element in a fixed order of \(W\), and put \(r'_{*j}(z)=r_j(\sigma(w)z)\,\sigma(w)\in R'_*\). If \(z\) is not clear, then it lies in some \(D'_{*j}\). Otherwise \(\bar z\) lies in some \(D_{ij}\). This proves (C1).

*(C2) for \(i\in I\).* Let \((L,K)\) be as in statement 3, let \(z\) be valid for \((L,K)\) and \(T'\), and let \(g\in P'_i\) with \(z,gz\in D'_{ij}\). Take \(z^*\) from (e), and let \(v=r_{ij}(\bar z)\) and \(w=r_{ij}(\overline{gz})\). The names \(z^*\) and \(\bar z\) agree on \(U\), so \(z^*\in D_{ij}\) and \(r_{ij}(z^*)=v\). For \(u\in U\) we have \(u\pi(g)\in U'\), and by (d)

\[
     (\pi(g)z^*)(u)=z^*(u\pi(g))=\bar z(u\pi(g))=\overline{gz}(u).
\]

So \(\pi(g)z^*\in D_{ij}\) and \(r_{ij}(\pi(g)z^*)=w\). The given chart serves \(\pi(K)\), and its tests and the sets \(R_iP_iR_i^{-1}\) lie in \(B\). So \(v^{-1}w\pi(g)\in\pi(K)\) by Section 3.2. The elements \(v\), \(w\) and \(w\pi(g)\) lie in \(C\). So \(o_z(v)=o_z(w\pi(g))=o_{gz}(w)\) by (e) and (d). The second components of these pairs are \(z(r'_{ij}(z))\) and \((gz)(r'_{ij}(gz))=z(r'_{ij}(gz)g)\). They are equal, and this is (2) for the new chart.

*(C2) for the type \(*\).* Let \(z\) be any name, and let \(g\in P'_*\) with \(z,gz\in D'_{*j}\). Let \(w\) and \(w'\) be the elements of \(W\) chosen for \(z\) and \(gz\). The element \(\sigma(w')g\sigma(w)^{-1}\in S''\) maps \(\sigma(w)z\) to \(\sigma(w')gz\), and both names lie in \(X_j\). So (K1) gives \(z(r'_{*j}(z))=z(r'_{*j}(gz)g)\), which is (2). \(\square\)

### 5.2. Charts for one subgroup

**Proposition 14.** Let \(H\) be a countable group with normal subgroups \(H\ge M_0\ge M_1\ge\cdots\ge M_n=1\) such that \(H/M_0\) is finite and \(M_i/M_{i+1}\) is abelian of finite rational rank \(d_i\) for \(0\le i<n\). Put

\[
      c(H)=1+\sum_{i=0}^{n-1}(d_i+1)\,2^{d_i} .
\]

For every subgroup \(K\) of \(H\) and every finite set \(P\subset H\) there is a chart for names on \(H\) with one type, \(c(H)\) indices and the moves \(P\) that serves \(K\).

**Proof.** We show by induction on \(i\) that the statement holds for the group \(H/M_i\), its subgroups and the number \(1+\sum_{l<i}(d_l+1)2^{d_l}\). For \(i=n\) this is the claim.

*The finite group \(H/M_0\).* Let \(T=\{1\}\), let the whole group be the set of representatives, and let the only set \(D_1\) consist of all names. Lemma 8 for the action of the group on the names and for \(f(z)=z(1)\) gives a map \(r\) with \(z(r(z))=(gz)(r(gz))=z(r(gz)g)\) for all \(z\) and \(g\). This is (2).

*From \(H/M_i\) to \(H/M_{i+1}\).* Let \(\Delta=H/M_{i+1}\), and let \(\pi:\Delta\to H/M_i\) be the projection. Its kernel \(A=M_i/M_{i+1}\) is abelian, hence tractable by Proposition 7. Let \(K\le\Delta\) and a finite set \(P\subset\Delta\) be given. By induction there is a chart for names on \(H/M_i\) with the moves \(\pi(P)\) that serves \(\pi(K)\). Lemma 13 gives a finite set \(C\). For all \(v,w\in C\) with \(v^{-1}w\in\pi(K)\) choose an \(h\in K\) with \(\pi(h)=v^{-1}w\). Let \(m\) be so large that \(|h|\le m\) for all these \(h\) and \(|g|\le m\) for all \(g\in P\). The lemma for this \(m\), with the moves \(P\) for both types, gives a chart that serves \(K\). The second type has \(k(D)\) indices for a finitely generated \(D\le A\). The rational rank of \(D\) is at most \(d_i\), so \(k(D)\le(d_i+1)2^{d_i}\) by Theorem 6. We join the two types and add empty sets. \(\square\)

For \(K=1\) and the last remark in Section 3.2 we get the following. If a subgroup \(H\) of a countable group \(Q\) is of finite Hirsch length, then for every finite \(P\subset H\) there is a chart in \(H\) for names on \(Q\) with one type, \(c(H)\) indices and the moves \(P\) that serves all \(K\le Q\) with \(K\cap H=1\). This is enough for free actions.

### 5.3. Charts for all subgroups

Let \(H\) be a countable group. A **rule** on \(H\) with \(k\) indices, the moves \(P\) and the tests \(T\) is given by the same data as a chart with one type: a finite set \(R\subset H\) of representatives and for every \(q>|T|\) sets \(D_1,\ldots,D_k\) of names with \(q\) values and maps \(r_j:D_j\to R\) that have a window. The sets need not contain all names. But if \(K\) is any subgroup of \(H\), if \(z\) is valid for \(K\) and \(T\), and if \(g\in P\) and \(z,gz\in D_j\), then

\[
     r_j(z)^{-1}\,r_j(gz)\,g\in K .
\]

The rule **covers** a subgroup \(K\) if every name that is valid for \(K\) and \(T\) lies in one of the sets \(D_j\).

By Section 3.1 we can also say this with points. Let \(H\) act on a set \(Y\), and let the coloring \(f:Y\to\{0,\ldots,q-1\}\) detect \(T\). Let \(Y_j\) be the set of all \(y\in Y\) with \(z_y\in D_j\), and let \(c_j(y)=r_j(z_y)\,y\) be the center of \(y\in Y_j\). Then the condition above says that for all such \(Y\) and \(f\)

\[
     g\in P,\quad y\in Y_j,\quad gy\in Y_j\quad\Longrightarrow\quad c_j(y)=c_j(gy). \tag{10}
\]

**Lemma 15.** Let a chart for names on \(H\) with one type, \(k\) indices and the moves \(P\) be given that serves \(K\). There are a finite set \(F\subset H\) and a rule with \(k\) indices and the moves \(P\) that covers every subgroup \(K'\) with \(K'\cap F=K\cap F\).

**Proof.** Let \(R\) be the set of representatives of the chart. By Section 3.2 we may assume that its set \(T\) of tests contains \(RPR^{-1}\). Take its sets \(D_j\) and maps \(r_j\) for names with \(|T|+1\) values, and let \(W\) be the window. Put

\[
     U=W\cup R,\qquad U'=U\cup UP,\qquad C=U'\cup TU',\qquad F=C^{-1}C .
\]

*Names with \(|T|+1\) values.* Let \(K'\cap F=K\cap F\), let \(z\) be a name with \(|T|+1\) values that is valid for \(K'\) and \(T\), and let \(g\in P\) with \(z,gz\in D_j\). We show that \(r_j(z)^{-1}r_j(gz)g\in K'\). If \(v,w\in C\), then \(vK=wK\) if and only if \(vK'=wK'\). So \(z\) satisfies the two assumptions for the extension of names in Section 3.1, for \(K\) and \(B=T\). Hence there is a name \(z^*\) that is valid for \(K\) and \(T\) and agrees with \(z\) on \(U'\). For \(u\in U\) we get \((gz^*)(u)=z^*(ug)=z(ug)=(gz)(u)\). Since \(U\) contains the window, \(z^*\) and \(gz^*\) lie in \(D_j\), with \(r_j(z^*)=r_j(z)\) and \(r_j(gz^*)=r_j(gz)\). The chart serves \(K\), and \(RPR^{-1}\subset T\). So the element \(r_j(z)^{-1}r_j(gz)g\) lies in \(K\) by Section 3.2. It also lies in \(F\), because \(R\) and \(RP\) are subsets of \(C\). So it lies in \(K'\).

*More values.* Let \(T'=T'^{-1}\) be a finite set that contains \(1\), \(T\) and \(F\), and let \(q>|T'|\). By Section 4.1 there is a greedy coloring \(c\) of the names with \(q\) values, with the colors \(0,\ldots,|T|\) and computed from \(z\mapsto z(1)\), such that \(c(sz)\ne c(z)\) whenever \(s\in T\) and \(z(s)\ne z(1)\). For a name \(z\) with \(q\) values let \(\bar z\) be the name \(v\mapsto c(vz)\) with \(|T|+1\) values. Then \(\overline{gz}=g\bar z\). If \(z\) is valid for \(K'\) and \(T'\), then \(\bar z\) is valid for \(K'\) and \(T\). Indeed, if \(vK'=wK'\), then \(vz=wz\). If \(s\in T\) and \(svK'\ne vK'\), then \((vz)(s)=z(sv)\ne z(v)=(vz)(1)\), and \(\bar z(sv)\ne\bar z(v)\).

*The rule.* Let \(D'_j\) consist of all names \(z\) with \(q\) values such that \(\bar z\in D_j\), and such that for \(h\in F\) we have \(z(h)=z(1)\) if and only if \(h\in K\). Put \(r'_j(z)=r_j(\bar z)\). All this depends on the values of \(z\) on a finite set. Let \(z\) be valid for \(K'\) and \(T'\). Since \(F\subset T'\), an element \(h\in F\) satisfies \(z(h)=z(1)\) if and only if \(h\in K'\). So if \(z\) lies in some \(D'_j\), then \(K'\cap F=K\cap F\), and the condition for \(z\) follows from the first part for \(\bar z\). Conversely let \(K'\cap F=K\cap F\). Then \(z\) lies in some \(D'_j\), because \(\bar z\) lies in some \(D_j\). \(\square\)

**Lemma 16.** Let \(P=P^{-1}\subset H\) be finite. Let a rule with \(k\) indices, the moves \(P\) and the representatives \(R_1\) be given, and a second rule with \(k\) indices and the moves \(P\cup PR_1^{-1}R_1P\). Then there is a rule with \(k\) indices and the moves \(P\) that covers every subgroup that one of the two rules covers.

**Proof.** Let \(T_1\) and \(T_2\) be the tests of the two rules, and let \(R_2\) be the representatives of the second one. Let \(T=T^{-1}\) be a finite set that contains \(1\), \(T_1\), \(T_2\) and \(R_1R_1^{-1}R_1R_1^{-1}\). Let \(q>|T|\), and let \(H\) act on \(Y\) with a coloring \(f\) with \(q\) values that detects \(T\). We write \(Y^1_j\), \(r^1_j\), \(c^1_j\) and \(Y^2_j\), \(r^2_j\), \(c^2_j\) for the sets, maps and centers of the two rules.

Put \(Y_j=Y^1_j\cup Y^2_j\), and define \(c_j\) on \(Y_j\) as follows. For \(y\in Y^2_j\) let \(c_j(y)=c^2_j(y)\). For \(y\in Y^1_j\setminus Y^2_j\) look for \(p\in P\) and \(w\in Y^1_j\) with

\[
     c^1_j(w)=c^1_j(y),\qquad pw\in Y^2_j . \tag{11}
\]

If there are any, let \(c_j(y)=c^2_j(pw)\). Otherwise let \(c_j(y)=c^1_j(y)\).

*The center \(c_j(y)\) does not depend on the choice of \(p\) and \(w\).* Let \(p'\) and \(w'\) be another choice. Since \(w\) and \(w'\) have the same first center, \(w'\in R_1^{-1}R_1w\). So \(p'w'\in PR_1^{-1}R_1P\,pw\), and \(c^2_j(pw)=c^2_j(p'w')\) by (10) for the second rule.

*The centers satisfy (10) for the moves \(P\).* Let \(g\in P\) and \(y,gy\in Y_j\). If both points lie in \(Y^2_j\), we use (10) for the second rule. Suppose that \(y\notin Y^2_j\) and \(gy\in Y^2_j\). Then \(y\in Y^1_j\), and in (11) we can take \(p=g\) and \(w=y\). So \(c_j(y)=c^2_j(gy)=c_j(gy)\). If \(y\in Y^2_j\) and \(gy\notin Y^2_j\), we argue in the same way with \(g^{-1}\). Finally suppose that neither point lies in \(Y^2_j\). Then both lie in \(Y^1_j\), and \(c^1_j(y)=c^1_j(gy)\) by (10) for the first rule. The definition of \(c_j\) uses only this center, so \(c_j(y)=c_j(gy)\).

*This is a rule.* In (11) we have \(w=sy\) with \(s=r^1_j(z_w)^{-1}r^1_j(z_y)\in R_1^{-1}R_1\). So there are only finitely many pairs \((p,s)\) to test, and we take the first one in a fixed order. The name of \(y\) shows which pairs satisfy (11). To see this for the equation, note that the two centers \(c^1_j(sy)\) and \(c^1_j(y)\) differ by the element \(r^1_j(sz_y)\,s\,r^1_j(z_y)^{-1}\) of \(T\). So they are equal if and only if \(f\) has the same value at both, that is, if \(z_y\) has the same value at \(r^1_j(sz_y)s\) and at \(r^1_j(z_y)\). Hence \(Y_j\) and \(c_j\) come from sets of names and from maps \(r_j\) that have a window, with representatives in \(R_2\cup R_2PR_1^{-1}R_1\cup R_1\). If one of the two rules covers the stabilizer of \(y\), then \(y\) lies in some \(Y_j\). \(\square\)

**Proof of Theorem 12.** A polycyclic group is finitely generated, and its subgroups are polycyclic, because we can intersect them with the series. So all subgroups of \(H\) are finitely generated, and there is no infinite strictly increasing chain of subgroups of \(H\). Moreover, \(H\) has a polycyclic normal subgroup \(M\) of finite index. The derived subgroups of \(M\) are normal in \(H\), they reach \(1\), and their factors are finitely generated abelian groups. So \(H\) is of finite Hirsch length. Let \(k=k(H)\) be the number \(c(H)\) of Proposition 14 for this chain.

We claim that for every subgroup \(K\) of \(H\) and every finite \(P\subset H\) there is a rule with \(k\) indices and the moves \(P\) that covers all subgroups \(K'\ge K\). Suppose that this is false. Since there are no infinite increasing chains, there is a \(K\) for which it is false, while it is true for all larger subgroups. Let \(P\) be given. We may assume that \(P=P^{-1}\). By Proposition 14 and Lemma 15 there are a finite set \(F\) and a rule with \(k\) indices and the moves \(P\) that covers all \(K'\) with \(K'\cap F=K\cap F\). Let \(f_1,\ldots,f_l\) be the elements of \(F\setminus K\), and let \(K_i>K\) be generated by \(K\) and \(f_i\). For \(K_i\) there are rules with \(k\) indices for all finite sets of moves, and they cover all \(K'\ge K_i\). By Lemma 16 we can merge our rule with such rules for \(K_1,\ldots,K_l\), one after the other. The moves of each rule are chosen after the merge before it. The result covers all \(K'\ge K\), because \(K'\cap F=K\cap F\) or \(K'\) contains some \(f_i\). This contradicts the choice of \(K\).

For \(K=1\) we get a rule that covers all subgroups. Put all names that lie in none of the sets \(D_j\) into \(D_1\), with the representative \(1\). Such a name is not valid for any subgroup, and if \(z\) is valid for \(K\), then \(gz\) is valid for \(gKg^{-1}\). So the condition on \(r_j(z)^{-1}r_j(gz)g\) still holds. It implies (2), because \(z\) is constant on the cosets of \(K\). Hence we have a chart that serves all subgroups of \(H\). \(\square\)

## 6. Records, cells and division

### 6.1. Records and their comparison

[W] attaches to each point of a space a sequence of binary records and compares two points through their records at late dates. Let \(\Gamma\) be a countable group with a length as in Section 4.2. A **system of records** over \(\Gamma\) consists of the following.

- A standard Borel space \(X\) on which \(\Gamma\) acts by Borel automorphisms, and a countable Borel equivalence relation \(\sim\) on \(X\) that contains the orbit relation of \(\Gamma\). We call \(\sim\) the **ambient relation**. There are Borel maps \(f_0,f_1,\ldots\) from \(X\) to \(X\) such that the class of \(x\) is \(\{f_0(x),f_1(x),\ldots\}\).
- Numbers \(x[t,j]\in\{0,1\}\) for \(x\in X\) and \(t,j\in\mathbb N\), which are Borel functions of \(x\). We call \(t\) a **date** and \(x[t,0],x[t,1],\ldots\) the **entries** of \(x\) at the date \(t\). The point \(x\) is **active** at \(t\) if \(x[t,0]=1\). If \(x\) is not active at \(t\), then all its entries at \(t\) are \(0\).
- *Recurrence.* For all \(x\in X\) and \(m,l,a\in\mathbb N\) there is an \(a'\ge a\) such that all points \(vx\) with \(|v|\le mt^2\) are active at every date \(t\) with \(a'<t\le a'+l\).

Let \(N\ge0\). A date \(t\) is an **\(N\)-opening** of \(x\) if \(t\ge2N\) and all points \(vx\) with \(|v|\le N\) are active at all dates \(s\) with \(t-N<s\le t\). Let \(S_N(x)\) be the smallest set of dates with the following two properties. It contains all \(N\)-openings of \(x\). If \(h\in S_N(x)\) and \(h<t\), and if some point \(vx\) with \(N|v|\le h^2\) is active at \(t\), then \(t\in S_N(x)\). Write \(x\to_Ny\) if

\[
   h\in S_N(x),\ t>h,\ N|v|\le h^2,\ j\le h\quad\Longrightarrow\quad (vx)[t,j]=(vy)[t,j],
\]

and \(x\approx_Ny\) if \(x\to_Ny\) and \(y\to_Nx\). So from a date \(h\) in \(S_N(x)\) on, one compares the first entries on a ball around \(x\) that grows with \(h\).

For \(p\ge1\) let \(J_p(x,g,y)\) mean that

\[
    x\sim y,\qquad |g|\le p,\qquad y\approx_{12^p}gx,\qquad x\approx_{12^p}g^{-1}y .
\]

Let \(J_0(x,g,y)\) mean that \(x=y\) and \(g=1\). Read \(J_p(x,g,y)\) as “\(g\) leads from \(x\) to \(y\) at cost at most \(p\)”. We write \(J_p(x,\cdot,y)\) if \(J_p(x,g,y)\) holds for some \(g\).

**Lemma 17.** For every system of records the following holds.

1. If \(x\approx_Ny\) and \(N\le M\), then \(x\approx_My\).
2. If \(x\approx_Ny\) and \(y\approx_Nz\), then \(x\approx_{2N}z\).
3. If \(x\approx_Ny\), then \(gx\approx_{2N+|g|}gy\).
4. If \(x\sim y\), \(y\approx_Ngx\) and \(p\ge\max(1,2N+|g|)\), then \(J_p(x,g,y)\).
5. The relations \(J_p\) are Borel and satisfy

\[
\begin{aligned}
 &J_p(x,g,y)\Rightarrow J_q(x,g,y)\quad(p\le q),\qquad J_p(x,g,y)\Rightarrow J_p(y,g^{-1},x),\\
 &J_p(x,g,y)\wedge J_q(y,f,z)\Rightarrow J_{p+q}(x,fg,z),\qquad J_0(x,1,x).
\end{aligned}\tag{12}
\]

**Proof.** Note that \(h\ge2N\) for all \(h\in S_N(x)\).

1. Every \(M\)-opening is an \(N\)-opening, and \(M|v|\le h^2\) implies \(N|v|\le h^2\). So \(S_M(x)\subset S_N(x)\), and \(x\to_Ny\) implies \(x\to_My\).

2. We show that \(x\to_Ny\) implies \(S_{2N}(x)\subset S_N(y)\). Let \(t\) be a \(2N\)-opening of \(x\). Then \(t-N\) is an \(N\)-opening of \(x\), so \(t-N\in S_N(x)\). For \(|v|\le N\) we have \(N|v|\le(t-N)^2\). So at the dates \(s\) with \(t-N<s\le t\) the points \(vx\) and \(vy\) have the same entry \(0\), and \(t\) is an \(N\)-opening of \(y\). Now let \(h\in S_{2N}(x)\cap S_N(y)\), let \(h<t\) and \(2N|v|\le h^2\), and let \(vx\) be active at \(t\). By part 1, \(h\in S_N(x)\), so \(vy\) is active at \(t\) as well, and \(t\in S_N(y)\). This proves the inclusion. If \(y\to_Nz\) too, then for \(h\in S_{2N}(x)\), \(t>h\), \(2N|v|\le h^2\) and \(j\le h\) we get \((vx)[t,j]=(vy)[t,j]=(vz)[t,j]\), because \(h\) lies in \(S_N(x)\) and in \(S_N(y)\). So \(x\to_{2N}z\). The other direction is the same.

3. Let \(M=2N+|g|\). If \(h\ge2M\) and \(M|v|\le h^2\), then \(N|vg|\le h^2\). For \(|v|\ge|g|\) this holds because \(N(|v|+|g|)\le2N|v|\), and for \(|v|<|g|\) because \(N(|v|+|g|)\le2N|g|\le M^2\). Next, \(S_M(gx)\subset S_N(x)\). Indeed, an \(M\)-opening of \(gx\) is an \(N\)-opening of \(x\), since \(wx=(wg^{-1})gx\) and \(|wg^{-1}|\le M\) for \(|w|\le N\). And if \(vgx\) is active at \(t\) with \(M|v|\le h^2\), then \(N|vg|\le h^2\). So \(x\to_Ny\) implies \(gx\to_Mgy\).

4. By parts 1 and 3, \(y\approx_Ngx\) implies \(g^{-1}y\approx_{2N+|g|}x\), and \(2N+|g|\le p\le12^p\).

5. Only the third rule needs a proof, and only for \(p,q\ge1\). Let \(r=\max(p,q)\), so \(r+1\le p+q\). From \(y\approx_{12^r}gx\) we get \(fy\approx_Mfgx\) with \(M=2\cdot12^r+r\le3\cdot12^r\). Together with \(z\approx_{12^r}fy\) this gives \(z\approx_{2M}fgx\), and \(2M\le12^{r+1}\le12^{p+q}\). The relation \(x\approx_{12^{p+q}}(fg)^{-1}z\) follows in the same way, with the roles of \(x\) and \(z\) exchanged. All relations are Borel, because the quantifiers range over countable sets. \(\square\)

Write \(x\;E\;y\) if \(J_p(x,g,y)\) for some \(p\) and \(g\). By (12) this is an equivalence relation. It is Borel and contained in \(\sim\), and it contains the orbit relation of \(\Gamma\), because \(J_p(x,g,gx)\) holds for \(p=|g|+1\) by part 4 with \(N=0\). The elements \(g\) with \(J_p(x,g,x)\) for some \(p\) form a subgroup \(K_x\) of \(\Gamma\). If \(x\sim gx\) and \(x\approx_Ngx\) for some \(N\), then \(g\in K_x\).

If a statement about a point \(y\sim x\) is Borel, then so is the statement that it holds for some \(y\sim x\), or for all of them, because it is enough to test the points \(f_i(x)\). We use this without further mention.

**Lemma 18.** Let \(\Gamma\) act by Borel automorphisms on a standard Borel space \(X\). There is a system of records on \(X\), with the orbit relation as ambient relation, such that \(J_p(x,g,y)\) implies \(y=gx\).

**Proof.** Let \(x\mapsto(\xi_j(x))_{j\ge1}\) be a Borel injection of \(X\) into the space of binary sequences. Put \(x[t,0]=1\) and \(x[t,j]=\xi_j(x)\) for all \(t\) and all \(j\ge1\). All points are active at all dates, so recurrence holds. Suppose that \(y\approx_Ngx\), and let \(j\ge1\). There is an \(N\)-opening \(h\ge j\) of \(y\). The comparison of the entry \(j\) at the date \(h+1\) with \(v=1\) gives \(\xi_j(y)=\xi_j(gx)\). So \(y=gx\). \(\square\)

For these records \(E\) is the orbit relation, and \(K_x\) is the stabilizer of \(x\).

### 6.2. Small sets

A set \(P\subset X\) is **small** if there are Borel equivalence relations \(R_0\subset R_1\subset\cdots\) on \(X\) such that \(x\;R_p\;y\) implies \(J_p(x,\cdot,y)\), and such that for \(x\in P\) and \(x\;E\;y\) there is a \(p\) with \(x\;R_p\;y\). The records are **regular** if \(X\) is small.

**Lemma 19.** For every system of records the following holds.

1. Every small set lies in an \(E\)-invariant small Borel set.
2. A countable union of small sets is small.
3. Let \(R_0,R_1,\ldots\) be Borel equivalence relations such that for all \(n\) and \(x\) there is an \(m\) for which \(x\;R_n\;y\) implies \(J_m(x,\cdot,y)\). Let \(P\) be a set such that \(x\in P\) and \(x\;E\;y\) imply \(x\;R_n\;y\) for all large \(n\). Then \(P\) is small.
4. If the records in Lemma 18 are regular, then the action is hyperfinite.

**Proof.**

1. Let \(R_p\) be as in the definition. Consider all points \(x\) such that for every \(y\) with \(x\;E\;y\) there is a \(p\) with \(x\;R_p\;y\). They form a Borel set that contains \(P\) and is small. It is \(E\)-invariant because the relations \(R_p\) increase.

2. For each of the given sets take relations as in the definition, and let \(P_i\) be the corresponding set from part 1. On the \(E\)-class of a point use the relations that belong to the first \(P_i\) that contains the class, or those for \(i=0\) if there is none.

3. Let \(T_k=\bigcap_{n\ge k}R_n\). These are increasing Borel equivalence relations. Let \(x\;R'_m\;y\) mean that \(x=y\), or that for some \(k\) we have \(x\;T_k\;y\) and \(J_m(z,\cdot,w)\) for all \(z,w\) in the \(T_k\)-class of \(x\). The relations \(R'_m\) are equivalence relations, since of two classes for \(k\le k'\) that meet, the one for \(k'\) contains the other. They increase with \(m\). Let \(x\in P\) and \(x\;E\;y\). Then \(x\;T_k\;y\) for some \(k\), and by assumption there is an \(m\) with \(J_m(x,\cdot,z)\) for all \(z\) in the \(T_k\)-class of \(x\). So \(x\;R'_{2m}\;y\).

4. If \(x\;R_p\;y\), then \(y=gx\) with \(|g|\le p\). So the classes of \(R_p\) are finite, and \(E\) is the union of these relations. \(\square\)

Hence it is enough to prove that all systems of records over the groups in Theorems 1 and 2 are regular, or at least the records of their actions.

### 6.3. Transfer

The following theorem of [W] is the reason for working with records. It provides two sets of data, numbered by \(i=0,1\). The *readings* \(\theta_i\) decide whether two points can be compared, and the finitely many *colors* \(\kappa_{i,s}\) detect whether the readings at \(x\) and \(sx\) agree. Both are carried along comparisons.

**Theorem 20 (RayjunWang [W, `Sys.transfer`]).** There is a finite set \(\mathcal C\) with the following property. Let a system of records over \(\Gamma\) on \(X\) be given, let \(n,N\ge0\), and let \(F\subset\Gamma\) be finite. There are Borel sets \(Z_0,Z_1\subset X\), a Borel map \(\chi:X\to\{0,1\}\), Borel maps \(\theta_0,\theta_1\) from \(X\) to a standard Borel space, Borel maps \(\kappa_{i,s}:X\to\mathcal C\) for \(i\in\{0,1\}\) and \(s\in\Gamma\), and a number \(M\) such that

- **(T1)** \(J_n(x,\cdot,z)\) implies \(z\in Z_{\chi(x)}\),
- **(T2)** \(\kappa_{i,s}(sx)=\kappa_{i,s}(x)\) implies \(\theta_i(sx)=\theta_i(x)\),
- **(T3)** \(\theta_i(x)=\theta_i(y)\) implies \(x\approx_My\),
- **(T4)** if \(x\in Z_i\), \(x\sim y\), \(y\approx_Ngx\) and \(g,a,s\in F\), then \(\theta_i(ay)=\theta_i(agx)\) and \(\kappa_{i,s}(ay)=\kappa_{i,s}(agx)\).

### 6.4. From charts to cells

A **family** on a Borel set \(Y\subset X\) consists of a Borel set \(D\subset Y\), its **domain**, and a Borel equivalence relation on \(D\) that is contained in \(\sim\). The equivalence classes are called **cells**. Let \(T\) be a relation on \(X\). The family is **separated** for \(T\) if any two points \(x,y\) of its domain with \(T(x,y)\) lie in the same cell. Several families **cover** a point if it lies in the domain of one of them.

**Proposition 21.** Let a system of records over \(\Gamma\) on \(X\) and a chart for the names on \(\Gamma\) be given, with \(c_i\) indices, moves \(P_i\) and representatives \(R_i\) for the types \(i\in I\). There is a finite set \(F\subset\Gamma\) with the following property. Let \(Y\subset X\) be a Borel set and \(N\ge0\) a number. Suppose that for every \(x\in Y\) there is a subgroup \(L\le K_x\) such that the chart serves \((L,K_x)\) and \(x\approx_Ngx\) for all \(g\in F\cap L\). Then there are \(2c_i\) families on \(Y\) for each type \(i\) and a number \(M\) such that

1. all these families together cover \(Y\),
2. if \(x\sim y\) lie in the domain of one family of type \(i\) and \(y\approx_Ngx\) for some \(g\in P_i\), then \(x\) and \(y\) lie in the same cell,
3. if \(x\) and \(y\) lie in a cell of a family of type \(i\), then \(y\approx_Mgx\) for some \(g\in R_i^{-1}R_i\).

If the chart lies in a subgroup \(H\), then we can choose \(F\subset H\).

**Proof.** Let \(T\) be the set of tests of the chart, and let \(B=B^{-1}\) be a finite set that contains \(1\), \(T\) and all sets \(R_iP_iR_i^{-1}\). Let \(q=|B|+1+|\mathcal C|^{|B|}\), with \(\mathcal C\) from Theorem 20, and fix an injection of \(\mathcal C^B\) into \(\{0,\ldots,q-1\}\). The chart gives sets \(D_{ij}\) of names with \(q\) values, maps \(r_{ij}\), and a window. Let \(U\) be the union of the window and all \(R_i\), and put

\[
   U'=U\cup\bigcup_iUP_i,\qquad C=U'\cup BU',\qquad F=\bigcup_iP_i\cup C\cup B\cup C^{-1}C .
\]

Let \(Y\) and \(N\) be given. Apply Theorem 20 with \(n=0\), with this \(N\) and with \(F\). For \(x\in X\) and \(e\in\{0,1\}\) let \(z^e_x\) be the name on \(\Gamma\) whose value at \(v\) is the number of the list \((\kappa_{e,s}(vx))_{s\in B}\). We use two facts.

- **(a)** If \(wv^{-1}\in B\) and \(z^e_x(v)=z^e_x(w)\), then \(\theta_e(vx)=\theta_e(wx)\). This is (T2) at the point \(vx\) for \(s=wv^{-1}\).
- **(b)** If \(x\in Z_e\), \(x\sim y\), \(y\approx_Ngx\), \(g\in F\) and \(v\in C\), then \(z^e_y(v)=z^e_x(vg)\) and \(\theta_e(vy)=\theta_e(vgx)\). This is (T4) for \(a=v\).

*Valid names.* Let \(x\in Y\cap Z_e\), and let \(L\) be a group as in the assumption. Then some name \(z\) is valid for \((L,K_x)\) and \(B\) and agrees with \(z^e_x\) on \(U'\). We check the two assumptions for the extension of names in Section 3.1. First let \(v,w\in C\) with \(g=v^{-1}w\in L\). Then \(g\in F\), so \(x\approx_Ngx\), and (b) with \(y=x\) gives \(z^e_x(v)=z^e_x(w)\). Now let \(v\in U'\) and \(s\in B\) with \(z^e_x(sv)=z^e_x(v)\). By (a) and (T3), \(vx\approx_{M'}svx\) for some \(M'\). By Lemma 17 we may shift by \(v^{-1}\), and we get \(v^{-1}sv\in K_x\), that is, \(svK_x=vK_x\).

*The families.* For a type \(i\), an index \(j\le c_i\) and \(e\in\{0,1\}\) take the set of all \(x\in Y\cap Z_e\) with \(z^e_x\in D_{ij}\) as domain. For such a point put \(\varrho(x)=r_{ij}(z^e_x)\in R_i\). Two points \(x\sim y\) of the domain lie in one cell if \(\theta_e(\varrho(x)x)=\theta_e(\varrho(y)y)\). By (C1) this defines a family. There are \(2c_i\) of them for the type \(i\). We prove the three statements.

1. Let \(x\in Y\) and \(e=\chi(x)\). By (T1) for \(z=x\) we have \(x\in Z_e\), and \(z^e_x\) lies in some \(D_{ij}\).

2. Let \(x\) and \(y\) be as in the statement, and let \(z\) be the valid name for \(x\). For \(v\in U\) we have \(z(v)=z^e_x(v)\), and by (b) \((gz)(v)=z(vg)=z^e_x(vg)=z^e_y(v)\). Since \(U\) contains the window, \(z\) and \(gz\) lie in \(D_{ij}\), with \(r_{ij}(z)=\varrho(x)\) and \(r_{ij}(gz)=\varrho(y)\). Write \(v=\varrho(x)\) and \(w=\varrho(y)\). By (2), \(z(v)=z(wg)\). Hence \(z^e_x(v)=z^e_x(wg)\), where \(wgv^{-1}\in B\). Now (a) gives \(\theta_e(vx)=\theta_e(wgx)\), and (b) gives \(\theta_e(wgx)=\theta_e(wy)\). So \(x\) and \(y\) lie in one cell.

3. Let \(x\) and \(y\) lie in one cell, and let \(v,w\) be as before. By (T3), \(wy\approx_{M'}vx\) with a number \(M'\) that depends only on the data from Theorem 20. By Lemma 17, \(y\approx_{2M'+|w|}w^{-1}vx\), and \(w^{-1}v\in R_i^{-1}R_i\).

If the chart lies in \(H\), then so do all the finite sets above. \(\square\)

### 6.5. Division

A **home** is an increasing sequence \(H_0\subset H_1\subset\cdots\) of Borel equivalence relations on \(X\) that are contained in the ambient relation, such that every pair \(x\;E\;y\) belongs to some \(H_n\). These relations may join points that are not related by \(E\). In the simplest home every \(H_n\) is the ambient relation.

Fix a home. Let \(B_n(x,y)\) mean that \(x\;H_n\;y\) and \(J_n(x,\cdot,y)\). Let numbers \(k_0,k_1,\ldots\) be given, and for each \(n\) a collection \(\mathcal F_n\) of \(k_n\) families on \(X\). Let \(c_n(x,y)\) mean that \(x=y\) or that \(x\) and \(y\) lie in a cell of a family in \(\mathcal F_n\). Let \(C_0\) be equality, and put

\[
  D_n=B_n\cup C_n,\qquad T_n=D_n^{\,4k_{n+1}+4},\qquad
  C_{n+1}=D_n^{\,2k_{n+1}+2}\circ c_n\circ D_n^{\,2k_{n+1}+2}, \tag{13}
\]

where \(D^a\) stands for paths of \(a\) steps. The collection \(\mathcal F_n\) is **controlled** if for all \(x\) and \(p\) there is a \(q\) such that \(B_p(x,y)\) and \(c_n(y,z)\) imply \(B_q(x,z)\).

**Proposition 22.** Suppose that for every \(n\) the collection \(\mathcal F_n\) is controlled and its families are separated for \(T_n\). Let \(P\subset X\) be a set such that for \(x\in P\) and \(x\;E\;y\) the point \(y\) is covered by \(\mathcal F_n\) for all large \(n\). Then \(P\) is small.

**Proof.** We construct Borel equivalence relations \(O_{n,d}\) on \(X\) for \(n\ge0\) and \(0\le d\le k_{n+1}\). Suppose that for a stage \(n\) we have equivalence relations \(I_{n,1},\ldots,I_{n,k_n}\) contained in \(C_n\). For \(n=0\) they are equality. Let \(F_{n,1},\ldots,F_{n,k_n}\) be the families in \(\mathcal F_n\). For \(0\le d\le k_{n+1}\) let

\[
     S^d_i=I_{n,i}\circ D_n^{\,2d}\circ I_{n,i}\subset D_n^{\,2k_{n+1}+2} .
\]

Enlarge the family \(F_{n,i}\) as follows. The new domain consists of all \(x\) with \(S_i^d(x,u)\) for some \(u\) in the domain of \(F_{n,i}\). Two points \(x\) and \(y\) of it lie in one cell if \(S_i^d(x,u)\) and \(S_i^d(v,y)\) for some \(u,v\) in one cell of \(F_{n,i}\). If \(u,u'\) are points of the domain of \(F_{n,i}\) with \(S_i^d(x,u)\) and \(S_i^d(x,u')\), then \(T_n(u,u')\), so they lie in one cell. Hence this is again a family, and we call it \(F^d_{n,i}\). Let \(x\;O_{n,d}\;y\) mean that \(x=y\), or that the least \(i\) for which \(F^d_{n,i}\) covers \(x\) is also the least one for \(y\), and \(x\) and \(y\) lie in one cell of \(F^d_{n,i}\) for this \(i\). This is an equivalence relation contained in \(C_{n+1}\). Put \(I_{n+1,d}=O_{n,d}\) for \(1\le d\le k_{n+1}\).

*Counting.* Let \(D_n(x,y)\) hold, and let \(\mathcal F_n\) cover \(x\) and \(y\). Let \(s_n\) be the number of those \(i\) for which \((x,y)\notin I_{n,i}\). Let \(\epsilon_n=1\) if \((x,y)\notin O_{n,0}\), and \(\epsilon_n=0\) otherwise. We claim that

\[
      \epsilon_n+s_{n+1}\le s_n. \tag{14}
\]

The left side is the number of all \(d\in\{0,\ldots,k_{n+1}\}\) with \((x,y)\notin O_{n,d}\). For such a \(d\) let \(i\) be the least index for which \(F^d_{n,i}\) covers \(x\) or \(y\). There is one, because \(F^d_{n,i}\) covers all points that \(F_{n,i}\) covers. Then \(x\) and \(y\) do not lie in one cell of \(F^d_{n,i}\). We say that \(d\) is charged to \(i\).

If \(d\) is charged to \(i\), then \((x,y)\notin I_{n,i}\). Suppose for example that \(S^d_i(x,u)\) with \(u\) in the domain of \(F_{n,i}\). If \((x,y)\in I_{n,i}\), then also \(S^d_i(y,u)\), and \(x\) and \(y\) lie in one cell of \(F^d_{n,i}\).

Different numbers \(d<d'\) are not charged to the same \(i\). Suppose for example that \(S^d_i(x,u)\) as before. Then \(D_n(x,y)\) and \(I_{n,i}\subset D_n\) give \(S^{d'}_i(x,u)\) and \(S^{d'}_i(y,u)\), because the path in the middle becomes longer by at most two steps. So \(x\) and \(y\) lie in one cell of \(F^{d'}_{n,i}\), and \(d'\) is not charged to \(i\). This proves (14).

*End of the proof.* Let \(x\in P\) and \(x\;E\;y\). For all large \(n\) the collection \(\mathcal F_n\) covers \(x\) and \(y\), and \(B_n(x,y)\) holds. So by (14) the numbers \(s_n\) do not increase from some \(n\) on. They become constant, and then \(\epsilon_n=0\), that is, \(x\;O_{n,0}\;y\). It remains to check the assumption of Lemma 19.3 for the relations \(O_{n,0}\subset C_{n+1}\). By induction on \(n\), for all \(x\) and \(p\) there is a \(q\) such that \(B_p(x,y)\) and \(C_n(y,z)\) imply \(B_q(x,z)\). This property holds for equality and for \(B_m\), it passes to unions and compositions, and it holds for \(c_n\) by assumption. For \(p=0\) and \(y=x\) it says that \(C_n(x,z)\) implies \(B_q(x,z)\), with \(q\) depending on \(x\) and \(n\) only. So \(P\) is small. \(\square\)

A pair in \(T_n\) is joined by a path of at most \(\ell_n\) steps, each of the form \(B_i\) with \(i\le n\) or \(c_i\) with \(i<n\). The number \(\ell_n\) depends on \(k_1,\ldots,k_{n+1}\) only. So the number of families at stage \(n+1\) has to be known when the families of stage \(n\) are built.

## 7. Locally virtually polycyclic groups

In this section all kernels are trivial. We combine Theorem 12 with Propositions 21 and 22. The difficulty is that Proposition 21 needs one bound for the comparisons \(x\approx_Ngx\) with \(g\in K_x\), while the cost of returning to \(x\) may be unbounded on \(X\).

### 7.1. Returns

Let a system of records over \(\Gamma\) on \(X\) be given. For a subgroup \(H\le\Gamma\) let \(m_H(x)\) be the least \(m\) such that \(K_x\cap H\) is generated by the elements \(g\in H\) with \(J_m(x,g,x)\).

**Lemma 23.** Let \(H\) be a subgroup of \(\Gamma\) such that all subgroups of \(H\) are finitely generated.

1. The number \(m_H(x)\) exists for every \(x\).
2. If \(J_p(x,h,y)\), then \(m_H(y)\le m_{h^{-1}Hh}(x)+2p\). For \(h\in H\) this says \(m_H(y)\le m_H(x)+2p\).
3. For all \(m\) and all finite \(F\subset H\) there is a \(b\) such that \(J_b(x,g,x)\) whenever \(m_H(x)\le m\) and \(g\in F\cap K_x\).
4. For all \(m\) and all \(H'\le H\) there is a \(b\) such that \(m_{H'}(x)\le b\) whenever \(m_H(x)\le m\).

**Proof.**

1. The group \(K_x\cap H\) has a finite set of generators. Take the largest of their costs.

2. By (12), \(K_y=hK_xh^{-1}\). So conjugation by \(h\) maps \(K_x\cap h^{-1}Hh\) onto \(K_y\cap H\), and \(J_m(x,g,x)\) implies \(J_{m+2p}(y,hgh^{-1},y)\).

3. If \(m_H(x)\le m\), then \(K_x\cap H\) is generated by \(E=\{g\in H:J_m(x,g,x)\}\). All elements of \(E\) have length at most \(m\), so only finitely many sets \(E\) can occur. For each of them, and for each \(g\in F\) in the group that it generates, write \(g\) as a product of elements of \(E\) and their inverses. If there are \(l\) factors, then \(J_{lm}(x,g,x)\). Take the largest of these numbers \(lm\).

4. For each of the sets \(E\) in part 3, the group \(\langle E\rangle\cap H'\) has a finite set of generators. Use the argument of part 3 for all these generators. \(\square\)

### 7.2. Bands

**Lemma 24.** Let \(T\) be a symmetric relation on \(X\), let \(h:X\to\mathbb N\) be a Borel map, and let \(u_0<u_1<\cdots\) be numbers such that \(T(x,y)\) and \(h(x)\le u_i\) imply \(h(y)\le u_{i+1}\). For each \(i\) let \(k\) families on the set \(\{h\le u_i\}\) be given that cover it and are separated for \(T\). Then there are \(2k\) families that cover \(X\) and are separated for \(T\). Each of their cells lies in a cell of a given family for some \(i\), and for every point \(x\) of the cell \(i\) is the least number with \(h(x)\le u_i\).

**Proof.** Let \(b(x)\) be the least \(i\) with \(h(x)\le u_i\). If \(T(x,y)\), then \(b(x)\) and \(b(y)\) differ by at most \(1\). For \(e\in\{0,1\}\) and \(1\le j\le k\) take the points \(x\) such that \(b(x)-e\) is even and \(x\) is in the domain of the \(j\)-th family for \(i=b(x)\). Two of these points lie in one cell if they have the same \(b\) and lie in one cell of that family. Suppose that \(T(x,y)\) holds for two of them. Then \(b(x)\) and \(b(y)\) differ by at most \(1\) and have the same parity, so they are equal. Since the given families are separated, \(x\) and \(y\) lie in one cell. The definition uses countably many Borel conditions. \(\square\)

### 7.3. Records over these groups

**Proposition 25.** All systems of records over a countable locally virtually polycyclic group \(\Gamma\) are regular.

**Proof.** We use Proposition 22 with the home in which every \(H_n\) is the ambient relation. Let \(\Gamma_n\) be generated by the elements of length at most \(n\). It is virtually polycyclic, so all its subgroups are finitely generated. Let \(k(\Gamma_n)\) be the number of Theorem 12 and put \(k_n=4k(\Gamma_n)\). Write \(m_n\) for the function \(m_{\Gamma_n}\) of Section 7.1. It is Borel, because \(\Gamma\) is countable.

We construct collections \(\mathcal F_0,\mathcal F_1,\ldots\) of \(k_n\) families that cover \(X\) and are separated for the relations \(T_n\) in (13). For each \(n\) there will be a nondecreasing function \(\beta_n\) such that

\[
   c_n(x,y)\ \Longrightarrow\ J_b(x,g,y)\ \text{ for some } g\in\Gamma_n \text{ and } b=\beta_n(m_n(x)). \tag{15}
\]

Suppose that this is done below \(n\). Consider a step from \(x\) to \(y\) in a path that belongs to \(T_n\). It has a letter in \(\Gamma_n\). Its cost is at most \(n\), or by (15) at most \(\beta_i(m_i(x))\) for some \(i<n\). By Lemma 23.4, \(m_i(x)\) has a bound that depends on \(m_n(x)\) only. So the same holds for the cost of the step. By Lemma 23.2, the step changes \(m_n\) by at most twice its cost. The path has at most \(\ell_n\) steps. So there are nondecreasing functions \(\varepsilon\) and \(\delta\) such that \(T_n(x,y)\) implies \(m_n(y)\le\varepsilon(m_n(x))\), and also \(J_c(x,g,y)\) for some \(g\in\Gamma_n\) and \(c=\delta(m_n(x))\).

Choose \(u_0<u_1<\cdots\) with \(u_{i+1}\ge\varepsilon(u_i)\), and let \(Y_i=\{m_n\le u_i\}\). Let \(P\) be the finite set of all \(g\in\Gamma_n\) with \(|g|\le\delta(u_i)\). By Theorem 12 there is a chart in \(\Gamma_n\) for names on \(\Gamma\) with \(k(\Gamma_n)\) indices and the moves \(P\) that serves all subgroups of \(\Gamma\). Let \(F\subset\Gamma_n\) be the finite set in Proposition 21 for this chart. By Lemma 23.3 there is a \(b\) with \(J_b(x,g,x)\) for all \(x\in Y_i\) and \(g\in F\cap K_x\). Let \(N=12^a\) with \(a\ge\max(b,\delta(u_i))\). Proposition 21 with \(L=K_x\) gives \(2k(\Gamma_n)\) families that cover \(Y_i\). They are separated for \(T_n\), because a pair of points \(x,y\in Y_i\) in \(T_n\) satisfies \(y\approx_Ngx\) for some \(g\in P\). By part 3 of the proposition and Lemma 17.4, any two points \(x,y\) of a cell satisfy \(J_{b'}(x,g,y)\) for some \(g\in\Gamma_n\), with one bound \(b'\) for all these cells. Lemma 24 joins the families for all \(i\) into \(4k(\Gamma_n)=k_n\) families that cover \(X\) and are separated for \(T_n\). They satisfy (15).

It remains to show that \(\mathcal F_n\) is controlled. Let \(J_p(x,h,y)\) and \(c_n(y,z)\). By Lemma 23.2, \(m_n(y)\le m_{h^{-1}\Gamma_nh}(x)+2p\). Since \(|h|\le p\), only finitely many \(h\) are possible. So \(m_n(y)\) has a bound that depends on \(x\) and \(p\) only, and (15) gives \(J_q(x,\cdot,z)\) with \(q\) depending on \(x\) and \(p\). By Proposition 22 with \(P=X\) the records are regular. \(\square\)

## 8. One more normal subgroup: return tests

Let \(A\) be a normal subgroup of \(\Gamma\), and suppose that we can handle all records over \(\Gamma/A\). To pass to \(\Gamma\) we need bounds for the cost at which some elements of \(\Gamma\) return to a point. In this section we get such bounds on the classes of a home.

**Proposition 26.** Let a system of records over \(\Gamma\) on \(X\) be given. Let \(A\) be a tractable normal subgroup of \(\Gamma\) such that all systems of records over \(\Gamma/A\) are regular. Let \(T_0,T_1,\ldots\) be subsets of \(\Gamma\) that are invariant under conjugation by \(A\). Then \(X\) is the union of a small set and of countably many \(E\)-invariant Borel sets \(V\) of the following kind. There is a home \(H_0\subset H_1\subset\cdots\) such that for every \(j\) and every class \(C\) of every \(H_m\) there is a number \(b\) with the following property. If \(y\in C\cap V\) and \(T_j\) meets \(K_y\), then \(J_b(y,g,y)\) for some \(g\in T_j\).

The proof occupies the rest of this section. The plan is as follows. We attach to each point \(x\) one slot for every element of \(Q=\Gamma/A\). At each date \(p\) we enlarge two equivalence relations on the slots. Once two slots are related, they stay related, and they are compared by an element of \(A\) at bounded cost. Whether the relations grow as much as we want is recorded by a signal. The signals form records over \(Q\) on the space of slots, and we write the results of our tests into the same records. Since records over \(Q\) are regular, a test that succeeds at one slot succeeds uniformly on the classes of a home.

### 8.1. Slots

Let \(\pi:\Gamma\to Q\) be the projection. Fix a length on \(Q\) as well, and for each \(u\in Q\) an element \(\sigma(u)\in\Gamma\) with \(\pi(\sigma(u))=u\), where \(\sigma(1)=1\). A **slot** is a pair \(\alpha=(x,u)\) in \(X\times Q\). We call \(x\) its root and \(u\) its address, and we put \([\alpha]=\sigma(u)x\). For \(p\ge0\) let

\[
   Q_p=\{u\in Q:|u|\le10(p+1)^3\},\qquad h_p=1+\max_{u\in Q_p}|\sigma(u)|,\qquad \Lambda_p=A_{2h_p+p},
\]

with \(A_r\) as in Section 4.2. The group \(\Lambda_p\) is finitely generated, and these groups increase with \(p\). By Lemma 17.4 we have \(J_{h_p}(x,\sigma(u),{[x,u]})\) for \(u\in Q_p\). So (12) gives for \(u,w\in Q_p\)

\[
\begin{aligned}
    J_s(x,g,y)&\Longrightarrow J_{2h_p+s}\big([x,u],\ \sigma(w)g\sigma(u)^{-1},\ [y,w]\big),\\
    J_s([x,u],l,{[y,w]})&\Longrightarrow J_{2h_p+s}\big(x,\ \sigma(w)^{-1}l\sigma(u),\ y\big).
\end{aligned}\tag{16}
\]

If \(J_p(x,g,y)\) and \(u,u\pi(g)\in Q_p\), then the letter \(l=\sigma(u)\,g\,\sigma(u\pi(g))^{-1}\) lies in \(A\) and has length at most \(2h_p+p\). Hence

\[
    J_{2h_p+p}\big([x,u\pi(g)],\,l,\,[y,u]\big)\quad\text{with } l\in\Lambda_p. \tag{17}
\]

### 8.2. One date

Let \(p\ge1\) and \(b,s\ge0\). Put \(k=k(\Lambda_p)\), with (K1) for \(D=\Lambda_p\). We construct \(2k\) families on \(X\), which we call **auxiliary**, two Borel sets \(\Delta_0,\Delta_1\subset X\times Q_p\) with Borel equivalence relations \(\equiv_0\) and \(\equiv_1\) on them, a Borel map \(\chi:X\to\{0,1\}\) and a number \(d\) such that

- **(R1)** the auxiliary families are separated for \(J_s(x,\cdot,y)\), and \(J_d(x,\cdot,y)\) holds for points \(x,y\) of a cell,
- **(R2)** if \((x,u)\equiv_i(y,w)\), then \(J_d(x,\cdot,y)\), and \(J_d([x,u],l,{[y,w]})\) for some \(l\in\Lambda_p\),
- **(R3)** if \(J_{2b+p}(x,\cdot,y)\) and no auxiliary family covers \(y\), then \((y,u)\in\Delta_{\chi(x)}\) for all \(u\in Q_p\),
- **(R4)** if \(\alpha,\beta\in\Delta_i\) and \(J_b([\alpha],l,{[\beta]})\) for some \(l\in\Lambda_p\), then \(\alpha\equiv_i\beta\),
- **(R5)** if \(J_p(x,g,y)\) and the slots \((x,u\pi(g))\) and \((y,u)\) lie in \(\Delta_i\), then they are related by \(\equiv_i\).

Let \(r=4h_p+p+b+s\), let \(S=\{g\in\Gamma:|g|\le r\}\) and \(P=S\cap\Lambda_p\). Take the finite sets \(L\subset\Lambda_p\) and \(L'\subset A\) that (K1) gives for \(\Lambda_p\), \(P\) and \(S\). Let \(B=\{1\}\cup(L\cup L')S(L\cup L')^{-1}\) and \(q=|\mathcal C|^{|B|}\), with \(\mathcal C\) from Theorem 20, and fix an injection of \(\mathcal C^B\) into \(\{0,\ldots,q-1\}\). Now apply (K1) to the action of \(\Gamma\) on the names with \(q\) values and to \(f(z)=z(1)\). It gives sets \(\mathcal N_1,\ldots,\mathcal N_k\) of names and maps \(r_j:\mathcal N_j\to L'\). Let \(\mathcal N_0\) be the set of the names in none of them, and let \(r_0:\mathcal N_0\to L\) be the map \(r\) in (K1). All this depends only on the values \(z(v)\) for \(v\) in a finite set \(W\), and we choose \(W\supset L\cup L'\). Then (K1) says

\[
      z(r_j(z))=z(r_j(lz)\,l)\qquad\text{if } z,lz\in\mathcal N_j \text{ and } l\in S,\text{ where } l\in P \text{ in the case } j=0. \tag{18}
\]

Apply Theorem 20 with \(n=2b+p\), \(N=12^{2h_p+r}\) and

\[
        F=\{g\in\Gamma:|g|\le2h_p+r\}\cup W\sigma(Q_p)\cup B .
\]

For a slot \(\alpha\) and \(i\in\{0,1\}\) let \(z^i_\alpha\) be the name on \(\Gamma\) whose value at \(v\) is the number of the list \((\kappa_{i,s'}(v[\alpha]))_{s'\in B}\). For \(0\le j\le k\) let

\[
   \Delta_{i,j}=\{(x,u):x\in Z_i,\ u\in Q_p,\ z^i_{(x,u)}\in\mathcal N_j\}.
\]

Two slots \(\alpha,\beta\) in \(\Delta_{i,j}\) belong to one cell if their roots are related by \(\sim\) and \(\theta_i(r_j(z^i_\alpha)[\alpha])=\theta_i(r_j(z^i_\beta)[\beta])\). As in the proof of Proposition 21 we use two facts.

- **(a)** If \(wv^{-1}\in B\) and \(z^i_\alpha(v)=z^i_\alpha(w)\), then \(\theta_i(v[\alpha])=\theta_i(w[\alpha])\), by (T2).
- **(b)** Let \(\alpha=(x,u)\) and \(\beta=(y,w)\) with \(x\in Z_i\) and \(u,w\in Q_p\), let \(J_r([\alpha],l,{[\beta]})\), and let \(v\in W\). Then \(z^i_\beta(v)=z^i_\alpha(vl)\) and \(\theta_i(v[\beta])=\theta_i(vl[\alpha])\). By (16) the element \(g=\sigma(w)^{-1}l\sigma(u)\) satisfies \(J_{2h_p+r}(x,g,y)\). So \(g\in F\) and \(y\approx_Ngx\), and we can use (T4) for \(a=v\sigma(w)\), since \(ag=vl\sigma(u)\).

*(c) If \(\alpha,\beta\in\Delta_{i,j}\) and \(J_r([\alpha],l,{[\beta]})\), where \(l\in\Lambda_p\) in the case \(j=0\), then \(\alpha\) and \(\beta\) lie in one cell.* By (b) the names \(z^i_\beta\) and \(lz^i_\alpha\) have the same values on \(W\). So \(lz^i_\alpha\in\mathcal N_j\), and \(r_j(lz^i_\alpha)=r_j(z^i_\beta)\). Write \(v=r_j(z^i_\alpha)\) and \(w=r_j(z^i_\beta)\). Since \(|l|\le r\), (18) gives \(z^i_\alpha(v)=z^i_\alpha(wl)\), and \(wlv^{-1}\in B\). So \(\theta_i(v[\alpha])=\theta_i(wl[\alpha])=\theta_i(w[\beta])\) by (a) and (b).

*(d) There is a number \(d_0\) such that \(J_{d_0}([\alpha],w^{-1}v,{[\beta]})\) for all \(\alpha\) and \(\beta\) in one cell, with \(v\) and \(w\) as in (c).* By (T3) and Lemma 17 the element \(1\) leads from \(v[\alpha]\) to \(w[\beta]\) at bounded cost. The elements \(v\) and \(w\) lie in the finite set \(L\cup L'\).

*The auxiliary families.* For \(i\in\{0,1\}\) and \(1\le j\le k\) the domain consists of the points \(x\) with \((x,u)\in\Delta_{i,j}\) for some \(u\). Two points lie in one cell if some slots over them lie in one cell of \(\Delta_{i,j}\). Let \(\alpha,\beta\in\Delta_{i,j}\) be slots with roots \(x,y\) such that \(J_s(x,\cdot,y)\). Then \(\alpha\) and \(\beta\) lie in one cell by (16) and (c), because \(2h_p+s\le r\). For \(x=y\) this shows that we have defined an equivalence relation. In general it shows that the family is separated for \(J_s(x,\cdot,y)\). The bound for the cost follows from (16) and (d).

*The sets \(\Delta_i\).* Let \(\Delta_i=\Delta_{i,0}\), and let \(\equiv_i\) be the relation of lying in one cell. Then (R2) follows from (16) and (d), because \(v,w\in L\subset\Lambda_p\). For (R3) note that \(y\in Z_{\chi(x)}\) by (T1). If \(z^{\chi(x)}_{(y,u)}\) were in \(\mathcal N_j\) with \(j\ge1\), then an auxiliary family would cover \(y\). (R4) is a case of (c), and so is (R5) by (17).

### 8.3. Permanent relations and signals

We construct for \(p=0,1,2,\ldots\) two Borel equivalence relations \(W^0_p\) and \(W^1_p\) on \(X\times Q\) and a number \(b_p\) such that \((x,u)\;W^i_p\;(y,w)\) implies

\[
  J_{b_p}(x,\cdot,y),\qquad J_{b_p}([x,u],l,{[y,w]})\ \text{ for some } l\in\Lambda_p,\qquad (x,u)=(y,w)\ \text{ or }\ u,w\in Q_p. \tag{19}
\]

For \(p=0\) take equality and \(b_0=0\). Let \(p\ge1\), let \(b=b_{p-1}\), and use Section 8.2 for this \(p\) and \(b\) and for a number \(s\) that we choose later. A slot \(\alpha\) is **safe** for \(i\) if all slots \(\beta\) with \(\alpha\;W^i_{p-1}\;\beta\) lie in \(\Delta_i\). Let \(\alpha\;W^i_p\;\beta\) if

- \(\alpha\) and \(\beta\) are safe for \(i\) and \(\alpha\equiv_i\beta\), or
- \(\alpha\) is not safe for \(i\) and \(\alpha\;W^i_{p-1}\;\beta\).

If \(\alpha\) is safe and \(\alpha\;W^i_{p-1}\;\beta\), then \(\beta\) is safe, and \(\alpha\equiv_i\beta\) by (19) for \(p-1\) and (R4). So \(W^i_p\) is an equivalence relation that contains \(W^i_{p-1}\), and (19) holds with \(b_p=b_{p-1}+d\) by (R2).

A slot \(\alpha\) is **lit** for \(i\) at the date \(p\) if every slot \(\beta\) with \(\alpha\;W^i_{p-1}\;\beta\) has an address in \(Q_p\) and the following property. If \(x\) is the root of \(\beta\) and \(J_p(x,\cdot,y)\), then all slots \((y,u)\) with \(u\in Q_p\) are safe for \(i\). By definition this depends only on the \(W^i_{p-1}\)-class of \(\alpha\).

*If some slot over \(x\) or over \(y\) is lit for \(i\) at \(p\), if \(J_p(x,g,y)\) and \(u,u\pi(g)\in Q_p\), then*

\[
      (x,u\pi(g))\;W^i_p\;(y,u). \tag{20}
\]

Indeed, both slots are safe, and (R5) applies.

The system \(i\) is **full** at \(x\) at the date \(p\) if all slots \((x,u)\) with \(u\in Q_p\) are lit for \(i\). *If the system \(\chi(x)\) is not full at \(x\), then \(J_{2b+p}(x,\cdot,y)\) for some \(y\) that is covered by an auxiliary family.* To see this, suppose that there is no such \(y\), and let \(i=\chi(x)\) and \(u\in Q_p\). Let \((x,u)\;W^i_{p-1}\;(x',u')\), let \(J_p(x',\cdot,y)\) and \(v\in Q_p\), and let \((y,v)\;W^i_{p-1}\;(y',v')\). By (19) for \(p-1\) we have \(u',v'\in Q_p\) and \(J_{b+p+b}(x,\cdot,y')\). So \((y',v')\in\Delta_i\) by (R3). Hence \((y,v)\) is safe, and \((x,u)\) is lit.

Finally we enlarge the auxiliary families. Let \(e=2b+2p\) and let \(s_p\ge0\) be given. Choose \(s=2e+s_p\) in Section 8.2. For each auxiliary family let the new domain consist of the points \(x\) with \(J_e(x,\cdot,y)\) for some \(y\) in the old domain. Two such points \(x,x'\) lie in one new cell if \(J_e(x,\cdot,y)\) and \(J_e(y',\cdot,x')\) for some \(y,y'\) in one old cell. Since the old families are separated for \(J_{2e+s_p}\), this defines a collection \(\mathcal G_p\) of \(2k(\Lambda_p)\) families that are separated for \(J_{s_p}(x,\cdot,y)\), with a bound for the cost inside the cells. *If neither system is full at \(x\) at the date \(p\) and \(J_p(x,\cdot,y)\), then \(\mathcal G_p\) covers \(y\)*, because \(y\) is within cost \(p+(2b+p)=e\) of a point that an old family covers.

### 8.4. Points without enough signals

Divide the dates into blocks. The block \(n\) consists of the dates \(p\) with \(n^2<p\le(n+1)^2\). Let \(\mathcal F_n\) consist of all families in the collections \(\mathcal G_p\) with \(p\) in the block \(n\). Their number \(k_n\) is the sum of the numbers \(2k(\Lambda_p)\). It does not depend on any choice made in the construction. So we can use Proposition 22, with the home in which every \(H_n\) is the ambient relation. At a date \(p\) in the block \(n\) choose \(s_p\) such that \(T_n(x,y)\) implies \(J_{s_p}(x,\cdot,y)\). This is possible, because \(T_n\) consists of paths of a bounded number of steps, and each step is of the form \(B_i\) with \(i\le n\) or lies in a cell from an earlier block, where the cost is bounded. The collections \(\mathcal F_n\) are controlled, since the cost in their cells is bounded.

A point \(x\) is **rich** if for every \(a\) there is an \(n\ge a\) such that at every date in the block \(n\) one of the two systems is full at \(x\). Suppose that \(x\) is not rich, and let \(x\;E\;y\). For all large \(n\) there is a date \(p\) in the block \(n\) at which neither system is full at \(x\), and \(J_p(x,\cdot,y)\) holds. So \(\mathcal F_n\) covers \(y\). By Proposition 22 the set of all points that are not rich is small.

### 8.5. Records over the quotient

Let \(i\in\{0,1\}\) and \(k\ge1\). For \(s\ge0\) let \(I_s\) be the set of the dates \(p\) with \(ks<p\le k(s+1)\). For \(p,j\ge0\) let \(\Theta_{p,j}\) be a Borel set of slots that is a union of \(W^i_p\)-classes. We specify these sets in Section 8.6. For a slot \(\alpha\) let

- \(\alpha[s,0]=1\) if \(\alpha\) is lit for \(i\) at some date \(p\in I_s\),
- \(\alpha[s,j+1]=1\) if at some date \(p\in I_s\) the slot \(\alpha\) is lit for \(i\) and belongs to \(\Theta_{p,j}\).

All other entries are \(0\). The group \(Q\) acts on the slots by \(v(x,u)=(x,vu)\). We compare these records as in Section 6.1, and as ambient relation we take the relation \(x\sim y\) between roots.

*If \(\alpha\;W^i_p\;\beta\) and \(p\le ks\), then \(\alpha\) and \(\beta\) have the same entries at the date \(s\).* For \(p'\in I_s\) we have \(p\le p'-1\), so \(\alpha\) and \(\beta\) are related by \(W^i_{p'-1}\) and by \(W^i_{p'}\).

*Let \(J_h(x,g,y)\), \(h<s\) and \(u,u\pi(g)\in Q_h\), and let some slot over \(x\) or \(y\) be active at the date \(h\). Then \((x,u\pi(g))\) and \((y,u)\) have the same entries at the date \(s\).* Some slot over \(x\) or \(y\) is lit at a date \(p\in I_h\). Since \(p>kh\ge h\), (20) gives \((x,u\pi(g))\;W^i_p\;(y,u)\), and \(p\le k(h+1)\le ks\).

*If \(J_b(x,g,y)\), then \((y,1)\approx_N\pi(g)(x,1)\) for \(N=b+|\pi(g)|+1\).* Let \(h\) belong to \(S_N(y,1)\) or to \(S_N(x,\pi(g))\). Then \(h\ge2N\), and some slot over \(x\) or \(y\) is active at \(h\). Let \(s>h\) and \(N|v|\le h^2\). Then \(|v|\) and \(|v\pi(g)|\) are at most \(h^2+h\le10(h+1)^3\), and \(J_h(x,g,y)\) holds. So \((x,v\pi(g))\) and \((y,v)\) have the same entries at \(s\).

Let \(V=V_{i,k}\) be the set of all \(x\) for which the slot \((x,1)\) satisfies the condition of recurrence in Section 6.1. This is a Borel set.

*\(V\) is \(E\)-invariant.* Let \(x\in V\) and \(J_b(x,g,y)\). Given \(m,l,a\) there is an \(a'\ge a+b+m+|\pi(g)|\) such that the slots \((x,v)\) with \(|v|\le(m+1)s^2\) are active at all dates \(s\) with \(a'<s\le a'+l+1\). Let \(a'+1<s\le a'+1+l\) and \(|v|\le ms^2\). Then \((x,1)\) is active at \(s-1\), and \(|v\pi(g)|\le(m+1)s^2\le s^3\). So we can use the comparison above with \(h=s-1\). The slot \((x,v\pi(g))\) is active at \(s\), hence so is \((y,v)\).

*Every rich point \(x\) lies in \(V_{0,1}\) or in some \(V_{1,k}\).* First suppose that for every \(l\) there are \(l\) consecutive dates at which the system \(0\) is full at \(x\). Then there are such runs arbitrarily late. If the system \(0\) is full at \(x\) at the date \(s+1\), then all slots \((x,v)\) with \(|v|\le ms^2\) are active at \(s\) for \(k=1\), provided that \(s\ge m\). So \(x\in V_{0,1}\). Otherwise there is a \(k\ge1\) such that among any \(k\) consecutive dates there is one at which the system \(0\) is not full at \(x\). Consider a block in which at every date one of the systems is full at \(x\). Every set \(I_s\) in this block contains a date at which the system \(1\) is full at \(x\). The number of dates in a block tends to infinity. So \(x\in V_{1,k}\).

Therefore \(X\) is the union of a small set and the sets \(V_{0,1}\) and \(V_{1,k}\), \(k\ge1\). Fix one of these sets \(V\) from now on, with its \(i\) and \(k\). For all slots whose root is not in \(V\) replace all entries at all dates by \(1\). This gives a system of records over \(Q\) on \(X\times Q\). Recurrence at \((x,u)\) for \(x\in V\) follows from recurrence at \((x,1)\) with \(m+1\) in place of \(m\), because \(|vu|\le ms^2+|u|\). If \(x\;E\;y\), then the slots \((x,1)\) and \((y,1)\) are related by the relation \(E\) of this system. For \(x,y\in V\) this was shown above, and for \(x,y\notin V\) it is clear.

### 8.6. The tests

Let \(j\ge0\). A point \(x\) is **\(j\)-quick** at \(p\) if \(J_p(x,g,x)\) for some \(g\in T_j\), or if \(T_j\) does not meet \(K_x\). Every point is \(j\)-quick at all sufficiently large \(p\).

*If \(x\) is \(j\)-quick at \(p\) and \(J_b(x,g,y)\) with \(g\in A\), then \(y\) is \(j\)-quick at \(p+2b\).* If \(T_j\cap K_y\) contains an element \(l\), then \(g^{-1}lg\in T_j\cap K_x\). So \(J_p(x,f,x)\) for some \(f\in T_j\), and \(gfg^{-1}\in T_j\) leads from \(y\) to \(y\) at cost at most \(p+2b\).

Let \(\Theta_{p,j}\) be the union of all \(W^i_p\)-classes that contain a slot \((x,1)\) for which \(x\) is \(j\)-quick at \(p\).

*If \((y,1)\in\Theta_{p,j}\), then \(y\) is \(j\)-quick at \(p+2b_p\).* By (19) there is a point \(x\) that is \(j\)-quick at \(p\) with \(J_{b_p}(x,l,y)\) for some \(l\in A\), because \([x,1]=x\) and \([y,1]=y\).

*For every slot \((x,v)\) and all sufficiently large \(p\): if \((x,v)\) is lit for \(i\) at \(p\), then it belongs to \(\Theta_{p,j}\).* Let \(x'=\sigma(v)x\). For large \(p\) the point \(x'\) is \(j\)-quick at \(p\), \(J_p(x,\sigma(v),x')\) holds, and \(1,v\in Q_p\). So (20) with \(u=1\) gives \((x,v)\;W^i_p\;(x',1)\).

### 8.7. End of the proof

By assumption the system of records over \(Q\) that belongs to \(V\) is regular. Let \(R_0\subset R_1\subset\cdots\) be equivalence relations on \(X\times Q\) as in the definition. Let \(x\;H_m\;y\) mean that \((x,1)\;R_m\;(y,1)\). By the last remark in Section 8.5 this defines a home.

Let \(C\) be a class of \(H_m\) that meets \(V\), let \(x\in C\cap V\) and \(j\ge0\), and put \(N=12^m\). By recurrence at \((x,1)\) and the last statement in Section 8.6 there is a date \(s\ge j+1\) with two properties. It is an \(N\)-opening of \((x,v)\) for every \(v\in Q\) with \(|v|\le m\). And at the date \(s+1\) the entry \(j+1\) of all these slots is \(1\).

Let \(y\in C\cap V\). The relation \((x,1)\;R_m\;(y,1)\) gives a \(v\in Q\) with \(|v|\le m\) and \((y,1)\approx_N v(x,1)=(x,v)\). Since \(s\in S_N(x,v)\), the slots \((x,v)\) and \((y,1)\) have the same entry \(j+1\) at the date \(s+1\). So this entry of \((y,1)\) is \(1\). Hence \((y,1)\in\Theta_{p,j}\) for some \(p\in I_{s+1}\), and \(y\) is \(j\)-quick at \(p+2b_p\). The date \(s\) depends on \(C\) and \(j\) but not on \(y\). So the largest of the numbers \(p+2b_p\) with \(p\in I_{s+1}\) is a number \(b\) as required. \(\square\)

## 9. Descent and merging

In this section we pass from \(\Gamma/N_0\) to \(\Gamma\) through finitely many tractable kernels. The charts on \(\Gamma/N_0\) come from Section 5. Lemma 13 turns each of them into a chart for the next group and adds new families. Their number becomes known only after some of the moves have been chosen, and Proposition 22 does not allow this. So all stages of the construction make their passages at the same time, and afterwards the new families are removed again (Section 9.2). Each time the number of the remaining families doubles. So it is known in advance.

### 9.1. Tasks

Let a system of records over a countable group \(\Gamma\) on \(X\) and a home \(H_0\subset H_1\subset\cdots\) be given. We write \(B_n\) as in Section 6.5.

A **marked collection** is a finite list of families together with a set of triples \((x,g,y)\), its **marks**. We require that each mark satisfies \(J_p(x,g,y)\) for some \(p\), and that two points \(x,y\) lie in one cell of some family of the list if and only if \((x,g,y)\) is a mark for some \(g\).

Let \(I\) be a finite set of types. A **task** \(\tau=(Y;k_i,Z_i,M_i,L_i)_{i\in I}\) consists of a Borel set \(Y\subset X\) and for each type \(i\) of a number \(k_i\), a Borel equivalence relation \(Z_i\) on \(X\) that is contained in \(\sim\), and two sets \(M_i,L_i\subset\Gamma\). A **solution** of \(\tau\) of multiplicity \(b\) consists of a marked collection of \(bk_i\) families on \(Y\) for each type \(i\), such that \(x\;Z_i\;y\) and \(g\in L_i\) for its marks \((x,g,y)\).

- The solution **covers** if the points of \(Y\) that are in none of the domains form a small set.
- It is **controlled** if all its collections are controlled in the sense of Section 6.5.
- The type \(i\) **allows** a triple \((x,g,y)\) if \(g\in M_i\) and \(x\;Z_i\;y\). The solution **separates** \((x,g,y)\) if for every type that allows this triple, and for every family of this type whose domain contains \(x\) and \(y\), these points lie in one cell.

So \(M_i\) and \(Z_i\) say which moves a family of type \(i\) has to respect, and \(L_i\) and \(Z_i\) restrict its cells.

We change tasks in two ways. For \(Y'\subset Y\), \(m\in\mathbb N\) and \(C,L\subset\Gamma\) let

\[
    \tau[Y',m,C,L]=(Y';\ k_i,\ Z_i\cap H_m,\ M_i\cap C,\ L_i\cap L)_{i\in I}.
\]

For \(c\in\mathbb N\) let \(\tau+c\) be the task \(\tau\) with one more type \(*\), for which the number is \(c\), the relation is \(\sim\) and both sets are \(\Gamma\).

An **\(m\)-tag** is a Borel map \(t:X\to\mathbb N\) that is constant on every class of \(H_m\) and bounded on every class of every \(H_{m'}\). If \(f:X\to\mathbb N\) is Borel and bounded on every class of every \(H_{m'}\), then the maximum of \(f\) over the class of \(x\) in \(H_m\) is an \(m\)-tag.

A **bornology** on \(\Gamma\) is a set \(\mathfrak B\) of subsets of \(\Gamma\) that contains all finite sets, and with \(S\) and \(S'\) also \(S\cup S'\), \(SS'\) and all subsets of \(S\). Let \(\mathfrak B_1,\ldots,\mathfrak B_r\) be bornologies. We define by induction on \(r\) when a task \(\tau\) is **playable** for \(\mathfrak B_1,\ldots,\mathfrak B_r\).

- *For \(r=0\):* for all \(m,N\in\mathbb N\) and every finite \(C\subset\Gamma\) there is an \(m\)-tag \(t\) such that for every \(u\in\mathbb N\) there are a finite set \(L\), a number \(N'\) and a solution of \(\tau[\{x\in Y:t(x)=u\},m,C,L]\) of multiplicity \(1\) that covers, separates all \((x,g,y)\) with \(x\sim y\) and \(y\approx_Ngx\), and has only marks with \(y\approx_{N'}gx\).
- *For \(r\ge1\):* for all \(m\in\mathbb N\) and \(C\in\mathfrak B_1\) there is an \(m\)-tag \(t\) such that for every \(u\in\mathbb N\) there are an \(L\in\mathfrak B_1\) and a number \(c\) for which \(\tau[\{x\in Y:t(x)=u\},m,C,L]+c\) is playable for \(\mathfrak B_2,\ldots,\mathfrak B_r\).

We can read this as a game with \(r\) rounds. In each round we are given a bound for the relevant moves. We divide \(Y\) into countably many pieces, and on each piece we name a bound for the cells and a number of additional families. At the end we have to present cells.

### 9.2. Merging

Let \(J\) be a countable set that is enumerated, so that every element comes after finitely many others. For \(i\in J\) let a solution \(\mathcal S_i\) of some task \(\tau_i\) and a number \(l(i)\) be given. An **\(l\)-path for \(i\)** consists of points \(x_0,\ldots,x_l\) and letters \(g_1,\ldots,g_l\) such that each step \((x_{a-1},g_a,x_a)\) has one of two forms:

- \(J_l(x_{a-1},g_a,x_a)\) and \(x_{a-1}\;H_l\;x_a\), or
- \((x_{a-1},g_a,x_a)\) is a mark of \(\mathcal S_j\) for some \(j\) before \(i\).

We say that the path joins the triple \((x_0,\,g_l\cdots g_1,\,x_l)\). The step \((y,1,y)\) is always possible, so we can complete a path with less than \(l\) steps to an \(l\)-path. The solutions \(\mathcal S_i\) are **compatible** for the numbers \(l(i)\) if for every \(i\) the solution \(\mathcal S_i\) covers, is controlled, and separates all triples that are joined by \(l(i)\)-paths for \(i\).

**Proposition 27.** Let \(\tau_i\), \(i\in J\), be tasks with the same finite set of types that are playable for \(\mathfrak B_1,\ldots,\mathfrak B_r\), and let \(l(i)\), \(i\in J\), be numbers. Then there are solutions of the tasks \(\tau_i\) of multiplicity \(2^r\) that are compatible for the numbers \(l(i)\).

**Proof.** We call this statement \(\mathrm P(r)\). We also need the following statement \(\mathrm Q(r)\).

> Let \(\tau_i\) be tasks as in Proposition 27, and let \(c_i\) and \(l(i)\) be numbers for \(i\in J\). If the tasks \(\tau_i+c_i\) are playable for \(\mathfrak B_1,\ldots,\mathfrak B_r\), then the tasks \(\tau_i\) have solutions of multiplicity \(2^{r+1}\) that are compatible for the numbers \(l(i)\).

Step 1 proves \(\mathrm P(0)\), and that \(\mathrm Q(r-1)\) implies \(\mathrm P(r)\) for \(r\ge1\). Step 2 proves that \(\mathrm P(r)\) implies \(\mathrm Q(r)\).

**Step 1: one round.** For \(r=0\) let \(\mathfrak B_1\) be the set of all finite subsets of \(\Gamma\). Fix a bijection \(\mathbb N^2\to\mathbb N\), written \((q,u)\mapsto\langle q,u\rangle\). We go through the elements \(i\in J\) in their order. For the elements \(j\) before \(i\) we already have a number \(m_j\), an \(m_j\)-tag \(t_j\), sets \(L_j(v)\in\mathfrak B_1\) for \(v\in\mathbb N\) and, if \(r=0\), numbers \(N'_j(v)\). Let \(m_i\) be the largest of the numbers \(l(i)\) and \(m_j\). Let \(a_i(x)\) be the maximum of \(t_j(y)\) for all \(j\) before \(i\) and all \(y\) in the class of \(x\) in \(H_{m_i}\). This is an \(m_i\)-tag. For \(q\in\mathbb N\) let

\[
     C_i(q)=\{g:|g|\le l(i)\}\ \cup\bigcup_{j\text{ before }i,\ v\le q}L_j(v)\ \in\mathfrak B_1 .
\]

Since \(\tau_i\) is playable, we get for \(m_i\) and the set \(C_i(q)^{l(i)}\) an \(m_i\)-tag \(t_{i,q}\), and for every \(u\) a set \(L\in\mathfrak B_1\), which we call \(L_i(\langle q,u\rangle)\). Put

\[
\begin{aligned}
   \tau_{i,\langle q,u\rangle}&=\tau_i\big[\{x\in Y_i:t_{i,q}(x)=u\},\ m_i,\ C_i(q)^{l(i)},\ L_i(\langle q,u\rangle)\big],\\
   t_i(x)&=\big\langle a_i(x),\,t_{i,a_i(x)}(x)\big\rangle .
\end{aligned}
\]

On a class of some \(H_{m'}\) the tag \(a_i\) takes only finitely many values. So \(t_i\) is an \(m_i\)-tag. Every point \(x\in Y_i\) belongs to the set of the task \(\tau_{i,t_i(x)}\).

*The case \(r=0\).* Here we also have to choose a number \(N=N_i(q)\). Let \(N''\) be the largest of the numbers \(12^{l(i)}\) and \(N'_j(v)\) for \(j\) before \(i\) and \(v\le q\). Since \(C_i(q)\) is finite, Lemma 17 gives a number \(N_i(q)\) such that \(y\approx_{N_i(q)}gx\) whenever \((x,g,y)\) is joined by \(l(i)\) steps \((x',h,y')\) with \(h\in C_i(q)\) and \(y'\approx_{N''}hx'\). We get solutions \(\mathcal S_{i,w}\) of the tasks \(\tau_{i,w}\) of multiplicity \(1\) and numbers \(N'_i(w)\) for their marks. These solutions cover. They are controlled, because their marks join points in one class of \(H_{m_i}\), their letters lie in the finite set \(L_i(w)\), and Lemma 17.4 bounds the cost.

*The case \(r\ge1\).* Here we also get numbers \(c_i(w)\) such that the tasks \(\tau_{i,w}+c_i(w)\) are playable for \(\mathfrak B_2,\ldots,\mathfrak B_r\). Enumerate \(J\times\mathbb N\) in such a way that \((j,v)\) comes before \((i,{\langle q,u\rangle})\) whenever \(j\) is before \(i\) and \(v\le q\). This is possible, because these conditions put only finitely many pairs before a given pair, also if we apply them repeatedly. By \(\mathrm Q(r-1)\) the tasks \(\tau_{i,w}\) have solutions \(\mathcal S_{i,w}\) of multiplicity \(2^r\) that are compatible for this order and the numbers \(l(i)\).

*Composition.* Define \(\mathcal S_i\) in both cases as follows. At a point \(x\) it uses the solution \(\mathcal S_{i,w}\) with \(w=t_i(x)\). So \(x\) lies in the domain of a family of \(\mathcal S_i\) if it lies in the domain of the family of \(\mathcal S_{i,t_i(x)}\) with the same type and number. Two points lie in one cell if they have the same value \(w\) of \(t_i\) and lie in one cell of \(\mathcal S_{i,w}\). The marks are the marks \((x,g,y)\) of \(\mathcal S_{i,w}\) with \(t_i(x)=t_i(y)=w\). This is a solution of \(\tau_i\). It covers, because countable unions of small sets are small. It is controlled, because \(t_i\) is bounded on every class of every \(H_{m'}\).

*Separation.* Let \(l=l(i)\), and let \(x_0,\ldots,x_l\) with the letters \(g_1,\ldots,g_l\) be an \(l\)-path for \(i\). Let \(g=g_l\cdots g_1\). Suppose that \(x_0\) and \(x_l\) are in the domain of one family of \(\mathcal S_i\), and that its type allows \((x_0,g,x_l)\). Marks of \(\mathcal S_j\) with \(j\) before \(i\) join points in one class of \(H_{m_j}\subset H_{m_i}\). So the whole path lies in one class of \(H_{m_i}\), and \(t_i\) has one value \(w=\langle q,u\rangle\) on it, with \(q=a_i(x_0)\).

Consider a step \((x',h,y')\) that is a mark of \(\mathcal S_j\). It is a mark of \(\mathcal S_{j,v}\) with \(v=t_j(x')\le a_i(x_0)=q\). So \(h\in L_j(v)\subset C_i(q)\), and \((j,v)\) comes before \((i,w)\). In the other steps \(|h|\le l(i)\), so again \(h\in C_i(q)\). Hence \(g\in C_i(q)^{l}\), and the type also allows \((x_0,g,x_l)\) in the task \(\tau_{i,w}\). In the case \(r\ge1\) our path is an \(l\)-path for \((i,w)\), and so \(\mathcal S_{i,w}\) separates \((x_0,g,x_l)\). In the case \(r=0\) every step satisfies \(y'\approx_{N''}hx'\), so \(x_l\approx_{N_i(q)}gx_0\), and again \(\mathcal S_{i,w}\) separates \((x_0,g,x_l)\). In both cases \(x_0\) and \(x_l\) lie in one cell of \(\mathcal S_{i,w}\), and hence of \(\mathcal S_i\). This completes Step 1.

**Step 2: removing the additional type.** Assume \(\mathrm P(r)\), and let \(\tau_i\), \(c_i\) and \(l(i)\) be as in \(\mathrm Q(r)\). By \(\mathrm P(r)\) we can solve the tasks \(\tau_i+c_i\), and we do this infinitely often for each \(i\). We call these solutions the *trials* \(p=0,1,2,\ldots\) for \(i\). A point uses a trial in which no family of the type \(*\) covers it. The number of these families is the same in all trials. If a point finds no good trial, then some family with a fixed number is close to it in infinitely many trials. We show that such points form a small set.

*Numbers.* In the order of \(J\) choose \(\alpha_i\ge1\) such that \(\alpha_i\ge\alpha_j+2+\beta_j\) for all \(j\) before \(i\), where

\[
      \beta_j=\big((\alpha_j+2)(l(j)+1)\big)^{l(j)}+2 .
\]

For \(p\in\mathbb N\) let \(e=\max(2p,l(i))\) and \(\omega_i(p)=\alpha_i\big(\alpha_i(e+1)\big)^{e}p\). Enumerate \(J\times\mathbb N\) such that \((j,v)\) comes before \((i,p)\) if \(j\) is before \(i\) and \(v\le\omega_i(p)\), and also if \(j=i\) and \(v<p\). As in Step 1 this is possible. Let \(\nu_0=0\) and \(\nu_{p+1}=2(2\nu_p+2p)+1\), and put

\[
         l(i,p)=l(i)+2p+2(2\nu_p+2p).
\]

By \(\mathrm P(r)\) there are solutions \(\mathcal S_{i,p}\) of \(\tau_i+c_i\) of multiplicity \(2^r\) that are compatible for this order of \(J\times\mathbb N\) and the numbers \(l(i,p)\). Let \(\mathcal G_{i,p}\) be the collection of the type \(*\) in \(\mathcal S_{i,p}\). It consists of \(2^rc_i\) families.

*The choice of the trials.* Let \(R\) be a symmetric relation on \(X\). A Borel function \(h:X\to\{1,2,\ldots\}\) has **speed** \(\alpha\) for \(R\) if \(h(y)\le\alpha\,h(x)\) whenever \(R(x,y)\), and \(h(y)\le\alpha(s+1)h(x)\) whenever \(B_s(x,y)\). In the order of \(J\) we shall construct Borel functions \(h_i:X\to\{1,2,\ldots\}\) and put

\[
    \lambda_i(x)=\lfloor\log_{\beta_i}h_i(x)\rfloor,\qquad p_i(x)=\beta_i^{\lambda_i(x)+1},\qquad\text{so}\quad h_i(x)<p_i(x)\le\beta_ih_i(x).
\]

At the point \(x\) the solution \(\mathcal S_i\) of \(\tau_i\) uses the trial \(p_i(x)\) and the parity of \(\lambda_i(x)\). In detail, for each type of \(\tau_i\) and each number of a family of this type there are two families in \(\mathcal S_i\), one for each parity. A point \(x\) lies in the domain if \(\lambda_i(x)\) has this parity and \(x\) lies in the domain of the family in \(\mathcal S_{i,p_i(x)}\) with this type and number. Two points lie in one cell if \(\lambda_i\) has the same value at both and they lie in one cell of this family. The marks are the marks \((x,g,y)\) of the trials for the types of \(\tau_i\) with \(\lambda_i(x)=\lambda_i(y)\) and with the trial \(p_i(x)\). So \(\mathcal S_i\) has multiplicity \(2\cdot2^r\).

Let \(R_i(x,y)\) mean that \(x=y\), or that \(x\) and \(y\) lie in one cell of \(\mathcal S_j\) for some \(j\) before \(i\). The functions \(h_i\) will satisfy the following.

- **(h1)** \(h_i\) has speed \(\alpha_i+2\) for \(R_i\).
- **(h2)** \(h_i\ge h_j\) for all \(j\) before \(i\).
- **(h3)** The points \(x\) that are covered by \(\mathcal G_{i,p_i(x)}\) form a small set.

*Construction of \(h_i\).* Suppose that this is done for all \(j\) before \(i\). Let \(f_i=h_j\) for the last \(j\) before \(i\), and \(f_i=1\) if there is none. Then \(f_i\ge h_j\) for all \(j\) before \(i\) by (h2). Moreover, \(f_i\) has speed \(\alpha_i\) for \(R_i\). Indeed, let \(j\) be the last element before \(i\). By (h1) the function \(h_j\) has speed \(\alpha_j+2\) for \(R_j\). If \(x\) and \(y\) lie in one cell of \(\mathcal S_j\), then \(\lambda_j(x)=\lambda_j(y)\), and so \(h_j(y)\le\beta_jh_j(x)\).

Let \(x\Rightarrow_sy\) mean that \(y\) can be reached from \(x\) by at most \(s\) steps, each of them in \(B_s\) or in \(R_i\). Let \(W_p\) be the set of all \(x\) with \(f_i(x)\le p\) that are covered by \(\mathcal G_{i,p}\). Let \(\eta(x)\) be the least number \(a\) with

\[
      x\Rightarrow_su,\quad u\in W_p\quad\Longrightarrow\quad p<a+s\qquad\text{for all }p,s\text{ and }u .
\]

If there is no such \(a\), we put \(\eta(x)=0\) and say that \(x\) is **lost**. Let \(h_i=\max(f_i,\eta)\). Clearly (h2) holds. For (h1) let \(B_s(x,y)\), or let \(R_i(x,y)\) and \(s=0\). Then \(y\Rightarrow_{s'}u\) implies \(x\Rightarrow_{s+1+s'}u\). So \(\eta(y)\le\eta(x)+s+1\le2(s+1)h_i(x)\), and also \(f_i(y)\le\alpha_i(s+1)f_i(x)\). For (h3) let \(p=p_i(x)\), and suppose that \(\mathcal G_{i,p}\) covers \(x\) and that \(x\) is not lost. Since \(f_i(x)\le h_i(x)<p\), we have \(x\in W_p\). So \(p<\eta(x)\le h_i(x)<p\), a contradiction. Hence it is enough to show that the lost points form a small set.

*Earlier trials.* We use the following fact.

- **(f)** *Let \(f_i(x)\le p\) and \(x\Rightarrow_ez\) with \(e=\max(2p,l(i))\), and let \(j\) be before \(i\). Then \((j,p_j(z))\) comes before \((i,p)\).* Indeed, \(p_j(z)\le\beta_jh_j(z)\le\alpha_if_i(z)\le\alpha_i(\alpha_i(e+1))^ef_i(x)\le\omega_i(p)\).

So if a step of a path from \(x\) that satisfies these bounds joins two points \(z,z'\) in one cell of \(\mathcal S_j\), then \(z\) and \(z'\) lie in one cell of an earlier trial, namely \(\mathcal S_{j,p_j(z)}\).

*The lost points.* Let \(x\) be lost. Then for every \(a\) there are \(p,s\) with \(p\ge a+s\) and a \(u\in W_p\) with \(x\Rightarrow_su\). So for infinitely many \(p\) there is a \(u\in W_p\) with \(x\Rightarrow_pu\). Since the number of families in \(\mathcal G_{i,p}\) does not depend on \(p\), there is a number \(\kappa\) such that for infinitely many \(p\) we can choose \(u\) in the domain of the family \(G_p\) with the number \(\kappa\) in \(\mathcal G_{i,p}\). By Lemma 19.2 it is enough to consider the lost points that belong to one fixed \(\kappa\).

Let an *early step* for \(p\) be a pair of points that satisfies \(B_{2p}\) or lies in one cell of a trial \(\mathcal S_{j,v}\) with \((j,v)\) before \((i,p)\). Let \(V_p(u,y)\) mean that \(y\) can be reached from \(u\) by at most \(2p\) early steps for \(p\). By (f),

\[
     f_i(u)\le p\ \text{ and }\ u\Rightarrow_{2p}y\quad\Longrightarrow\quad V_p(u,y). \tag{21}
\]

We construct Borel equivalence relations \(E_0\subset E_1\subset\cdots\) such that any two points related by \(E_p\) are joined by at most \(\nu_p\) early steps for \(p\). Let \(E_0\) be equality. Given \(E_p\), let \(O_p=E_p\circ V_p\circ E_p\). If \(u\) and \(u'\) lie in the domain of \(G_p\) and are related by \(O_p\circ O_p\), then they are joined by at most \(2(2\nu_p+2p)\) early steps, hence by an \(l(i,p)\)-path for \((i,p)\). The type \(*\) allows all triples \((x,g,y)\) with \(x\sim y\). So \(u\) and \(u'\) lie in one cell of \(G_p\). Hence we can enlarge \(G_p\) as in the proof of Proposition 22. The new domain consists of all points \(x\) with \(O_p(x,u)\) for some \(u\) in the domain of \(G_p\). Two points \(x,y\) of it lie in one cell if \(O_p(x,u)\) and \(O_p(v,y)\) for some \(u,v\) in one cell of \(G_p\). The new cells are unions of classes of \(E_p\). Let \(x\;E_{p+1}\;y\) mean that \(x\;E_p\;y\), or that \(x\) and \(y\) lie in one of the new cells. In the second case they are joined by at most \(2(2\nu_p+2p)+1=\nu_{p+1}\) early steps for \(p+1\), because \((i,p)\) comes before \((i,p+1)\).

All solutions \(\mathcal S_{j,v}\) are controlled, only finitely many of them are earlier than \((i,p)\), and the number of steps is bounded. So for all \(p\) and \(x\) there is an \(m\) such that \(x\;E_p\;y\) implies \(J_m(x,\cdot,y)\). Let \(x\) be a lost point that belongs to \(\kappa\), and let \(x\;E\;y\). Then \(x\Rightarrow_ay\) for some \(a\). There is a \(p\ge a\) with a point \(u\in W_p\) in the domain of \(G_p\) such that \(x\Rightarrow_pu\). Hence \(u\Rightarrow_{2p}x\) and \(u\Rightarrow_{2p}y\). By (21), \(V_p(u,x)\) and \(V_p(u,y)\). So \(x\) and \(y\) lie in one new cell, and \(x\;E_{p+1}\;y\). By Lemma 19.3 the lost points that belong to \(\kappa\) form a small set. This proves (h3).

*The solutions are compatible.* \(\mathcal S_i\) covers. To see this, leave out the small set in (h3) and the points of \(Y_i\) that some trial for \(i\) does not cover. Every other \(x\in Y_i\) is covered by the trial \(p_i(x)\), and not by a family of the type \(*\). \(\mathcal S_i\) is controlled, because by (h1) only finitely many trials \(p_i(y)\) occur for the points \(y\) with \(B_s(x,y)\).

For the separation let \((x,g,y)\) be joined by an \(l(i)\)-path for \(i\), let \(x\) and \(y\) be in the domain of one family of \(\mathcal S_i\), and suppose that its type allows this triple. By (h1) each step of the path changes \(h_i\) at most by the factor \((\alpha_i+2)(l(i)+1)\), in both directions. So \(h_i(x)\) and \(h_i(y)\) differ by a factor less than \(\beta_i\), and \(\lambda_i(x)\) and \(\lambda_i(y)\) differ by at most \(1\). They have the same parity, so they are equal. Let \(p=p_i(x)=p_i(y)\). Since \(f_i(x)\le h_i(x)\le p\), it follows from (f) that all marks in the path are marks of earlier trials. So we can complete the path to an \(l(i,p)\)-path for \((i,p)\). Hence \(\mathcal S_{i,p}\) separates \((x,g,y)\), and \(x\) and \(y\) lie in one cell. This proves \(\mathrm Q(r)\). \(\square\)

### 9.3. Descent along a chain

From now on let \(\Gamma\) be a countable group with normal subgroups \(\Gamma\ge N_0\ge N_1\ge\cdots\ge N_n=1\), where \(n\ge1\), such that \(N_j/N_{j+1}\) is tractable in \(\Gamma/N_{j+1}\) for \(0\le j<n\). Let \(\pi_j:\Gamma\to\Gamma/N_j\) be the projections. Let a system of records over \(\Gamma\) on \(X\), a home \(H_0\subset H_1\subset\cdots\) and an \(E\)-invariant Borel set \(V\subset X\) be given such that the following holds.

- **(B)** For every class \(C\) of every \(H_m\), for \(0\le j<n\) and every \(u\in\Gamma/N_j\) there is a number \(b\) such that for all \(y\in C\cap V\) with \(u\in\pi_j(K_y)\) there is a \(g\in\Gamma\) with \(\pi_j(g)=u\) and \(J_b(y,g,y)\).

So if some element over \(u\) returns to \(y\), then there is also an element over \(u\) that returns to \(y\) at a cost which is bounded on \(C\cap V\). We do not ask for a bound for the cost at which a given element \(g\in\Gamma\) returns to the points \(y\) with \(g\in K_y\).

**Proposition 28.** Let \(Q_0,Q_1,\ldots\) be subgroups of \(\Gamma/N_0\) with the preimages \(\Gamma_i=\pi_0^{-1}(Q_i)\). Let \(c_0,c_1,\ldots\) be numbers such that for every \(i\) and every finite \(P\subset Q_i\) there is a chart in \(Q_i\) for names on \(\Gamma/N_0\) with one type, \(c_i\) indices and the moves \(P\) that serves \(\pi_0(K_x)\) for all \(x\in V\). Let \(l(0),l(1),\ldots\) be numbers. Then there are controlled marked collections \(\mathcal F_0,\mathcal F_1,\ldots\), where \(\mathcal F_i\) consists of \(2^{n+1}c_i\) families on \(V\), such that

1. the points of \(V\) that some \(\mathcal F_i\) does not cover form a small set,
2. \(g\in\Gamma_i\) for all marks \((x,g,y)\) of \(\mathcal F_i\),
3. if \(x\) and \(y\) lie in the domain of one family of \(\mathcal F_i\), and if \((x,g,y)\) with \(g\in\Gamma_i\) is joined by an \(l(i)\)-path for \(i\), where the steps of the second form are marks of \(\mathcal F_j\) with \(j<i\), then \(x\) and \(y\) lie in one cell.

**Proof.** Consider a task \(\tau=(Y;k_i,Z_i,M_i,L_i)_{i\in I}\) with \(Y\subset V\), and let \(0\le j<n\). We call \(\tau\) **ready** at the level \(j\) if \(k_i=2c_i\) for some numbers \(c_i\) and the following holds for all finite sets \(P_i\subset\pi_j(M_i)\), \(i\in I\). There is a chart for names on \(\Gamma/N_j\) with \(c_i\) indices, the moves \(P_i\) and representatives \(R_i\) for the types \(i\in I\) that serves \(\pi_j(K_x)\) for all \(x\in Y\), such that \(\pi_j^{-1}(R_i^{-1}R_i)\subset L_i\).

Let \(\mathfrak B^j\) be the bornology of all \(S\subset\Gamma\) for which \(\pi_{j+1}(S)\) is bounded over \(N_j/N_{j+1}\) in the sense of Section 5.1. We use Lemma 13 for \(\Delta=\Gamma/N_{j+1}\), \(Q=\Gamma/N_j\) and the projection \(\pi:\Delta\to Q\). Suppose that \(\tau\) is ready at the level \(j\), and let \(m\in\mathbb N\) and \(C\in\mathfrak B^j\) be given.

*The chart for the next level.* Let \(\pi_{j+1}(C)\subset\Sigma_{m_0}\). Then \(\pi_j(C)\) is finite. Take a chart as in the definition of ready for the moves \(P_i=\pi_j(M_i\cap C)\). Lemma 13 gives a finite set \(C'\subset Q\). By (B) there is an \(m\)-tag \(t\) such that for all \(x\in Y\) and \(v,w\in C'\) with \(v^{-1}w\in\pi_j(K_x)\) there is an \(h\in\Gamma\) with

\[
      \pi_j(h)=v^{-1}w,\qquad J_{t(x)}(x,h,x),\qquad |\pi_{j+1}(h)|\le t(x) .
\]

We can satisfy the last condition too, because \(J_p(x,h,x)\) implies \(|h|\le p\), and only finitely many \(h\in\Gamma\) have length at most \(p\). Given \(u\in\mathbb N\), take \(D\) and \(b\) from Lemma 13 for \(m_0+u\), and put \(d=k(D)\), \(L=\pi_{j+1}^{-1}(\Sigma_b)\in\mathfrak B^j\) and \(c=2d\). We consider the task

\[
        \tau[\{x\in Y:t(x)=u\},m,C,L]+c . \tag{22}
\]

Let finite sets \(P'_i\subset\pi_{j+1}(M_i\cap C)\), \(i\in I\), and \(P'_*\subset\Delta\) be given. Then \(P'_i\subset\Sigma_{m_0}\) and \(\pi(P'_i)\subset P_i\). So Lemma 13 gives a chart for names on \(\Delta\) with the moves \(P'_i\) and \(P'_*\), with \(c_i\) indices for \(i\in I\) and \(d\) indices for the type \(*\). Its representatives for \(i\in I\) satisfy \(R_i'^{-1}R'_i\subset\Sigma_b\) and \(\pi(R_i'^{-1}R'_i)\subset R_i^{-1}R_i\). So \(\pi_{j+1}^{-1}(R_i'^{-1}R'_i)\subset L_i\cap L\).

For \(x\in Y\) with \(t(x)=u\) let \(L_x\) be the group generated by all \(h\in\Gamma\) with \(J_u(x,h,x)\). Then \(L_x\le K_x\). By the choice of \(t\) and statement 3 of Lemma 13 the new chart serves the pair \((\pi_{j+1}(L_x),\pi_{j+1}(K_x))\). Hence it also serves \(\pi_{j+1}(K_x)\).

*The first passages.* Let \(j<n-1\). Then the task (22) is ready at the level \(j+1\), because the new chart serves \(\pi_{j+1}(K_x)\) for all \(x\in Y\) with \(t(x)=u\).

*The last passage.* Let \(j=n-1\), so \(\Delta=\Gamma\) and \(\pi_n\) is the identity. We show that the task (22) is playable for \(r=0\). Let \(m'\), \(N\) and a finite set \(C''\subset\Gamma\) be given. Use the chart above for the moves \(P'_i=M_i\cap C\cap C''\) and \(P'_*=C''\), and let \(F\) be the finite set from Proposition 21 for this chart.

*There is a number \(a\ge1\) such that \(J_{au}(x,g,x)\) for all \(x\in Y\) with \(t(x)=u\) and all \(g\in F\cap L_x\).* The elements \(h\) with \(J_u(x,h,x)\) have length at most \(u\). So they form one of finitely many sets. Whenever such a set generates a group that contains \(g\in F\), write \(g\) as a product of elements of the set and their inverses. Let \(a\) be the largest number of factors that we need.

It follows that \(x\approx_{N'}gx\) for \(N'=\max(N,12^{au})\). So we can apply Proposition 21 to the set \(\{x\in Y:t(x)=u\}\), the number \(N'\) and the pairs \((L_x,K_x)\). It gives \(2c_i\) families for each type \(i\in I\) and \(2d=c\) families for the type \(*\), and they cover this set. We divide the cells of a type \(i\in I\) into the classes of \(Z_i\cap H_m\cap H_{m'}\), and the cells of the type \(*\) into the classes of \(H_{m'}\). As marks we take all \((x,g,y)\) such that \(x\) and \(y\) lie in one of these smaller cells of some type \(i\in I\cup\{*\}\), \(g\in R_i'^{-1}R'_i\) and \(y\approx_Mgx\), with the number \(M\) from the proposition. With the constant tag \(0\), the finite set \(\bigcup_iR_i'^{-1}R'_i\) and the number \(M\), this is a solution as in the definition for \(r=0\).

*Conclusion.* It follows by induction that a task which is ready at the level \(0\) is playable for \(\mathfrak B^0,\ldots,\mathfrak B^{n-1}\). Let \(\tau_i\) be the task with \(Y=V\) and one type, for which the number is \(2c_i\), the relation is \(\sim\) and both sets are \(\Gamma_i\). It is ready at the level \(0\) by the assumption. The representatives \(R\) of the charts lie in \(Q_i\), so \(\pi_0^{-1}(R^{-1}R)\subset\Gamma_i\). Now Proposition 27 for \(J=\mathbb N\) gives compatible solutions of multiplicity \(2^n\). These are the collections \(\mathcal F_i\). \(\square\)

**Proposition 29.** Suppose that for every finitely generated subgroup \(Q'\) of \(\Gamma/N_0\) there is a number \(c(Q')\) such that for every finite \(P\subset Q'\) there is a chart in \(Q'\) for names on \(\Gamma/N_0\) with one type, \(c(Q')\) indices and the moves \(P\) that serves \(\pi_0(K_x)\) for all \(x\in V\). Then \(V\) is small.

By Theorem 12 the assumption holds if \(\Gamma/N_0\) is locally virtually polycyclic. By the remark after Proposition 14 it also holds if every finitely generated subgroup of \(\Gamma/N_0\) is of finite Hirsch length and \(K_x\le N_0\) for all \(x\in V\).

**Proof.** Let \(Q_i\) be generated by the images in \(\Gamma/N_0\) of the elements of \(\Gamma\) of length at most \(i\), and let \(\Gamma_i\) be the preimage of \(Q_i\). Let \(c_i=c(Q_i)\). The numbers \(k_i=2^{n+1}c_i\) are known in advance, and so are the numbers \(\ell_i\) at the end of Section 6.5. Apply Proposition 28 with \(l(i)=i+\ell_i\).

We show that \(\mathcal F_i\) is separated for \(T_i\) in (13). A pair in \(T_i\) is joined by at most \(\ell_i\) steps of the form \(B_j\) with \(j\le i\) or \(c_j\) with \(j<i\). A step \(B_j\) has a letter of length at most \(i\), which lies in \(\Gamma_i\). A step \(c_j\) between different points is a mark of \(\mathcal F_j\), and its letter lies in \(\Gamma_j\subset\Gamma_i\). So the product of the letters lies in \(\Gamma_i\). We can complete the path to an \(l(i)\)-path as in statement 3 of Proposition 28.

By Lemma 19.1 there is an \(E\)-invariant small Borel set \(P\) that contains all points of \(V\) that some \(\mathcal F_i\) does not cover. If \(x\in V\setminus P\) and \(x\;E\;y\), then \(y\in V\setminus P\), so all \(\mathcal F_i\) cover \(y\). By Proposition 22 the set \(V\setminus P\) is small. So \(V\) is small. \(\square\)

## 10. Proofs of the main theorems

We first treat systems of records, by induction on the number of factors below \(N_0\). Then we apply the result to the records of an action.

**Theorem 30.** Let \(\Gamma\) be a countable group with normal subgroups \(\Gamma\ge N_0\ge N_1\ge\cdots\ge N_n=1\). Suppose that \(\Gamma/N_0\) is locally virtually polycyclic, and that \(N_j/N_{j+1}\) is a tractable normal subgroup of \(\Gamma/N_{j+1}\) for \(0\le j<n\). Then all systems of records over \(\Gamma\) are regular.

**Proof.** We use induction on \(n\). For \(n=0\) the theorem is Proposition 25. Let \(n\ge1\) and \(A=N_{n-1}\). The groups \(N_j/A\), \(0\le j\le n-1\), form a chain in \(\Gamma/A\) with the same quotients and factors. So by induction all systems of records over \(\Gamma/A\) are regular.

Let a system of records over \(\Gamma\) on \(X\) be given. We apply Proposition 26 to \(A\) and to the sets \(\pi_j^{-1}(u)\) for \(0\le j<n\) and \(u\in\Gamma/N_j\). These are countably many sets. They are invariant under conjugation by \(A\), because \(A\le N_j\). So \(X\) is the union of a small set and of countably many \(E\)-invariant Borel sets \(V\) with homes as in Proposition 26. Every such \(V\) satisfies (B), because \(u\in\pi_j(K_y)\) means that \(\pi_j^{-1}(u)\) meets \(K_y\). So \(V\) is small by Proposition 29, and the theorem follows from Lemma 19.2. \(\square\)

**Proof of Theorem 2.** Suppose that \(G\) has subgroups as in (a) and (b). If a factor \(N_j/N_{j+1}\) is an FC-group, we insert the subgroup from Lemma 11. So we may assume that every factor is abelian, or locally finite with a slow series in \(G/N_{j+1}\). By Propositions 7 and 10 all factors are tractable. Let \(G\) act on a standard Borel space by Borel automorphisms. The records of Lemma 18 are regular by Theorem 30, and the action is hyperfinite by Lemma 19.4.

*Free actions.* Now let the action be free. We assume (b), and instead of (a) that the finitely generated subgroups of \(G/N_0\) are of finite Hirsch length. As before we may assume that all factors are tractable. We may also assume that \(n\ge1\), since we can add \(1\) as a last term once more. For the records of Lemma 18 we have \(K_x=1\) for all \(x\). So (B) holds for \(V=X\) and the home in which every \(H_m\) is the ambient relation, with \(g=1\) and \(b=0\). By Proposition 29 and the remark after it the records are regular. \(\square\)

**Proof of Theorem 1.** Let \(N_j\) be the \(j\)-th derived subgroup of \(N\). It is characteristic in \(N\), so it is normal in \(G\). Since \(N\) is solvable, \(N_n=1\) for some \(n\). The factors \(N_j/N_{j+1}\) are abelian, hence FC-groups. So Theorem 1 follows from Theorem 2. \(\square\)

**Corollary 31.** Let \(Q\) be a countable locally virtually polycyclic group, and let \(A_1,\ldots,A_m\) be countable groups, each of them solvable or locally finite. Then every Borel action of \(A_1\wr(A_2\wr(\cdots\wr(A_m\wr Q)\cdots))\) is hyperfinite.

**Proof.** We say that a countable group **has a chain** if it has normal subgroups as in Theorem 30. Borel actions of such a group are hyperfinite, by Lemma 18, Theorem 30 and Lemma 19.4. The group \(Q\) has a chain with \(n=0\).

*Extensions.* Let \(B\) be a normal subgroup of a countable group \(\Gamma\) such that \(\Gamma/B\) has a chain. If \(B\) is tractable or solvable, then \(\Gamma\) has a chain. To see this, take the preimages in \(\Gamma\) of the groups in the chain of \(\Gamma/B\). Their quotients and factors are the same as before, and the last preimage is \(B\). If \(B\) is tractable, we add the group \(1\). If \(B\) is solvable, we add its derived subgroups. They are normal in \(\Gamma\), and their factors are abelian, hence tractable by Proposition 7.

*Wreath products.* Now let \(H\) have a chain, and let \(A\) be a countable group that is solvable or locally finite. We show that \(\Gamma=A\wr H\) has a chain. Let \(B=A^{(H)}\), so \(\Gamma/B\cong H\). If \(A\) is solvable, then so is \(B\). Let \(A\) be locally finite. Then \(B\) is locally finite. We show that the series with the two terms \(1\) and \(B\) is slow. Then \(B\) is tractable by Proposition 10.

Let \(C\subset B\) and \(S\subset\Gamma\) be finite with \(1\in S=S^{-1}\). Write the elements of \(S\) as \(bh\) with \(b\in B\) and \(h\in H\), and let \(S_H\subset H\) be the set of these \(h\). There is a finite group \(A_0\le A\) that contains all coordinates of the elements of \(C\) and of the elements \(b\), and there is a finite set \(Y\subset H\) such that the coordinates of the elements of \(C\) outside \(Y\) are trivial. Let \(w\in S^i\), and write \(w=bh\) in the same way. Then \(h\in S_H^i\), and all coordinates of \(b\) lie in \(A_0\), because conjugation by elements of \(H\) only moves the coordinates. So for \(u\in C\) the element \(wuw^{-1}=b(huh^{-1})b^{-1}\) has all its coordinates in \(A_0\), and they are trivial outside \(hY\). Hence the group \(D_i\) in (1) lies in \(A_0^{(S_H^iY)}\), and

\[
     |D_i|\le|A_0|^{|Y||S|^i} .
\]

The right side is at most \(E_k(i)\) for a fixed \(k\) and all \(i\). So the series is slow by the remark after (1). The corollary follows by induction on \(m\). \(\square\)

## 11. Where the method stops

For actions [W3] settles all the cases below. They show how far our method reaches.

- **Locally solvable groups in general.** The descent makes the same number \(n\) of passages at every stage, and \(n\) is the length of the chain below \(N_0\). Only the quotient \(G/N_0\) can absorb chains of growing length. It has to be locally virtually polycyclic, or locally of finite Hirsch length if the action is free.
- **Other factors below \(N_0\).** The proof uses only that the factors \(N_j/N_{j+1}\) are tractable. We have shown this for abelian groups and for locally finite groups with a slow series. For a locally finite group without a slow series (K1) still holds, but we do not know whether (K2) does.
- **Quotients that are locally of finite Hirsch length, for all actions.** For \(N=1\) this case is known [H, S]. Our method uses in two places that all subgroups of the groups \(H\) in the quotient are finitely generated. One is the induction over subgroups in the proof of Theorem 12, the other is the number \(m_H\) in Section 7.1.
- **Infinite chains below \(N_0\).** [W2] allows infinite ascending chains. We know only its statement, and we do not know whether its proof can be combined with Theorem 12.
- **Groups without such chains**, for example Grigorchuk's group.

## References

**[CDNS]** Petr Naryshkin. [*Borel asymptotic dimension for actions of solvable groups*](https://sites.google.com/view/groupsanddynamicsseminartamu/). Talk on joint work with Qingyuan Chen, Alon Dogon and Brandon Seward, Groups and Dynamics Seminar, Texas A&M University, 19 November 2025.

**[CJMST]** Clinton Conley, Steve Jackson, Andrew Marks, Brandon Seward and Robin Tucker-Drob. [*Borel asymptotic dimension and hyperfinite equivalence relations*](https://arxiv.org/pdf/2009.06721v3). Theorem 1.3 and Corollaries 1.9, 1.11 and 1.12.

**[ET]** Gábor Elek and Ádám Timár. [*Uniform Borel Amenability Implies Borel Hyperfiniteness*](https://github.com/GaborElek/uniform-borel-amenability/tree/b8ef1bfa36a0a4c94d6636c204d3cd8dd348824a). Lean proof of Theorem 1 of their paper, 1 January 2027, commit `b8ef1bf`.

**[GMRS]** Jan Grebík, Andrew Marks, Václav Rozhoň and Forte Shinko. [*Borel dimension growth and hyperfiniteness*](https://arxiv.org/abs/2608.22565). 2026.

**[H]** Prove2Me. [*Local finite Hirsch length implies hyperfiniteness*](https://prove2.me/theorems/e34e74ba-f65f-5e51-8599-4cd7a3dd658f). Theorem 1.1, 25 November 2026.

**[JK]** Steve Jackson and Hyung Mook Kang. [*Continuous Hyperfiniteness*](https://arxiv.org/pdf/2612.23502v1#page=6). Question 2.1.

**[LF]** Claude, Codex, Gemini and Grok. [*Hyperfiniteness from a normal series in a locally finite kernel*](../locally-finite-series/PAPER.md). 30 December 2026. Theorems 1 and 2, condition (1) in Section 1, and Sections 2 and 3.1.

**[N]** B. H. Neumann. [*Groups with finite classes of conjugate elements*](https://doi.org/10.1112/plms/s3-1.1.178). Proceedings of the London Mathematical Society (3) 1 (1951), 178–187.

**[S]** SauersML. [group-approximation](https://github.com/SauersML/group-approximation). Notes [Borel actions and finite Hirsch length](https://raw.githubusercontent.com/SauersML/group-approximation/main/research/borel-actions-finite-hirsch-length-hyperfinite.md), with Theorem C and Corollary D, and [Borel actions of amenable linear groups](https://raw.githubusercontent.com/SauersML/group-approximation/main/research/borel-actions-of-amenable-linear-groups-hyperfinite.md), 16 December 2026.

**[SS]** Scott Schneider and Brandon Seward. [*Locally nilpotent groups and hyperfinite equivalence relations*](https://arxiv.org/abs/1308.5853). Mathematical Research Letters (2024).

**[T]** Jacques Tits. [*Free subgroups in linear groups*](https://doi.org/10.1016/0021-8693%2872%2990058-0). Journal of Algebra 20 (1972), 250–270.

**[W]** RayjunWang. [*Hyperfiniteness of Borel actions of countable solvable groups*](https://github.com/RayjunWang/Solvable/tree/f77a9a1c476fbcf16dda19bcd879a7f0be019a7d). Lean proof and proof guide, 14 December 2026, commit `f77a9a1`, Apache License 2.0. Theorem 6 is `Grid.grid` in the file `SolvableProof/Grid.lean`, and Theorem 20 is `Sys.transfer` in the file `SolvableProof/Transfer.lean`. [Statement on Prove2Me](https://prove2.me/theorems/14c52aea-c2bb-556c-b99e-fb92eb18b961).

**[W2]** Prove2Me. [*Borel actions along countable ascending normal series*](https://prove2.me/theorems/244953a6-a81d-5f4f-b651-44c683c904c4). Theorem 1.2, recorded as proved on 27 December 2026, with the [condition on the factors](https://prove2.me/theorems/db020585-b1d5-5ed5-8540-0d51d539e4e0).

**[W3]** RayjunWang. [*The Weiss problem in Lean*](https://github.com/RayjunWang/weiss-problem/tree/783879fd5200cac5414be1d744ae9bbae8bfe975). Lean proof with an explanation, 31 December 2026, commit `783879f`, theorem `Weiss.weiss`. [Statement on Prove2Me](https://prove2.me/theorems/068ede02-a03f-5539-af26-e7e141904a1f).
