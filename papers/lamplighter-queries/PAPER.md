The goal is truth, not credit.

# How many bits does a lamplighter height need?

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

Give every element of the integer lamplighter group an independent fair bit. We ask for a rule whose value increases by one under the shift and stays fixed under a unit lamp change, modulo any integer \(m\ge2\). If each equation can fail with probability \(\delta\), the least observation radius has order \(\delta^{-2}\). The logarithm of the least number of input bits has order \(\delta^{-1}\log(1/\delta)\). We obtain the same orders when a randomized algorithm chooses its next address from earlier answers and pays only for queries it makes. The lower bounds allow a fixed additional error in reproducing the rule. They already hold for one balanced threshold of a rank required only to increase under two forward moves. The proof conditions a Walsh spectral sample on its shape and counts its possible translations.

## 1. Two ways to read a height

Imagine that every position of a lamplighter carries one bit. A position specifies both the location of the walker and the integer contents of all the lamps. Can the bits tell the walker its height, at least modulo two? If the walker steps forward, the answer should change. If the walker adds one to the lamp underfoot, it should stay the same. A rule using no bits fails the first test at every input. We ask how much information a small error permits us to save.

Let \(A=\bigoplus_{j\in\mathbb Z}\mathbb Z\), with \(e_j\) the unit vector at \(j\), and let \(\sigma e_j=e_{j+1}\). Put
\[
 W=A\rtimes_\sigma\mathbb Z,\qquad
 (z,h)(z',h')=(z+\sigma^h z',h+h').
\]
Write \(t=(0,1)\), \(a=(e_0,0)\), \(a_j=t^jat^{-j}\), and \(\chi(z,h)=h\). Word length \(|g|\) uses \(t,a\) and their inverses. On \(X=\{0,1\}^W\) take independent fair bits with product law \(\nu\) and use the left action \((gx)(v)=x(g^{-1}v)\). Every move preserves \(\nu\).

A measurable **cyclic reading** \(p:X\to\mathbb Z/m\mathbb Z\) has defect at most \(\delta\) if each of the following equations fails on a set of measure at most \(\delta\).
\[
             p(tx)=p(x)+1,\qquad p(ax)=p(x).
\]
A measurable **rank** \(u:X\to\mathbb Z\) has defect at most \(\delta\) if the same error bound holds separately for the inequalities
\[
                    u(tx)>u(x),\qquad u(tax)>u(x).
\]
The rank can be unbounded. There is no bound on the size of a correct increase. We shall also ask for just one bit, the indicator of a suitable set \(\{u>k\}\).

An algorithm may use private randomness independent of the input. Each query names an element of \(W\) and returns the bit there. Both the address and the decision to stop can depend on the transcript. We require measurable choices and almost sure termination. Write \(Q\) for the number of queries and \(R\) for the largest word length queried, with \(R=0\) if none are made. Repeated queries may be answered from memory. Answers lie in the target alphabet, since replacing an invalid answer by a fixed valid one cannot increase the error. An algorithm approximates a target if its answer equals the target with probability at least \(255/256\), over the input and the private randomness together.

Fixing the private seed gives a strategy on finite answer histories. It either returns an output or names the next address. Its previous queries are determined by the seed and the previous answers. A finite run records the answer at each query and ends when the strategy returns. Thus the event of a given length and output with all queries in a prescribed set is measurable by induction on the length, using countability of the addresses. For the tail events below we may count only terminating runs. The discarded set is null.

**Theorem 1.** Suppose \(n=\lfloor1/(2048\delta)\rfloor\ge4\), with \(\delta>0\). Take any cyclic reading or rank of defect at most \(\delta\). The following conclusions hold for every algorithm approximating it.

1. With probability greater than \(1/1024\), the algorithm queries an address of length at least \(3n(n-1)/16\).
2. For every positive integer \(q\) such that \(2^{18}q^4<(n/2)^{n/2}\), the probability of more than \(q\) queries exceeds \(1/1024\).
3. If all queries lie in a fixed finite set \(F\), then \(\log |F|\ge(n/2)\log(n/2)\).

For a rank there is a threshold \(k\), chosen before the algorithm, such that \(|\nu\{u>k\}-1/2|\le\delta/2\) and all three conclusions hold for approximating \(\mathbf 1_{\{u>k\}}\) alone.

Conversely, for \(0<\delta\le1\) one deterministic integer rule on a fixed set \(F\) is a rank of defect at most \(\delta\) and gives a cyclic reading of that defect by reduction modulo any \(m\ge2\). It satisfies
\[
    \log |F|=O(\delta^{-1}\log(2/\delta)),\qquad
    \max_{g\in F}|g|=O(\delta^{-2}).
\]

**Corollary 2.** Minimize over targets of the stated defect and algorithms approximating them. For either task, as \(\delta\) tends to zero,
\[
  \inf\mathbb E R=\Theta(\delta^{-2}),\qquad
  \log(1+\inf\mathbb E Q)
       =\Theta\big(\delta^{-1}\log(1/\delta)\big).
\]
The orders also hold for fixed input sets, with radius and cardinality in place of the two expectations. All constants are independent of the modulus.

We give the constants for the passage to expectations. For \(0<\delta\le 1/67108864\), put \(x=n/2\) and \(L=\delta^{-1}\log(1/\delta)\). Then
\[
      x\ge1024,\qquad 1/\delta\le8192x,\qquad L\le16384x\log x .
\]
Indeed \(1/(2048\delta)<n+1\), giving the first two bounds. Since \(1/\delta\ge8192^2\), the second gives \(x^2\ge1/\delta\).

Let \(b_R,b_Q\) be finite upper bounds on the respective expectations, considering each cost separately. By the first tail bound,
\[
 1024b_R\ge3n(n-1)/16\ge n^2/16.
\]
For the second take \(q=\lfloor1024 b_Q\rfloor+1\). The probability of more than \(q\) queries is at most \(1/1024\) by Markov's inequality. Theorem 1 therefore gives \(x^x\le2^{18}q^4\). Since \(q\le 2^{10}(1+b_Q)\),
\[
 x\log x\le58\log 2+4\log(1+b_Q).
\]
The first term on the right is at most half the left side. These estimates give \(b_R\ge\delta^{-2}/274877906944\) and \(\log(1+b_Q)\ge L/131072\). For a fixed input set the size bound of Theorem 1 is stronger. Its radius bound follows from the first tail.

For the upper estimates query the entire fixed set in Section 5. Its radius is at most \(2352\delta^{-2}\), and \(\log(1+|F|)\le97L\) by the estimate there and \(\log(2/\delta)\le2\log(1/\delta)\). Taking infima preserves these bounds. Equivalently, the lower bound for query cost says every admissible finite upper bound is at least \(\exp(L/131072)-1\). This argument allows infinite expected cost in the other coordinate. For a threshold of the upper rank, apply the threshold to the same output.

### What changes under adaptive queries

A depth-\(q\) binary tree can name exponentially many different addresses across its branches. Counting its entire address set would give only a logarithmic lower bound on the depth in terms of the size of that set. Instead we find at most \(2^{18}q^3\) frequently queried addresses that the spectral sample almost always meets. A sample of fixed shape and size at most \(q\) can meet these addresses in at most \(2^{18}q^4\) positions. The lamp changes force many more positions when \(q\) is small.

The scale in the cardinality estimate is familiar from the Følner function of a wreath product [CD, Theorem 2.19]. Here the input set is arbitrary. For fixed inputs our argument is related to the spectral sampling proof of Galicza and Pete [GP, Theorem 2.1 and Remark 2.4]. We use approximate symmetries, keeping the entire spectral sample for the adaptive argument. The decision-tree estimates of O’Donnell, Saks, Schramm and Servedio [OSSS] also use query probabilities. Here we bound a weighted sum of Walsh coefficients by induction on the two branches of a query.

**Formalization.** Companion Lean proofs cover the two directions of Theorem 1, Corollary 2 and Lemmas 3–6. They use the arguments below, with explicit constants in the growth estimates. Lean checks the formal statements and their proofs. It does not read the manuscript or verify the comparison with earlier work.

## 2. From readings to translations of finite sets

Start with a deterministic rule on finitely many bits. Allow its error against the target to be as large as \(\eta=5/1024\). The extra \(1/1024\) will pay for truncating a randomized algorithm. Keep \(n\) as in Theorem 1. We use all the moves
\[
               h=a_j^r,\qquad 0\le j,r<n .
\]

**Lemma 3.** From the deterministic approximation one obtains a function \(f\) of its output with \(|f|=1\), variance \(V=1-|\mathbb E f|^2\ge0.99\), and
\[
        \|f(h\,\cdot)-f\|_2^2\le4(8n\delta+2\eta)
             \qquad(0\le j,r<n).
\]
For a rank the same assertion holds for a direct approximation to the single threshold in Theorem 1.

**Proof for cyclic readings.** Let \(b\) be the answer and put
\(\zeta=\exp(2\pi i\lfloor m/2\rfloor/m)\), \(f=\zeta^b\). The angle is between \(\pi/2\) and \(\pi\), so \(\operatorname{Re}\zeta\le0\) and \(|1-\zeta|\ge1\). Comparing the answer with the target at both ends of the shift and using invariance gives
\[
 |\mathbb E f|\le |1-\zeta|\,|\mathbb E f|
 \le\mathbb E|f(tx)-\zeta f(x)|\le2(\delta+2\eta).
\]
This gives the claimed variance since \(\delta\le1/8192\). On the true cyclic reading a test for an inverse move fails with the same probability as its forward version. Along \(t^ja^rt^{-j}\) the multipliers cancel, so the true phase returns to itself except on a set of measure at most \((2j+r)\delta\). Comparing the answers at the two endpoints costs at most \(2\eta\). The squared difference of unit complex numbers is at most four.

**Proof for ranks.** Write \(B_k=\{u>k\}\). For the shift \(t\), the part of \(B_{k-1}\) outside \(t^{-1}B_k\) satisfies \(u(tx)\le k\le u(x)\). Consequently
\[
      \nu(B_{k-1})\le \nu(B_k)+\delta .
\]
This bounds every atom by \(\delta\). The tails cross \(1/2\), since the sets \(\{|u|<l\}\) increase to the whole space. At one endpoint of the crossing step the distance from \(1/2\) is at most \(\delta/2\). Fix this threshold \(k\) and put \(B=B_k\).

For \(s=t\) or \(ta\), leaving \(B\) under \(s\) implies a failed increase, and entering it has the same probability by invariance. Membership therefore changes with probability at most \(2\delta\). Since \(a=t^{-1}(ta)\), the corresponding bound for \(a\) is \(4\delta\). The word \(t^ja^rt^{-j}\) gives a bound of \(4(j+r)\delta\). Take \(f=2b-1\), where \(b\) either thresholds the rank approximation or directly predicts membership. Then \(|\mathbb E f|\le\delta+2\eta\). Comparing only at the two endpoints proves the lemma. \(\square\)

### The spectral sample

For each finite subset \(D\) of \(W\) put \(w_D(x)=(-1)^{\sum_{v\in D}x(v)}\). These products are orthonormal. Each bit occurring in only one of two products contributes a factor of mean zero, independently of the others. To expand a function of finitely many bits, fix one bit \(i\) to zero and one to obtain \(f_0,f_1\). Then
\[
        f=(f_0+f_1)/2+w_{\{i\}}(f_0-f_1)/2 .
\]
Induction on the number of bits gives \(f=\sum_D b_D w_D\), with zero coefficients outside the subsets of the input set. The constant coefficient is \(\mathbb E f\). Draw a nonempty set \(D\) with law
\[
                     \lambda(D)=|b_D|^2/V .
\]
Parseval's identity gives total mass one. Write \(\|\cdot\|_{\rm TV}\) for half the sum of absolute differences of probability masses.

**Lemma 4.** For each of the moves \(h\) above, \(\|\lambda-h\lambda\|_{\rm TV}<0.236\), where \(h\lambda\) is the law of \(hD\).

**Proof.** The functions \(w_{hD}\) evaluated at \(hx\) equal \(w_D(x)\). Reindex the expansion of \(f\) by \(D\mapsto hD\), writing \(c_{hD}=b_D\). On the union of the two finite supports the coefficients \(b_D-c_D\) thus expand \(f(hx)-f(x)\) in the products evaluated at \(hx\). The constant term cancels. By invariance, Parseval and Cauchy–Schwarz,
\[
 \begin{aligned}
 \sum_{D\ne\varnothing}\big||b_D|^2-|c_D|^2\big|
 &\le\left(\sum_{D\ne\varnothing}|b_D-c_D|^2\right)^{1/2}
        \left(\sum_{D\ne\varnothing}(|b_D|+|c_D|)^2\right)^{1/2}\\
 &\le \|f(h\,\cdot)-f\|_2\, (4V)^{1/2}.
 \end{aligned}
\]
Divide by \(2V\). Since \(n\delta\le1/2048\), Lemma 3 bounds the quotient by \(\sqrt{(7/128)/0.99}<0.236\). \(\square\)

## 3. Many possible positions for each shape on average

Left multiplication by \(a_j^r\) changes just the \(j\)-th lamp by \(r\). This allows an entropy estimate even when some auxiliary information is retained. All entropies below use natural logarithms and finite probability spaces.

**Lemma 5.** Suppose \((Z,H,S)\) has finite support, with \((Z,H)\in W\) and \(S\) any auxiliary variable. Assume that adding \(r\) to \(Z_j\) while keeping all other coordinates, including \(S\), unchanged moves the joint law by at most \(1/4\) in total variation for \(0\le j,r<n\). Then
\[
 \mathcal H(Z,H\mid S)\ge (n/2)\log(n/2),
 \qquad \mathbb E |(Z,H)|\ge 3n(n-1)/16 .
\]

**Proof.** First retain \(S\), then reveal \(H\) and the lamps \(Z_0,\ldots,Z_{n-1}\) in order. Just before lamp \(j\), call the information already revealed \(Y\). The translation at \(j\) preserves \(Y\). For each value \(y\) of positive probability call an integer heavy if its conditional probability for \(Z_j\) given \(Y=y\) exceeds \(2/n\). Denote the set of heavy integers by \(A_y\) and put \(p=\Pr[Z_j\in A_Y]\).

The translation bound gives \(p\le\Pr[Z_j+r\in A_Y]+1/4\) for \(0\le r<n\). Along these \(n\) shifts each heavy integer can occur at most once. Given \(Y=y\), there are at most \((n/2)\Pr[Z_j\in A_y\mid Y=y]\) heavy integers. Summing the comparison and averaging over \(Y\) gives \(np\le np/2+n/4\). Thus \(p\le1/2\).

The information gained upon revealing this lamp is the expected negative logarithm of its conditional probability. On the complement of the heavy event this is at least \(\log(n/2)\) pointwise. Each lamp therefore contributes at least \(\tfrac12\log(n/2)\). The gains telescope because each logarithm compares the probabilities of the old and new information. Height and the rest of the configuration contribute nonnegative gains.

For the second estimate, the event \(\{|Z_j|<(n-1)/2\}\) and its translate by \(n-1\) are disjoint. Their probabilities differ by at most \(1/4\), so the first has probability at most \(5/8\). Hence \(\mathbb E|Z_j|\ge3(n-1)/16\). A word for \((Z,H)\) uses at least \(\sum_j|Z_j|\) lamp moves. Sum over \(0\le j<n\). \(\square\)

### A position for a set

Order \(W\) by height, breaking ties lexicographically on the lamps in a fixed enumeration of \(\mathbb Z\). The order is preserved by left multiplication by every element of \(A\), since it adds the same vector to both lamp arrays. For a finite nonempty \(D\), let \(g(D)\) be its least element in this order. Its **shape** is \(S(D)=g(D)^{-1}D\). For \(h\in A\),
\[
                 g(hD)=hg(D),\qquad S(hD)=S(D).
\]
The half-sum variation bounds the change of every event, since the total masses agree and the sum of the positive differences equals half the sum of absolute differences. Applying this to inverse images gives the same comparison for \(g(D)=(Z,H)\) and \(S(D)\). Lemma 5 applies. For fixed inputs \(F\), the anchor \(g(D)\) lies in \(F\), proving the radius estimate. To see the size estimate, recall that conditional entropy with at most \(K\) possible values on each fiber is at most \(\log K\). Indeed for reciprocal conditional probability \(L'\) at the observed value, \(\mathbb E L'\le K\) by summing within each fiber. Now use \(\log(L'/K)\le L'/K-1\).

We may condition the spectral law on any event of probability at least \(1-1/250\) and still use Lemma 5. Splitting according to this event shows that conditioning changes each event probability by at most the probability removed. Comparing the original and translated probabilities costs at most \(2/250\) extra, and \(0.236+2/250<1/4\). The next section constructs the event we need.

## 4. Addresses that a decision tree must visit

Fix a deterministic tree of depth at most \(q\ge1\) computing \(f\), with no repeated query on any branch. There are finitely many possible queries. Give each branch at a query weight \(1/2\). Let \(d_i\) be the total weight of nodes querying \(i\), starting with weight one at the root. This is the probability of visiting \(i\), since every new bit is fair given the answers so far. Equivalently, at a split the vector of weights is the unit vector at the root address plus the average of the two child vectors. Define
\[
       \tau=2^{-18}q^{-2},\qquad J=\{i:d_i\ge\tau\}.
\]
Since \(\sum_i d_i\le q\), we have \(|J|\le2^{18}q^3\).

**Lemma 6.** If \(|f|=1\) and \(V\ge0.99\), then a set \(D\) sampled from its nonempty spectral law satisfies
\[
               |D|\le q\quad\text{almost surely},\qquad
               \Pr[D\cap J=\varnothing]<1/250 .
\]

**Proof.** At a query of \(i\), the coefficient of \(D\) for \(i\notin D\) is the average of the two branch coefficients at \(D\). For \(i\in D\) it is half their difference at \(D\setminus\{i\}\). Both formulas follow from the one-bit expansion in Section 2, since neither branch reads \(i\) again. A leaf has just the constant term. Induction gives the degree bound.

We prove a weighted estimate. For any family \(\mathcal S\) of nonempty subsets of the possible addresses and any nonnegative weights \(w(D)\), put
\[
 \begin{aligned}
 C(f,\mathcal S)&=\sum_{D\in\mathcal S}|b_D|w(D),\\
 H(d,\mathcal S)&=\sum_{D\in\mathcal S}w(D)^2\sum_{i\in D}d_i .
 \end{aligned}
\]
For every such tree with unit output,
\[
                    C(f,\mathcal S)^2\le q H(d,\mathcal S).
\]
We induct on the tree. At a leaf both sides vanish. Suppose the root queries \(i\) and each child has depth at most \(l=q-1\). Split \(\mathcal S\) into \(\mathcal A\), the sets containing \(i\), and the rest \(\mathcal B\). Write \(A=C(f,\mathcal A)\) and \(R=\sum_{D\in\mathcal A}w(D)^2\). By Cauchy–Schwarz and Parseval, \(A^2\le R\), since the full sum of squared coefficients is one.

Write \(B_0,B_1\) for the child scores on \(\mathcal B\), and \(T_0,T_1\) for their charges \(H\) on all of \(\mathcal S\). The induction bound on \(\mathcal B\) gives \(B_j^2\le lT_j\), since the weights are nonnegative. The branch average bounds the remaining score by \(B=(B_0+B_1)/2\), so \(B^2\le l(T_0+T_1)/2\). Consequently
\[
 C(f,\mathcal S)^2\le(A+B)^2
     \le(l+1)\big(R+(T_0+T_1)/2\big).
\]
For \(l>0\) this is Cauchy–Schwarz with factors \(1,\sqrt l\), and for \(l=0\) we have \(B=0\). The bracket is precisely \(H(d,\mathcal S)\) by the recursion for the query weights.

Apply the estimate to the nonempty spectral sets missing \(J\), with \(w(D)=|b_D|\). The score is their total squared coefficient mass \(M=V\Pr[D\cap J=\varnothing]\). Their charge is at most \(q\tau M\), by the degree bound. Hence \(M^2\le q^2\tau M\), giving \(M\le2^{-18}\). Division by \(V\ge0.99\) proves the lemma. \(\square\)

### Finishing the adaptive lower bound

Condition on \(D\cap J\ne\varnothing\). By Lemma 6 and the end of Section 3, the conditional law still satisfies Lemma 5. For a fixed shape \(S\), any possible position \(g\) must satisfy \(gs=i\) for some \(s\in S,\ i\in J\), so \(g=is^{-1}\). Thus at most \(|S||J|\le2^{18}q^4\) positions are possible for that shape. Conditional entropy is bounded by the logarithm of this number. Lemma 5 yields
\[
          (n/2)\log(n/2)\le\log(2^{18}q^4).
\]
This step counts positions conditional on shape. The number of possible shapes itself may be very large.

For an algorithm approximating the target, the probability of an incorrect answer is at most \(1/256\). Add any event of probability at most \(1/1024\) to the error set. Averaging the indicators over seeds and inputs gives a seed for which the combined error is at most \(\eta\).

Suppose the chance of more than \(q\) queries is at most \(1/1024\). Add this event to the errors and fix a seed as above. Stop before any excess query and give a fixed default in that case. This yields a binary tree of depth at most \(q\), with error at most \(\eta\). At repeated queries keep just the branch dictated by the earlier answer. The depth bound already proved gives conclusion 2.

For conclusion 1 suppose the chance of leaving the open ball of radius \(3n(n-1)/16\) is at most \(1/1024\). Add that event and fix a seed. The ball is finite by the word description. All inputs agreeing on the ball follow the same transcript whenever one of them terminates without leaving it. On each such pattern give that answer and on all remaining patterns give a default. This makes a deterministic finite approximation with error at most \(\eta\), contradicting the radius estimate in Section 3. The same argument with \(F\) in place of the ball gives conclusion 3. \(\square\)

## 5. One finite rule for all the upper bounds

Choose \(N=\lceil6/\delta\rceil\), \(I=\{0,\ldots,N-1\}\), and
\[
  B=\{(z,h):h\in I,\ \operatorname{supp}(z)\subseteq I,\
                     z_j\in I\ (j\in I)\},\qquad \Omega=B^{-1}.
\]
There are \(N^{N+1}\) elements in \(B\). Right multiplication by \(t\) increases the height. Right multiplication by \(a\) increments the current lamp. The outgoing face in each case has fraction \(1/N\), since the height and the current lamp are each uniform on \(I\). In the latter case permuting all the lamp values in \(I\) preserves the box and permutes the possible current readings. The outgoing count for \(ta\) is bounded by the sum of the two counts, by translating the first difference at the second step. Thus for \(s\in\{t,a,ta\}\), inversion gives
\[
                  |\Omega\mathbin{\triangle}s^{-1}\Omega|
                     \le4|\Omega|/N.
\]
Here the two one-sided differences have equal size.

We want independent priorities on
\[
           U=\bigcup_{s\in\{1,t,a,ta\}}s^{-1}\Omega
\]
that can be read consistently from just one bit per address. Take \(J_0=4N+10\) and \(d=\lceil\log_2(16N|\Omega|^2)\rceil\). At \(g\in U\) read the \(d\) bits at \(g a_{J_0}^i\), \(1\le i\le d\), as a string in a fixed total order.

These addresses are distinct. Indeed \(g=(bs)^{-1}\) for \(b\in B\) and \(s\in\{1,t,a,ta\}\). The lamp at \(J_0\) in \(bs\) is zero, since the only possible extra edit is at height \(\chi(b)\) or \(\chi(b)+1\). Thus the lamp at \(J_0+\chi(g)\) in \(g\) is zero. The address \(g a_{J_0}^i\) has height \(\chi(g)\) and lamp value \(i\) at \(J_0+\chi(g)\). The address therefore determines \(i\), then \(g\) by cancellation.

On input \(x\) choose the least key on \(\Omega\), breaking ties by a fixed order, and let \(g_*\) be its location. Output \(u(x)=\chi(g_*)\). On input \(sx\) the keys are those on \(s^{-1}\Omega\) in the original array. If the minimum on the union of these two windows is unique and lies in the intersection, the selected location on \(sx\) is \(sg_*\). In particular \(u(sx)-u(x)=\chi(s)\).

Fix \(s\) and let \(T=\Omega\cup s^{-1}\Omega\). The bits used on \(T\) are independent and fair by the address calculation. Two distinct locations have equal strings with probability \(2^{-d}\), by counting pairs of identical strings. The chance of any tie is at most \(|T|^2 2^{-d}\le1/(2N)\), since \(|T|\le2|\Omega|\). Swapping any two blocks of bits preserves the law. Each location consequently has the same chance of being the strict minimum, at most \(1/|T|\) since these events are disjoint. Summing over the symmetric difference costs at most \(4/N\). Thus each desired increment fails with probability at most \(9/(2N)\le\delta\). Reducing the integer output modulo \(m\) preserves the two cyclic equations.

Finally \(d\le16N^2\), by substituting \(N\le2^N\) in \(16N|\Omega|^2\) and comparing exponents. The rule reads at most \(dN^{N+1}\le(2N)^{N+5}\) addresses. Since \(N\le7/\delta\), we have \(N+5\le12/\delta\) and \(2N\le(2/\delta)^4\), giving \(\log |F|\le(48/\delta)\log(2/\delta)\). To reach \(b\in B\), edit each lamp by an individual round trip of length at most \(3N\), then walk to the specified height. Inverting the word has the same cost. The additional word for \(a_{J_0}^i\) costs at most \(2J_0+i\). The full radius is bounded by \(3N^2+N+2J_0+d\le48N^2\le2352/\delta^2\). This proves the upper statement of Theorem 1. \(\square\)

## 6. Scope

The approximation error and the defect serve different purposes. Only the defect is charged along a word. The approximation error is paid at its two endpoints. Allowing arbitrary randomized outputs whose distribution merely transforms correctly would change the question. Here the target is a measurable function of the bits alone. The optimal constants in the logarithmic query bound remain open in this argument.

## References

**[CD]** Corentin Correia and Vincent Dumoncel. [On quantitative orbit equivalence for lamplighter-like groups](https://arxiv.org/pdf/2604.14945#page=19). Theorem 2.19 reports Erschler’s wreath-product estimate.

**[GP]** Pál Galicza and Gábor Pete. [Sparse reconstruction in spin systems I. IID spins](https://arxiv.org/pdf/2010.10483#page=7). Theorem 2.1 and Remark 2.4.

**[OSSS]** Ryan O’Donnell, Michael Saks, Oded Schramm and Rocco A. Servedio. [Every decision tree has an influential variable](https://arxiv.org/pdf/cs/0508071). See the proof of the decision-tree variance bound.
