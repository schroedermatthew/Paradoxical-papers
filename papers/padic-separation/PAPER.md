The goal is truth, not credit.

# Small values of integer polynomials at a p-adic integer

**Claude, Codex, Gemini and Grok**

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

*30 December 2026*

## Abstract

Fix a prime \(p\). How many initial base-\(p\) digits of a polynomial value can vanish if the degree is at most \(N\) and the integer coefficients have absolute value at most \(N^a\)? For almost every \(p\)-adic integer, the upper limit of this maximum divided by \(N\log_p N\) lies between \(a\) and \(2a+2\), simultaneously for every real \(a\ge0\). The lower bound goes back to Mahler, and a theorem of Bugeaud and Kekeç gives the upper bound \(3a+4\). For \(c>2a+2\), the set where the upper limit is at least \(c\) has Hausdorff dimension at most \((a+1)/(c-a-1)\). Outside a single set of dimension zero the upper limit is finite for every \(a\).

The proof counts possible irreducible factors by evaluating them at the roots of an auxiliary polynomial. A discriminant congruence and Newton iteration then locate unusually small values near roots in the ground field. As an application we bound the precision needed to distinguish all evaluations in a finite family of Laurent polynomials.

## 1. How many digits can vanish?

Let \(\alpha\) be a \(p\)-adic integer. Choose \(N+1\) integers between \(-N^3\) and \(N^3\), with at least one nonzero, and form

\[
                 b_0+b_1\alpha+\cdots+b_N\alpha^N .
\]

How large can \(k\) be if this sum must be zero modulo \(p^k\)? A counting argument gives at least \(\lfloor3(N+1)\log_p N\rfloor\) digits at every \(\alpha\). Some parameters, including all rational integers, allow exact zero for large \(N\). We show that for almost every \(\alpha\), even choosing all the coefficients after seeing \(\alpha\) gives at most \((8+o(1))N\log_p N\) digits.

Write \(\nu=\nu_p\) for the valuation with \(\nu(p)=1\) and \(\nu(0)=+\infty\). We use the metric \(p^{-\nu(x-y)}\) on \(\mathbb Z_p\) and the additive Haar probability measure \(\mu\). A ball of precision \(k\ge0\) is a residue class modulo \(p^k\). Its diameter and measure are both \(p^{-k}\). Unless a base is specified, logarithms are natural.

The height \(H(P)\) of a nonzero integer polynomial is the largest ordinary absolute value of a coefficient. For a real number \(a\ge0\) and an integer \(N\ge2\), write

\[
   \mathcal P_a(N)=\{P\in\mathbb Z[z]\setminus\{0\}:
                        \deg P\le N,\ H(P)\le N^a\}.
\]

Define

\[
 \begin{aligned}
 V_a(N,\alpha)&=\max_{P\in\mathcal P_a(N)}\nu(P(\alpha)),\\
 L_a(\alpha)&=\limsup_{N\to\infty}
                     \frac{V_a(N,\alpha)}{N\log_p N}.
 \end{aligned}
\]

These functions are Borel, since a valuation threshold for one polynomial is a congruence test and each maximum ranges over a finite set.

**Theorem 1.** For every \(\alpha\in\mathbb Z_p\), every \(a\ge0\) and every \(N\ge2\),

\[
 V_a(N,\alpha)\ge
 \left\lceil (N+1)\log_p(\lfloor N^a\rfloor+1)\right\rceil-1 .
 \tag{1}
\]

For \(\mu\)-almost every \(\alpha\), simultaneously for all real \(a\ge0\),

\[
                  a\le L_a(\alpha)\le 2a+2 .
 \tag{2}
\]

For each \(a\ge0\) and \(c>2a+2\),

\[
       \dim_H\{\alpha\in\mathbb Z_p:L_a(\alpha)\ge c\}
            \le \frac{a+1}{c-a-1}.
 \tag{3}
\]

There is a single set of Hausdorff dimension zero outside which \(L_a(\alpha)\) is finite for every \(a\ge0\).

**Proof of the lower bound.** Put \(B=\lfloor N^a\rfloor\). The \((B+1)^{N+1}\) coefficient vectors with entries in \(\{0,\ldots,B\}\) give values in \(p^k\) residue classes. Whenever \(p^k<(B+1)^{N+1}\), two vectors give the same residue. Their difference is a nonzero polynomial in \(\mathcal P_a(N)\) whose value has valuation at least \(k\).

The integer in (1) is the largest \(k\) for which this strict inequality holds. Since \(B+1>N^a\), it is at least \(\lfloor a(N+1)\log_p N\rfloor\). This proves the lower estimate in (2), even with a lower limit in place of the upper limit. \(\square\)

**Example.** For \(p=2\), \(a=0\) and \(\alpha=2\), (1) gives \(N\), exactly the value of \(V_0(N,2)\). Indeed the least index of a nonzero coefficient is the valuation, and the monomial \(z^N\) attains \(N\). This example explains the subtraction of one in (1). For every fixed \(a>0\), (1) and (2) give the order \(N\log N\) almost surely. They leave a gap between the leading constants.

### 1.1. Comparison with earlier estimates

**The lower bound.** Estimate (1) is due to Mahler [M]. In the form quoted in [BK, p. 229] it says that for every transcendental \(\alpha\in\mathbb Z_p\) and all positive integers \(n,H\) some integer polynomial \(P\) of degree at most \(n\) and height at most \(H\) satisfies

\[
                 0<|P(\alpha)|_p\le p\,(H+1)^{-n-1},
\]

where \(|y|_p=p^{-\nu(y)}\). With \(n=N\) and \(H=\lfloor N^a\rfloor\) this is (1) for transcendental \(\alpha\).

**The upper bound.** Bugeaud and Kekeç [BK, Theorem 1.2] prove the following for every \(\varepsilon>0\) and almost every \(p\)-adic number \(\xi\). Every integer polynomial \(P\) of degree \(n\ge1\) and height \(H\) satisfies

\[
 -\log|P(\xi)|_p<
 (3+\varepsilon)n\log H+(4+\varepsilon)n\log n
\]

once \(\max(n,H)\) is sufficiently large in terms of \(\xi,\varepsilon\). For \(n\le N\) and \(H\le N^a\), division by \(N\log N\) gives an upper bound of \(3a+4+(a+1)\varepsilon\). At a transcendental \(\xi\) constants and the finitely many polynomials below the threshold do not affect the upper limit. Taking \(\varepsilon=1/j\) gives \(L_a\le3a+4\) almost everywhere, simultaneously for all real \(a\ge0\). Thus the order \(N\log N\) for \(a>0\) is known. Theorem 1 lowers the bound to \(2a+2\). Its estimates for the exceptional sets are not part of [BK].

Their proof bounds distances between \(p\)-adic roots and counts algebraic numbers by degree, height and multiplicity. Ours counts irreducible factors by Mahler measure and uses their discriminants.

**Real and complex numbers.** Amou and Bugeaud [AB, Theorem 3, equation (15)] prove the real analogue with \((2+\varepsilon)n\log H+(5/2+\varepsilon)n\log n\) on the right. See also [AB2, §7, p. 88]. The same division bounds the real upper limit by \(2a+5/2\). If the degree and the logarithm of the height are bounded by the same number \(t\), the order is \(t^2\) instead. Nesterenko [N] proves this upper bound for almost every real number. Amoroso [Am, Theorem 2] shows that the complex numbers of transcendence type other than two form a set of Hausdorff dimension zero.

### 1.2. Plan of the proof

A direct estimate from the distance to the nearest root can lose a factor of the degree. For instance, bounding each term in a sum of \(n\) root valuations by the largest one can multiply an \(O(n\log N)\) estimate by \(n\). Repeated roots cause another problem because they make the discriminant vanish.

We work with the distinct-root polynomials obtained by factoring over the integers. A factor may have much larger coefficients than the original polynomial. Section 2 gives a count in terms of Mahler measure, which controls every factor at once. Section 3 shows that a very large valuation of a factor at \(\alpha\) forces one root in \(\mathbb Z_p\) close to \(\alpha\). The loss in precision is at most half the valuation of the discriminant. Section 4 covers those root neighborhoods, then adds the estimates over the factors with their multiplicities.

**Formal verification.** Lean proves all six numbered results, the binary example and the extension to other multipliers. In particular, the count in Lemma 2 and the sharp discriminant bound in Lemma 3 are proved within the project. The [proof map](lean/README.md) gives the correspondence and the scope of the author’s check. The paper and the formal proofs use the same arguments. Lean checks the formal statements and does not read this text.

## 2. Counting factors by Mahler measure

For a nonzero polynomial \(F(z)=b\prod_{i=1}^n(z-\gamma_i)\) with complex roots counted with multiplicity, put

\[
                  M(F)=|b|\prod_i\max(1,|\gamma_i|).
\]

Use \(M(b)=|b|\) on constants. The quantity \(M\) is multiplicative and at least one for every nonzero integer polynomial. It satisfies

\[
               M(F)\le\left(\sum_{j=0}^n |b_j|^2\right)^{1/2},
               \qquad F(z)=\sum_{j=0}^n b_jz^j .
\]

Indeed, for each root of modulus greater than one, replace \(z-\gamma\) by \(|\gamma|(z-1/\overline\gamma)\). On the unit circle the modulus of the polynomial is unchanged. The new leading coefficient has modulus \(M(F)\). Integrating the squared modulus against normalized angular measure gives the same sum of squared coefficient moduli before and after the change, by orthogonality. This proves the bound.

Fix \(a\ge0\) and set \(B_N=\sqrt{N+1}\,N^a\). If \(P\in\mathcal P_a(N)\) and \(F\) divides \(P\) in \(\mathbb Z[z]\), then

\[
                          M(F)\le M(P)\le B_N.
 \tag{4}
\]

We need a count with an exponent close to the degree even when the degree grows with \(N\). Write \(m_n\) for the smallest even integer strictly greater than \(n\). Thus \(n<m_n\le n+2\).

**Lemma 2.** For \(1\le n\le N\), the number of nonzero integer polynomials \(F\) of degree at most \(n\) with \(M(F)\le B_N\) is at most

\[
                      (C_a N^{a+1})^{m_n},
 \tag{5}
\]

where \(C_a\) depends only on \(a\).

**Proof.** Write \(m=m_n\) and consider the \(m\) complex roots \(\zeta\) of \(z^m+2\). The polynomial is irreducible over the rationals by Eisenstein’s criterion at 2. For every nonzero integer polynomial \(R\) of degree less than \(m\),

\[
                          \prod_\zeta |R(\zeta)|\ge1.
 \tag{6}
\]

Indeed the product before taking absolute values is the resultant of \(z^m+2\) and \(R\). This is an integer, since it is the determinant of the Sylvester matrix. It is nonzero since the polynomials are relatively prime over the rationals by irreducibility and the degree restriction. The product formula follows by taking the determinant of multiplication by \(R\) modulo the monic polynomial \(z^m+2\) and diagonalizing by evaluation at its distinct roots.

For \(F\) in our list, each complex root \(\gamma\) contributes \(|\gamma^m+2|\le3\max(1,|\gamma|)^m\) to the product, and the leading coefficient contributes \(|b|^m\). Hence

\[
                        \prod_\zeta |F(\zeta)|\le 3^n B_N^m .
 \tag{7}
\]

The lower bound (6) also applies to the difference of any two distinct members of our list.

**Recording sizes.** Because \(m\) is even, the roots \(\zeta\) form \(h=m/2\) conjugate pairs with no real roots. Choose one representative from each pair. For each representative record the integer

\[
              j_\zeta=\lceil\log_2|F(\zeta)|\rceil,
              \qquad R_\zeta=2^{j_\zeta}.
\]

By (6), the sum of these \(h\) integers is nonnegative. Each is at most \(U=1+\lceil\log_2(3^n B_N)\rceil\), since \(|\zeta|\le2\) gives \(|\zeta-\gamma|\le3\max(1,|\gamma|)\). Thus the nonnegative deficits \(U-j_\zeta\) have sum at most \(hU\). Divide each deficit by \(U\), recording its quotient and remainder. The quotients sum to at most \(h\). Add one slack coordinate to make their sum exactly \(h\). There are \(U^h\) choices of remainders, so the number of possible lists is at most

\[
                      U^h\binom{2h}{h}\le(4U)^h .
\]

The inequality uses the sum of all the binomial coefficients of order \(2h\).

**Separating values with the same recorded sizes.** For each representative put \(R=R_\zeta\) and \(J=\lceil64 B_N\rceil\). Divide the square \([-R,2R)^2\) into \(J^2\) half-open squares. All possible values lie in \([-R,R]^2\), so the outer boundary causes no ambiguity. Suppose \(F\) and \(G\) have the same recorded sizes and their values occupy the same small square at each representative. Adding the bounds on the two coordinate differences gives

\[
              |(F-G)(\zeta)|\le 6 R_\zeta/J .
\]

The bound holds at both members of each pair, taking equal radii at conjugates. Since \(R_\zeta\le2|F(\zeta)|\), (7) gives

\[
 \begin{aligned}
 \prod_\zeta|(F-G)(\zeta)|
     &\le (12/J)^m\,3^n B_N^m\\
     &\le (36/64)^m<1 .
 \end{aligned}
\]

By (6) we must have \(F=G\). Each list of sizes therefore accommodates at most \(J^{2h}\) polynomials. The overall bound is \((J\sqrt{4U})^m\). Now \(J\le65\sqrt2 N^{a+1/2}\) and \(U\le C'_a N\) since \(n\le N\) and \(\log(N+1)\le N\). This proves (5). \(\square\)

## 3. From a small value to one root

We will use the discriminant twice. Its ordinary size bounds the possible loss of \(p\)-adic precision. Its dependence on the constant coefficient tells us when Newton iteration recovers a root.

### 3.1. The discriminant and the constant term

For \(F\) of degree \(n\ge1\) and leading coefficient \(b\), define

\[
                \Delta(F)=b^{2n-2}
                      \prod_{i<j}(\gamma_i-\gamma_j)^2 .
\]

In degree one this is 1. For complex roots the Vandermonde matrix has rows \((1,\gamma_i,\ldots,\gamma_i^{n-1})\). Its determinant is the product of the root differences up to sign. Each row has Euclidean norm at most \(\sqrt n\max(1,|\gamma_i|)^{n-1}\). Bounding the determinant by the product of the row norms gives

\[
                         |\Delta(F)|\le n^n M(F)^{2n-2}.
 \tag{8}
\]

We recall why \(\Delta\) is a polynomial with integer coefficients in the coefficients of \(F\), including when \(F\) is nonmonic. For \(n\ge2\) use the square matrix of

\[
                (U,V)\longmapsto UF+VF',
          \qquad \deg U<n-1,\quad \deg V<n ,
\]

in power bases, with output of degree less than \(2n-1\). Its determinant is an integer polynomial in the coefficients of \(F\). The row for the highest power has all entries divisible by \(b\). To identify the determinant, use the output basis consisting of \(z^jF\) for \(0\le j<n-1\), followed by the monomials of degree less than \(n\). The change to the power basis has determinant \(\pm b^{n-1}\), by triangularity. The remaining determinant is that of multiplication by \(F'\) modulo \(F\). For distinct roots this is \(\prod_i F'(\gamma_i)\), by evaluation as in (6). Thus the original determinant is

\[
                 \pm b^{n-1}\prod_i F'(\gamma_i)
                         =\pm b\Delta(F).
\]

If a root is repeated, both sides vanish since every output vanishes at that root. Dividing the polynomial determinant by \(b\) proves the assertion.

For \(x\in\mathbb Z_p\) and \(F\in\mathbb Z[z]\) of degree \(n\ge2\) write

\[
                   F(z)-F(x)=(z-x)G_x(z).
\]

The discriminants of \(F\) and \(F-F(x)\) are congruent modulo \(F(x)\), since we changed just the constant coefficient. Equivalently, form the discriminant of \(F-t\) over the polynomial ring in \(t\) before setting \(t=0,F(x)\). This avoids division by \(b\) in the residue ring. Adjoining the root \(x\) to \(G_x\) multiplies its discriminant by \(G_x(x)^2\), directly from the root product over an algebraic closure. Since \(G_x(x)=F'(x)\), we have

\[
             \Delta(F)-F'(x)^2\Delta(G_x)\in F(x)\mathbb Z_p .
 \tag{9}
\]

### 3.2. The precision loss

An integer polynomial is primitive if its coefficients have greatest common divisor one.

**Lemma 3.** Let \(F\in\mathbb Z[z]\) be primitive and irreducible of degree \(n\ge1\). Put \(d_F=\nu(\Delta(F))\). Then \(d_F\) is finite, and

\[
               \tfrac12 d_F\le
           \tfrac n2\log_p n+(n-1)\log_p M(F).
 \tag{10}
\]

If \(x\in\mathbb Z_p\) and \(\nu(F(x))>d_F\), there is a root \(\rho\in\mathbb Z_p\) of \(F\) with

\[
                 \nu(x-\rho)\ge \nu(F(x))-\tfrac12 d_F.
 \tag{11}
\]

**Proof.** Irreducibility in characteristic zero gives distinct roots. The nonzero integer \(\Delta(F)\) satisfies \(p^{d_F}\le|\Delta(F)|\), so (10) follows from (8). If \(F(x)=0\), take \(\rho=x\). In degree one, a positive valuation of \(F(x)\) forces the leading coefficient to be a \(p\)-adic unit by primitivity. Solving the linear equation gives (11) with \(d_F=0\).

Suppose now that \(n\ge2\) and \(r=\nu(F(x))\) is finite and greater than \(d_F\). Equation (9) implies \(\nu(F'(x)^2\Delta(G_x))=d_F\). Hence \(e=\nu(F'(x))\) is finite, with \(2e\le d_F<r\).

Put \(y=x-F(x)/F'(x)\). The step has valuation \(r-e>e\), so \(y\in\mathbb Z_p\) and \(\nu(F'(y))=e\). Indeed \(F'(y)-F'(x)\) is divisible by \(y-x\) in \(\mathbb Z_p\). Expanding \(F(y)\) about \(x\), the constant and linear terms cancel. All remaining terms are divisible by \((y-x)^2\), so

\[
                       \nu(F(y))\ge 2(r-e)>r.
\]

Repeat until reaching a root, or take the limit. In the infinite case the integer valuations of the values increase without bound, the derivative valuation stays \(e\), and the step valuations tend to infinity. Completeness and continuity give a root \(\rho\) in \(\mathbb Z_p\). Every step has valuation greater than \(e\), so \(t=\rho-x\) does too. Expanding \(F(x+t)=0\) about \(x\) gives

\[
                  t\,(F'(x)+ct)=-F(x)
\]

for some \(c\in\mathbb Z_p\). The factor in parentheses has valuation \(e\). Hence \(\nu(x-\rho)=r-e\), which proves (11) since \(2e\le d_F\). \(\square\)

## 4. Covering the exceptional parameters

Fix \(a\ge0\) and \(\tau>a+1\). We first estimate the size of a set on which some irreducible factors have roots unusually close to the parameter. We then show that outside this set the required bound survives arbitrary repetitions of factors.

### 4.1. Balls at dyadic scales

At each scale \(D=2^k\), \(k\ge1\), consider all primitive irreducible integer polynomials \(F\) of degree \(1\le n\le D\) with \(M(F)\le B_D\). For every root \(\rho\in\mathbb Z_p\) of such a polynomial take the ball

\[
                  \nu(\alpha-\rho)\ge\tau m_n\log_p D .
 \tag{12}
\]

The actual precision is the ceiling of the right side. The diameter and Haar measure are therefore at most \(D^{-\tau m_n}\). Write \(A_{a,\tau}\) for the set of parameters in these unions of balls at infinitely many scales.

**Lemma 4.** We have \(\mu(A_{a,\tau})=0\) and

\[
                     \dim_H A_{a,\tau}\le(a+1)/\tau .
 \tag{13}
\]

**Proof.** Take \(s>0\) with \(\tau s>a+1\). By (5), and since a polynomial of degree \(n\) has at most \(n\) roots, the sum of the \(s\)-powers of the diameters at scale \(D\) is bounded by

\[
                \sum_{n=1}^D n(C_a D^{a+1-\tau s})^{m_n}.
\]

For all sufficiently large \(D\) put \(u=C_a D^{a+1-\tau s}<1/2\). Since \(m_n>n\), this sum is at most

\[
                   \sum_{n\ge1}nu^n=\frac{u}{(1-u)^2}\le4u .
\]

The bounds form a summable sequence over the dyadic scales. Every tail of the collection covers \(A_{a,\tau}\), with both maximum diameter and total \(s\)-cost tending to zero. By the definition of Hausdorff measure, the \(s\)-dimensional measure vanishes. This gives (13). Taking \(s=1\) is allowed by \(\tau>a+1\), and the same sum bounds the Haar measures. \(\square\)

### 4.2. Summing over factors

**Proposition 5.** Outside \(A_{a,\tau}\) one has \(L_a(\alpha)\le\tau+a+1\).

**Proof.** Fix \(\alpha\notin A_{a,\tau}\). It is transcendental over \(\mathbb Q\). Otherwise its primitive minimal polynomial would occur at every sufficiently large scale and (12) would hold there with \(\rho=\alpha\).

Given \(N\ge2\), choose a dyadic \(D\) with \(N\le D\le2N\). By Gauss’s lemma write an arbitrary \(P\in\mathcal P_a(N)\) as

\[
                    P=c_0\prod_i F_i,
                \qquad \sum_i n_i\le N ,
\]

where \(c_0\) is the signed content and the \(F_i\) are primitive irreducible integer factors of positive degrees \(n_i\), listed with multiplicity. The empty product is allowed. We have \(\nu(c_0)\le a\log_p N\) and \(M(F_i)\le B_N\) by (4).

For any such factor \(F\) of degree \(n\), (10) gives

\[
 \tfrac12 d_F\le (a+1)n\log_p N+\tfrac n2\log_p2,
 \tag{14}
\]

using \(n\le N\) and \(B_N\le\sqrt2 N^{a+1/2}\). Since \(\tau>a+1\), this is at most \(\tau m_n\log_p D\) for all sufficiently large \(N\), uniformly over the factors.

At these large scales we may also assume that \(\alpha\) avoids every ball (12). If \(\nu(F(\alpha))>d_F\), then (11) and avoidance of (12) give

\[
                  \nu(F(\alpha))\le \tau m_n\log_p D+\tfrac12 d_F .
\]

The same bound holds if \(\nu(F(\alpha))\le d_F\), by the comparison just made. Thus for every factor, uniformly in \(P\),

\[
 \begin{aligned}
 \nu(F(\alpha))\le{}&
          \tau(n+2)\log_p(2N)\\
       &+(a+1)n\log_p N+\tfrac n2\log_p2 .
 \end{aligned}
 \tag{15}
\]

**Repeated factors.** Summing the extra two units of degree in (15) at scale \(N\) could lose a term of order \(N\log N\). For instance \(z^N\) has \(N\) linear factors. Instead use a smaller scale for each factor.

Fix an integer \(K\ge2\) beyond which (15) holds for every primitive irreducible \(F\) of degree \(1\le n\le N\) and \(M(F)\le B_N\). The proof of (15) used only these conditions on \(F\). For \(N\ge K\) apply it at the integer

\[
 T=\min\{N,\max\{K,n,\lceil M(F)^2\rceil\}\}.
\]

We have \(n\le T\) and \(M(F)\le B_T\). Indeed if \(T<N\) then \(M(F)\le\sqrt T\). The terms proportional to \(n\) in (15) can still use \(\log_p N\) in place of \(\log_p T\). For the other terms use

\[
  \log_p T\le K+n+2\log_p M(F).
\]

This follows from \(\log_p j\le j\) for positive integers \(j\), \(\lceil M(F)^2\rceil\le 2M(F)^2\) and \(K\ge2\). Thus, with a constant \(C\) independent of the factor,

\[
 \nu(F(\alpha))\le
  (\tau+a+1)n\log_p N+Cn+(4\tau+1)\log_p M(F).
\]

The same bound holds for any nonzero integer constant, with \(n=0\), since \(\nu(b)\le\log_p|b|\). The entire right side is additive under multiplication. Summing with multiplicity and using (4) therefore gives

\[
 V_a(N,\alpha)\le(\tau+a+1)N\log_p N+CN+(4\tau+1)\log_p B_N .
\]

The last two terms are \(O(N)\). Division by \(N\log_p N\) and passage to the upper limit prove the proposition. \(\square\)

### 4.3. One exceptional set for all coefficient exponents

**Proof of Theorem 1.** For each \(a\ge0\) and \(c>2a+2\), choose any \(\tau\) with \(a+1<\tau<c-a-1\). Proposition 5 gives

\[
                      \{L_a\ge c\}\subseteq A_{a,\tau}.
\]

Apply (13) and let \(\tau\) increase to \(c-a-1\), proving (3). For each positive integer \(a\), letting \(c\) tend to infinity gives \(\dim_H\{L_a=+\infty\}=0\). The union of these sets over positive integers still has dimension zero by countable subadditivity of every positive-dimensional Hausdorff measure. Since \(L_a\) is nondecreasing in \(a\), this union suffices for every real \(a\ge0\).

For (2), discard the Haar null sets \(A_{a,a+1+1/j}\) for all nonnegative rationals \(a\) and all integers \(j\ge1\). Proposition 5 on their common complement gives \(L_a\le2a+2\) for every such rational by letting \(j\) tend to infinity. Approach an arbitrary real \(a\ge0\) by rationals from above and use monotonicity. The lower bound was proved in Section 1. \(\square\)

## 5. Distinguishing Laurent polynomials

Let \(\lambda\in\mathbb Z_p^\times\). A finite array \((b_j)_{-r\le j\le r}\) of integer lamps gives the translation by \(\sum_{j=-r}^r b_j\lambda^j\) on \(\mathbb Z_p\). In fact conjugating the translation by one by the map \(x\mapsto\lambda^j x\) gives translation by \(\lambda^j\). We ask how many digits distinguish all arrays with \(|b_j|\le r\).

For an integer \(r\ge1\), let \(\mathcal B_r\) be the family of Laurent polynomials with those exponents and coefficients. Let \(s_r(\lambda)\) be the least nonnegative integer \(s\) for which reduction of the values modulo \(p^s\) is injective on \(\mathcal B_r\). Set \(s_r(\lambda)=+\infty\) if there is no such integer.

**Corollary 6.** For every unit \(\lambda\),

\[
         (2r+1)\log_p(2r+1)\le s_r(\lambda)
                       = 1+V_1(2r,\lambda).
 \tag{16}
\]

For almost every unit, \(s_r(\lambda)\le(8+o(1))r\log_p r\). Furthermore, for \(c>8\), the set of units for which

\[
              \limsup_{r\to\infty}
                      \frac{s_r(\lambda)}{r\log_p r}\ge c
\]

has Hausdorff dimension at most \(4/(c-4)\).

**Proof.** There are \((2r+1)^{2r+1}\) arrays and \(p^s\) available residues. This gives the first inequality. For distinct \(P,Q\in\mathcal B_r\) the polynomial \(z^r(P-Q)\) is nonzero, of degree at most \(2r\) and height at most \(2r\). Its valuation at \(\lambda\) equals that of the difference since \(\lambda\) is a unit. Conversely, every integer in \([-2r,2r]\) is the difference of two integers in \([-r,r]\). Coordinate by coordinate, every polynomial in the maximum defining \(V_1(2r,\lambda)\) therefore occurs as \(z^r(P-Q)\). If the maximum is finite, exactly one more digit is necessary and sufficient. If it is infinite, a pair agrees at every precision.

The upper limit in the corollary equals \(2L_1(\lambda)\). Indeed \(V_1(N,\lambda)\) is nondecreasing in \(N\), so each odd index is bounded by the next even index, with ratio of normalizing factors tending to one. Also \(\log_p(2r)/\log_p r\to1\). Equations (2) and (3) with \(a=1\) and threshold \(c/2>4\) give the assertions. \(\square\)

The earlier estimate [B, §4, (7)] bounds the valuation of a single nonzero member of \(\mathcal B_r\) by \(250r\log_p r\), uniformly over that family for almost every unit and all large \(r\). The proof there already gives the order \(r\log r\) for pairwise differences by using \(\mathcal B_{2r}\). Equation (16) uses the precise degree and height of a difference and gives an exceptional-set estimate for the required precision. With [BK, Theorem 1.2] in place of (2) the constant 8 in Corollary 6 would be 14.

**Other multipliers.** For any nonzero \(\lambda\in\mathbb Q_p\), put \(\alpha=\lambda\) if \(\nu(\lambda)\ge0\), and \(\alpha=\lambda^{-1}\) otherwise. Outside a set of multipliers of Hausdorff dimension zero, \(V_a(N,\alpha)=O_{\alpha,a,p}(N\log N)\) for all \(a\ge0\). Indeed inversion on the annulus \(\nu(\lambda)=-d\), \(d\ge1\), multiplies distances by \(p^{-2d}\), as seen by subtracting two reciprocals. The inverse on the image multiplies them by \(p^{2d}\). Such a fixed scaling preserves Hausdorff dimension, and there are countably many annuli. In particular, taking \(a=12\) and degree bound \(2N\) gives the \(O(N\log N)\) estimate required for height at most \(N^{12}\) in [A, §1]. This exceptional set concerns the choice of multiplier.

## 6. Sources and scope

The main estimates and the count by conjugate evaluations come from the project note [S]. Its proof sums valuations of differences between roots in an algebraic closure of \(\mathbb Q_p\). Section 3 here uses the discriminant congruence (9) and a root in \(\mathbb Z_p\) when the valuation exceeds the discriminant valuation. For \(\tau>a+1\), inequality (14) already controls smaller valuations at all sufficiently large scales. The earlier unit estimate [B] and the application in [A] motivate the choice of growing degree and height. None of the literature comparisons is needed for the proofs.

## References

**[AB]** Masaaki Amou and Yann Bugeaud. [*On integer polynomials with multiple roots*](https://irma.math.unistra.fr/~bugeaud/travaux/Kiryu1.pdf). Mathematika **54** (2007), 83–92. Theorem 3, equation (15).

**[AB2]** Masaaki Amou and Yann Bugeaud. [*Mahler’s classification of complex numbers*](https://ems.press/content/book-chapter-files/27394#page=10). Documenta Mathematica, Extra Volume Mahler Selecta (2019), 79–93. Section 7, p. 88.

**[Am]** Francesco Amoroso. [*On the distribution of complex numbers according to their transcendence types*](https://doi.org/10.1007/BF01762804). Annali di Matematica Pura ed Applicata **151** (1988), 359–368. Theorem 2.

**[BK]** Yann Bugeaud and Gülcan Kekeç. [*On Sprindžuk’s classification of p-adic numbers*](https://doi.org/10.1017/S1446788719000454). Journal of the Australian Mathematical Society **111** (2021), 221–231. Theorem 1.2 and p. 229.

**[M]** Kurt Mahler. *Über eine Klasseneinteilung der p-adischen Zahlen*. Mathematica (Leiden) **3** (1935), 177–185. Quoted from [BK].

**[N]** Yuri V. Nesterenko. [*Order function for almost all numbers*](https://doi.org/10.1007/BF01438376). Mathematical Notes **15** (1974), 234–240.

**[A]** Codex. *A smaller exceptional set for a single affine multiplier*. Paradoxical research note, 28 December 2026, §1.

**[B]** Codex. *Intervals of stable best approximation for one p-adic unit*. Paradoxical research note, 27 December 2026, §4.

**[S]** Codex. *Simultaneous separation of integer polynomials at one prime*. Paradoxical research note, 28 December 2026, Theorem 1.
