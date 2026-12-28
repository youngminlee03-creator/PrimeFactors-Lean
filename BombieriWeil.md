# The Bombieri–Weil bound for Lemma 3.3

The Lean statement is [`PolynomialFractionWeil`](PrimeFactors/WeilReduction.lean). Its proof is [`bombieri_weil`](PrimeFactors/BombieriWeil.lean). Throughout this note, we omit the common namespace prefix `PrimeFactors.` from declaration names.

Let $p$ be prime, let $\psi$ be a nontrivial additive character of $\mathbb F_p$, and let $A,B\in\mathbb F_p[T]$ be coprime. Suppose that $B$ is monic and squarefree, $\deg A<s=\deg B$, and $2\le s<p$. Then

$$
\left|\sum_{\substack{x\in\mathbb F_p\\B(x)\ne0}}
\psi\left(\frac{A(x)}{B(x)}\right)\right|
\le (2s-2)\sqrt p+1.
$$

The denominator need not split over the prime field. The theorem `simplePoleWeil` gives the corresponding bound for the partial fractions in the paper and includes the case of a single pole. The proof does not assume the [more general result cited in the paper](PrimeFactors/CitedBound.lean).

## 1. Exponential sums over extension fields

Write $f=A/B$ and let $K$ be an algebraic closure of $\mathbb F_p$. Extend $\psi$ to an additive character $\chi$ of $K$ by composing it with an $\mathbb F_p$-linear projection $K\to\mathbb F_p$ that sends $1$ to $1$. Set $w(x)=\chi(f(x))$ at regular points and $w(x)=0$ at poles. Define

$$
a_m=\sum_{\substack{M\in\mathbb F_p[T]\ \mathrm{monic}\\ \deg M=m}}
\ \prod_{M(x)=0}w(x),\qquad
S_n=\sum_{x^{p^n}=x}\ \prod_{i=0}^{n-1}w(x^{p^i})\quad(n\ge1).
$$

The first product counts roots with multiplicity. At a regular point, the second product equals $\psi(\operatorname{Tr}_{\mathbb F_{p^n}/\mathbb F_p} f(x))$. Thus $S_1$ is the sum we wish to bound.

Mark one root of $M$, counting multiplicity, and count how many times its minimal polynomial divides $M$. The resulting recurrence is

$$
a_0=1,\qquad n a_n=\sum_{j=1}^n a_{n-j}S_j.
$$

A root $x$ has Frobenius orbit length dividing $j$ precisely when $x^{p^j}=x$. The finite-sum identity is [`bw_recurrence`](PrimeFactors/BWEuler.lean). The [basic definitions](PrimeFactors/BWBase.lean) and the [connection to the prime field](PrimeFactors/BWBridge.lean) include `bw_extend`, `bw_initial`, and `bw_sum_one`.

## 2. The degree bound and the root at 1

If $M$ and $B$ have a common root, the weight of $M$ is zero. Otherwise, partial fractions and the logarithmic derivative of $M$ give the weight

$$
\chi\left(-\sum_{B(\beta)=0}
\frac{A(\beta)}{B'(\beta)}
\frac{M'(\beta)}{M(\beta)}\right).
$$

Choose $H$ such that $AH\equiv s^{-1}\pmod{B}$ and apply the transformation

$$
M\longmapsto M-B\big((MH)\bmod B\big).
$$

Each of the $s$ poles adds $s^{-1}$ to the argument of $\chi$, so this transformation multiplies the weight by $\chi(1)\ne1$. A polynomial sharing a root with $B$ retains weight zero.

The transformation is invertible and permutes the monic polynomials of each degree $m\ge2s$. For degrees below $2s$, divide each nonzero polynomial by its leading coefficient to obtain a monic representative. Scaling preserves the weight, so the sum over all monic polynomials of degree below $2s$ also vanishes. Hence

$$
a_m=0\quad(m\ge2s),\qquad
P(U)=\sum_{m=0}^{2s-1}a_m U^m,\qquad P(1)=0.
$$

Lean verifies the [logarithmic derivative formula](PrimeFactors/BWLog.lean), the [permutation of polynomials](PrimeFactors/BWTwist.lean), and the [vanishing of coefficients](PrimeFactors/BWTerminate.lean).

## 3. A uniform bound over extension fields by Stepanov’s method

Put $q=p^{n+1}$ and $R=p^n$. For $c\in\mathbb F_p$, let $N_c$ count the regular points $x\in\mathbb F_q$ with $\operatorname{Tr} f(x)=c$, where the trace is to $\mathbb F_p$. We first prove

$$
N_c\le R+C_{p,s}\sqrt q.
$$

The constant may depend on $p$ and $s$. The key is uniformity in the extension degree.

Set $D=B^R$ and write $\sum_{i=0}^n f^{p^i}-c=N/D$. At a simple root $\alpha$ of $B$, the polynomial $D$ vanishes to order $R$ and $N(\alpha)\ne0$. Form a linear combination of the polynomials

$$
(T-\alpha)^i (T-\alpha)^{qj} N^{p-1-k}D^k,
\qquad 0\le i<R,\quad 0\le j<V,\quad 0\le k<p.
$$

Their orders of vanishing at $\alpha$ are $i+R(k+pj)$, all distinct. Thus only the trivial linear combination vanishes identically. See [BWOrder.lean](PrimeFactors/BWOrder.lean).

At each regular point $x\in\mathbb F_q$, work modulo $(T-x)^M$. For $M\le q$ we have $(T-\alpha)^q\equiv x-\alpha^q$. Put $E=B^M$ and define $L$ by

$$
L/E=\sum_{\substack{0\le i\le n\\p^i<M}} f^{p^i}.
$$

Every term with $p^i\ge M$ is congruent to its value at $x$. Consequently, at points of trace $c$, we have $N/D\equiv L(T)/E(T)-L(x)/E(x)$. Clear the common denominator, substitute $T+Z$ for $x$, and require the coefficients of $Z^0,\ldots,Z^{M-1}$ to vanish identically in $T$. There are $RVp$ unknowns and at most $M(R+V+2pMs+1)$ linear conditions. If there are fewer conditions than unknowns, a nonzero solution exists.

Combining the [local congruences](PrimeFactors/BWTrace.lean), the [dimension count](PrimeFactors/BWDimension.lean), the [auxiliary polynomial construction](PrimeFactors/BWAux.lean), and the [divisibility argument](PrimeFactors/BWTransfer.lean) gives a nonzero polynomial vanishing to order at least $M$ at each of the $N_c$ points. Its degree gives

$$
M N_c\le R+qV+pRs.
$$

Let $t=\lfloor\sqrt{R/(4+2p^2s)}\rfloor$. If $t>0$, take $V=t+1$ and $M=pt$. If $t=0$, use $N_c\le q$. The [choice of parameters](PrimeFactors/BWParameters.lean) and the theorems [`BW.step_fibre` and `BW.trace_bound`](PrimeFactors/BWStepanov.lean) complete the bound for $N_c$.

We have $\sum_c N_c\ge q-s$ and $\sum_c\psi(c)=0$. Subtracting $N_c$ from its uniform upper bound gives a nonnegative difference for each $c$. Summing these differences bounds the absolute value of the character sum, yielding

$$
|S_m|\le C'_{p,s}\sqrt{p^m}\qquad(m\ge1).
$$

This is [`bw_growth`](PrimeFactors/BWDistribution.lean).

## 4. Recovering the exact constant over the prime field

The recurrence in Section 1 gives the coefficient identity $P'(U)=P(U)\sum_{m\ge1}S_m U^{m-1}$. The series on the right converges absolutely for $|U|<1/\sqrt p$. Suppose $u$ were a root of $P$ of multiplicity $r$ inside this disk. Cancel $(U-u)^{r-1}$ from both sides before evaluating at $u$. The left side is nonzero and the right side vanishes, a contradiction. This cancellation handles repeated roots as well.

Since $P(0)=1$, the coefficient $a_1$ is the negative sum of the reciprocals of the roots of $P$, counted with multiplicity. The degree is at most $2s-1$, and one root is $1$. The reciprocal of every remaining root has absolute value at most $\sqrt p$. Therefore $|S_1|=|a_1|\le 1+(2s-2)\sqrt p$. See [PowerBound.lean](PrimeFactors/PowerBound.lean).

## 5. The complete sum in Lemma 3.3

The arguments for [shifting poles](PrimeFactors/Poles.lean) and [differencing the local sum](PrimeFactors/Weil.lean) show that after $k$ differences at least one pole remains and there are at most $(d-1)2^k$ poles. [WeilReduction.lean](PrimeFactors/WeilReduction.lean) expresses the Frobenius-compatible partial fractions as a reduced fraction over the prime field. For a single pole, [SinglePole.lean](PrimeFactors/SinglePole.lean) uses inversion to show that the sum has absolute value $1$.

At most $d\,2^k$ exceptional points are omitted from the original sum. Adding their contribution gives the upper bound from [Lemma 3.3](PrimeFactors/Original.lean)

$$
\big(2(d-1)2^k-2\big)\sqrt\ell+1+d\,2^k.
$$

The proof of `lemma34` uses this result directly.
