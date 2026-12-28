# From the paper to the Lean proofs

The Lean statement of [Theorem 1.1](PrimeFactors/Paper.lean) assumes that $d\ge 2$, that $F\in\mathbb Z[x]$ has degree $d$, and that $F$ is irreducible over $\mathbb Q$. Its proof uses the [pointwise Bombieri–Weil bound](BombieriWeil.md) in §3 and the [Ford–Qian estimate with exponential error](FordQian.md) in §4. Both estimates are proved in Lean.

We use the following [notation for the constants](PrimeFactors/Constants.lean).

$$
S=d^2+d+2,\qquad w=d(d-1)+2,\qquad
\delta=\frac{1}{80S4^w},\qquad \tau=(d-1)\varepsilon_d.
$$

Declaration names below omit the common namespace prefix `PrimeFactors.`.

## The numbered results

### Theorem 1.1

[`theorem11`](PrimeFactors/Paper.lean) gives the explicit exponent $\varepsilon_d$ and the lower bound $6\tau X$ for the count of integers $n$ with $X<n\le 2X$ and $P^+(F(n))>n^{1+\varepsilon_d}$. For real $X\ge 0$, [`mem_window`](PrimeFactors/Density.lean) identifies the integers in $(X,2X]$ with the natural numbers in $(\lfloor X\rfloor,\lfloor 2X\rfloor]$. The estimate [`polynomial_growth`](PrimeFactors/Growth.lean) rules out $F(n)=0$ throughout this interval for all sufficiently large $X$.

### Proposition 2.1

Applying [`proposition21_from_roots`](PrimeFactors/PointwiseProof.lean) to `root_estimate_of_fq (ford_qian hirr)` gives the [limit](PrimeFactors/Main.lean) of the total number of [admissible pairs](PrimeFactors/Ranges.lean) $(p,Q)$, summed over $X<n\le 2X$ and divided by $X$. The limit is

$$
\frac{1}{w!}\left(\log\frac{1+2\delta}{1+\delta}\right)^{w+1}.
$$

The distinct prime factors of $Q$ form an unordered set.

### Lemma 2.2

[`lemma22_pointwise`](PrimeFactors/Original.lean) proves [`Lemma22`](PrimeFactors/Scales.lean). For $1\le h\le B^{4S\delta}$, the exponential sum is $\ll_F B^{d-4S\delta}Y$. The [geometric grid](PrimeFactors/Partition.lean) starts at 1, has common ratio $1+1/\log X$, and is clipped to the admissible ranges. The formalization considers [rectangles containing sample points](PrimeFactors/Boxes.lean). Empty rectangles contribute zero.

### Lemma 3.1

[`short_parametrization_of_irreducible`](PrimeFactors/Parametrization.lean) constructs a short vector independently of $Q$. For a root $r$ of $F$ modulo $p$ and leading coefficient $a$, it gives

$$
m_u(t)=jp,\qquad g(u)=D\theta,\qquad
g(-t)\equiv Dar\pmod p,\qquad
D+\lvert g(-t)\rvert\ll_F B^{\binom d2}.
$$

[`shortRow`](PrimeFactors/RowChoice.lean) adjusts the sign when $a$ is negative.

### Lemma 3.2

[`concrete_boxes` and `prime_support`](PrimeFactors/Construct.lean) construct the [weights and assignment to rows](PrimeFactors/Rows.lean) and show that a nonzero weight forces $m_u(t)/j$ to be prime. [`lemma32_pointwise`](PrimeFactors/Original.lean) separates the sum with error $O_F(B^{d-0.48}Y)$.

### Lemma 3.3

[`lemma33`](PrimeFactors/Original.lean) bounds the absolute value of the complete sum for every admissible choice of shifts by

$$
\bigl(2(d-1)2^k-2\bigr)\sqrt\ell+1+d\,2^k.
$$

[`SplitFactor`](PrimeFactors/Rational.lean) specifies the algebraic conditions on a local factor. [`row_bounds_eventually`](PrimeFactors/RowBounds.lean) verifies them for the factors that arise in the proof.

### Lemma 3.4

[`lemma34`](PrimeFactors/Original.lean) gives the bound $\ll_d B^{1-16S\delta}$ for correlation sums satisfying [`RationalData`](PrimeFactors/Assembly.lean). [`rationalData_rowV`](PrimeFactors/CRTFactors.lean) verifies this condition using the local factors of two distinct moduli. The [iterated differencing argument](PrimeFactors/Iteration.lean) and [calculation of the exponent](PrimeFactors/Decay.lean) use $H=\lfloor B^{1/10}\rfloor$.

## Details of the formalization in §3

- **Separation of phases.** After the [phase decomposition](PrimeFactors/PhaseSplit.lean), [`sharp_phase_error` and `kept_phase_rows`](PrimeFactors/PhaseSharp.lean) bound the total phase error over the retained terms by $O_F(B^{-1/4}Y)$. [`lemma32_pointwise`](PrimeFactors/Original.lean) adds the number of discarded terms to this bound.
- **Complete sums.** The [factorization of the norm](PrimeFactors/NormSplit.lean) uses the determinant of the multiplication matrix. After [shifting poles](PrimeFactors/Poles.lean) and [reducing partial fractions to the prime field](PrimeFactors/WeilReduction.lean), the proof applies [`bombieri_weil`](PrimeFactors/BombieriWeil.lean) to $A/B$ over $\mathbb F_\ell$. Here $A$ and $B$ are coprime, $B$ is monic and squarefree, $\deg A<\deg B$, and $2\le\deg B<\ell$. The [single-pole case](PrimeFactors/SinglePole.lean) is evaluated separately. The proof does not assume the [more general statement in the cited reference](PrimeFactors/CitedBound.lean).
- **Correlations.** Even when the factors at primes common to both moduli are kept separate, at most $2w-1$ differencing steps are needed. The [sum over residue classes](PrimeFactors/Correlation.lean) is bounded by Cauchy–Schwarz using the total number of elements and the number of classes. A [separate proof by averaging](PrimeFactors/Unconditional.lean) also yields Lemma 2.2.

## Error terms in §4

### Interval discrepancy

[`erdos_turan`](PrimeFactors/ErdosTuran.lean) applies to rational sample points on a common grid and to [intervals](PrimeFactors/Intervals.lean) of the form $(a,b]$. [`sharp_fixed` and `sharp_discrepancy`](PrimeFactors/ETRectangles.lean) give an error of $O_F(X^{1-6\delta}\log X)$ per rectangle and $O_F(X^{1-6\delta}\log^5 X)$ after summation. The [combined estimate](PrimeFactors/Rectangles.lean) also includes a relative error of $O_F(1/\log X)$ in the main term.

### Repeated prime factors in the expanded sum

[`duplicate_error`](PrimeFactors/Duplicates.lean) gives the same factor $\binom w2$ as in the paper. For sufficiently large $X$, `prime_duplicate_bound_of_band` bounds the error by $d\binom w2 X^{-(1+\delta)/S}$. Removing the repeated primes and accounting for the $w!$ orderings of each set of distinct primes gives the factor $1/w!$ in `localMass_limit_from_duplicates`.

### Root counts modulo primes

[`ford_qian_explicit`](PrimeFactors/FordQianProof.lean) proves the estimate labeled `eq:fq` in the paper, including the constant term and the exponential error. [`root_estimate_of_fq`](PrimeFactors/FordQian.lean) supplies the limit needed for the two prime ranges in Proposition 2.1.

### Logarithmic contribution of small primes

[`weighted_of_fq`](PrimeFactors/FordQian.lean) gives an $O_F(1)$ error in the logarithmically weighted sum. [`rho_prime_power_bounded`](PrimeFactors/RootCounts.lean) bounds the number of roots uniformly over prime powers. Combining these estimates, [`small_sharp`](PrimeFactors/SmallSharp.lean) gives

$$
\sum_{X<n\le 2X}L(n)=X\log X+O_{F,C}(X).
$$

### The final constant

[`indicator_count`](PrimeFactors/Indicator.lean) counts the integers admitting at least one admissible pair (the set $\mathcal A$) and those satisfying the large prime factor condition (the set $\mathcal B$). [`indicator_sharp`](PrimeFactors/IndicatorSharp.lean) and [`seven_lower_of_means`](PrimeFactors/PointwiseProof.lean) combine the estimates

$$
\lvert\mathcal B\rvert\ge\lvert\mathcal A\rvert-\tau X-O_F(X/\log X),
\qquad \frac{\lvert\mathcal A\rvert}{X}\ge8\tau+o_F(1).
$$

This gives a lower bound for $\lvert\mathcal B\rvert/X$ that tends to $7\tau$. [`paper_from_ford_qian`](PrimeFactors/FQPath.lean) deduces the bound $6\tau$ for all sufficiently large $X$.

## Proof of the exponential error estimate used in §4

Equation `eq:fq` in the paper uses the following estimate from [Ford–Qian, Lemma 2.1](https://ford126.web.illinois.edu/wwwpapers/HFxyz.pdf#page=4).

$$
\sum_{p\le y}\frac{\rho_F(p)}p
=\log\log y+b_F+O_F\!\left(\exp(-c_F'\sqrt{\log y})\right),
\qquad b_F\in\mathbb R,\quad c_F'>0.
$$

1. [`idealA_landau`](PrimeFactors/Landau.lean) bounds the error in counting ideals. [`ideal_continuation`](PrimeFactors/IdealContinuation.lean) uses this bound to extend the regularized Dedekind zeta function $(s-1)\zeta_K(s)$ holomorphically across the line $\Re s=1$.
2. [`ideal_ZF`](PrimeFactors/IdealZF.lean) and [`zero_free`](PrimeFactors/ZF.lean) give a zero-free region and a bound for the logarithmic derivative. Applying [`Perron.quantitative_pnt`](PrimeFactors/Perron.lean) yields [`prime_ideal_theorem`](PrimeFactors/FordQianProof.lean).
3. [`idealMangoldt_to_fq`](PrimeFactors/IdealMangoldt.lean) handles the finitely many exceptional primes and applies [partial summation](PrimeFactors/PowerToFQ.lean). [`ford_qian`](PrimeFactors/FordQianProof.lean) proves [`FordQian F`](PrimeFactors/FordQian.lean), the Lean statement of the displayed estimate.
4. The proof term for [`theorem11`](PrimeFactors/Paper.lean) is `theorem11_from_ford_qian hd hdeg hirr (ford_qian hirr)`. The last argument discharges the hypothesis of the intermediate theorem, so the final theorem requires no additional assumption.

The [detailed proof](FordQian.md) explains the error bounds and the choice of parameters.

## Appendix. An alternative proof of the prime sum estimates

Lean also checks a separate proof, `theorem11_elementary`. It obtains an error of $O_F(1/\log y)$ in the unweighted sum by the following argument.

1. [`exists_degreeOne`](PrimeFactors/KummerRoots.lean) gives a number field $K$ in which, for all but finitely many primes $p$, $\rho_F(p)$ equals the number of prime ideals above $p$ of residue degree one.
2. Write $r=[K:\mathbb Q]$. In an integral basis, let each coordinate range from $0$ to $T-1$ and translate the resulting box. [`norm_cube`](PrimeFactors/Cube.lean) ensures that $T^r\le \lvert N(x)\rvert \le C T^r$ throughout the translated box. For a nonzero ideal $J$ of norm $n\le CT^r$, the proportion of points lying in $J$ is $1/n+O_K(T^{-1}n^{1/r-1})$. The [error estimate](PrimeFactors/CubeError.lean) follows by choosing [small residue class representatives](PrimeFactors/CubeRep.lean) and comparing [lattice point counts inside and outside the box](PrimeFactors/CubeBase.lean).
3. [`cube_convolution`](PrimeFactors/CubeConvolution.lean) uses the factorization of principal ideals to express the mean logarithm of the absolute norm as a sum over prime ideal powers. [`cube_prime_error`](PrimeFactors/CubePrime.lean) and [`cube_prime_total`](PrimeFactors/CubeTotal.lean) control higher powers and terms of residue degree at least two. [`cube_prime_sum`](PrimeFactors/CubeSum.lean) bounds the sum of the errors for the first powers of prime ideals of residue degree one.
4. [`degreePrimeSum_bounded`](PrimeFactors/MertensSharp.lean) extends the estimates at $T=2^k$ to all sufficiently large real cutoffs. Absorbing the finite contribution of the exceptional primes gives $\sum_{p\le y}\rho_F(p)\log(p)/p=\log y+O_F(1)$. [Partial summation in the reverse direction](PrimeFactors/ReverseSum.lean) yields the constant term and error bound for the unweighted sum.

The [dependency checks](Audit.lean) verify which declarations each proof uses and which alternatives it excludes. They cover the main proof, the intermediate theorem, the proof in this appendix, and the [proof by averaging](Averaging.md).
