# A Lean proof of the Ford–Qian estimate with exponential error

Section 4 of the paper cites [Ford and Qian, *The distribution of divisors of polynomials*, Lemma 2.1](https://ford126.web.illinois.edu/wwwpapers/HFxyz.pdf#page=4). The formalization proves the estimate as stated in equation `eq:fq` of the paper. The additive constant $b_F$ is real, and both the decay rate and the coefficient in the error bound are positive.

## Statement

Fix $F\in\mathbb Z[X]$ irreducible over $\mathbb Q$. Let $\rho_F(p)$ count the integers $r$ with $0\le r<p$ and $p\mid F(r)$. There exist $b\in\mathbb R$, $c,D>0$, and $y_0\in\mathbb R$ such that for every real $y\ge y_0$,

$$
\left|\sum_{p\le y}\frac{\rho_F(p)}p-\log\log y-b\right|
\le D\exp(-c\sqrt{\log y}).
$$

The sum runs over primes. [`ford_qian_explicit`](PrimeFactors/FordQianProof.lean) spells out the prime cutoff and the inequality. In the same file, `ford_qian` proves the equivalent statement [`FordQian F`](PrimeFactors/FordQian.lean) used in Section 4.

The proof of [Theorem 1.1](PrimeFactors/Paper.lean) ends with `theorem11_from_ford_qian hd hdeg hirr (ford_qian hirr)`. The last argument supplies the proof of the estimate. The following sections trace the steps leading to that argument. We omit the namespace prefix `PrimeFactors.` from the names of project declarations.

## 1. From lattice points to the Dedekind zeta function

Let $K$ be a number field of degree $r$, and let $A_K(x)$ count the nonzero integral ideals of norm at most $x$. For $x\ge1$, [`idealA_landau`](PrimeFactors/Landau.lean) gives

$$
A_K(x)=\kappa_K x+O_K(x^{1-1/r}),
$$

where $\kappa_K$ is the positive constant `dedekindZeta_residue K` in mathlib.

- For [each ideal class](PrimeFactors/LandauClass.lean), multiplication by a representative of the inverse class reduces the count to one of principal ideals. A fundamental domain for the action of the unit group and the order of its torsion subgroup account for multiplicities.
- The [boundary parametrization](PrimeFactors/LandauChart.lean) uses radii, signs at the real places, and arguments at the complex places. The [grid construction](PrimeFactors/LandauGrid.lean) and [`Landau.cover_region`](PrimeFactors/LandauCover.lean) show that after dilation by $R$, the boundary can be covered by $O_K(R^{r-1})$ balls of fixed radius.
- The union of [translates of a fundamental domain](PrimeFactors/LandauCells.lean) differs from the region only near its boundary. [`lattice_bound`](PrimeFactors/LandauLattice.lean) converts this observation into an error bound for the lattice point count. After summing over the ideal classes, the [limit of the normalized count](PrimeFactors/IdealCount.lean) determines the leading coefficient.

Write $E_K(x)=A_K(x)-\kappa_K x$. For $\Re s>1$ we have

$$
H(s)=(s-1)\zeta_K(s)=s\left(\kappa_K+(s-1)
\int_1^\infty E_K(x)x^{-s-1}\,dx\right).
$$

Using the Mellin transform of the error term, [`ideal_continuation`](PrimeFactors/IdealContinuation.lean) extends $H$ holomorphically to $\Re s>1-a$ for some $a>0$ depending on $K$. The extension satisfies $H(1)=\kappa_K\ne0$ and has at most polynomial growth in the strip needed below.

## 2. Prime ideals and the logarithmic derivative

Write $\Lambda_K(n)$ for [`idealMangoldt K n`](PrimeFactors/IdealMangoldtBase.lean), the sum of $\log N(\mathfrak p)$ over all pairs consisting of a prime ideal $\mathfrak p$ and an integer $k\ge1$ with $N(\mathfrak p)^k=n$. Applying the [finite convolution identity](PrimeFactors/IdealMangoldtSum.lean) to the [Dirichlet series](PrimeFactors/IdealMangoldtSeries.lean) gives

$$
\zeta_K(s)\sum_{n\ge1}\Lambda_K(n)n^{-s}=-\zeta_K'(s)
\qquad(\Re s>1).
$$

This identity holds before any division by $\zeta_K(s)$. For fixed $t$ and $\sigma>1$, [`ideal_ZF`](PrimeFactors/IdealZF.lean) uses the fact that $\lvert\zeta_K(\sigma)\zeta_K(\sigma+it)\rvert^2$ is nonincreasing in $\sigma$ and tends to $1$ as $\sigma\to\infty$. Thus $\zeta_K$ has no zeros in this half-plane. We can now identify the Dirichlet series with

$$
L(s)=\frac1{s-1}-\frac{H'(s)}{H(s)}.
$$

Since $\Lambda_K(n)\ge0$ and $3+4\cos u+\cos(2u)=2(1+\cos u)^2$, we obtain

$$
3\Re L(\sigma)+4\Re L(\sigma+it)+\Re L(\sigma+2it)\ge0.
$$

This completes the verification of the hypotheses in [`ZFInput`](PrimeFactors/ZFInput.lean).

## 3. A zero-free region

The theorem [`zero_free`](PrimeFactors/ZF.lean) gives constants $b,C>0$ such that for all sufficiently large $T$,

$$
1-\frac b{\log T}\le\Re s\le 2,\quad |\Im s|\le T
\quad\Longrightarrow\quad
H(s)\ne0,\qquad
\left|\frac{H'(s)}{H(s)}\right|\le C(\log T)^2.
$$

In this section and the next, $b$ denotes the width parameter of the zero-free region. We write $b_F$ for the additive constant in the Ford–Qian estimate. All constants may depend on the fixed field $K$.

1. Construct a [holomorphic logarithm](PrimeFactors/ZFRegular.lean) and apply the Schwarz lemma to bound the logarithmic derivative on a disk.
2. If the inner disk contains zeros, [`ZF.extract_zero`](PrimeFactors/ZFLocal.lean) removes one linear factor at a time. Each step preserves the upper bound on the outer boundary and at least doubles the absolute value at the center. The [polynomial growth bound](PrimeFactors/ZFGrowth.lean) and a lower bound at the center control the number of steps.
3. To [apply the positivity inequality](PrimeFactors/ZFPositive.lean), put $w=b_0/\log T$ and suppose there is a zero $\beta+it$ with $\beta\ge1-w$. At $\sigma=1+8w$, the contribution of this zero has magnitude at least $4/(9w)$, exceeding the pole contribution $3/(8w)$. Choosing $b_0$ sufficiently small makes the difference dominate the error. For small $|t|$, use continuity and $H(1)\ne0$. Excluding zeros up to height $2T$ and then narrowing the strip yields the logarithmic derivative bound up to height $T$.

## 4. Exponential decay from Perron's formula

Put $\Psi_1(x)=\sum_{n\le x}\Lambda_K(n)(x-n)$. Combining the [Perron kernel](PrimeFactors/PerronKernel.lean), the [main term](PrimeFactors/PerronMain.lean), and the [interchange of sum and integral](PrimeFactors/PerronSeries.lean) gives the following identity for $x\ge1$ and $s=\sigma+it$ with $\sigma>1$.

$$
\frac{(x-1)^2}{2x}-\frac{\Psi_1(x)}x
=\frac1{2\pi}\int_{-\infty}^\infty
\frac{x^s}{s(s+1)}\frac{H'(s)}{H(s)}\,dt.
$$

The theorem [`Perron.smooth_identity`](PrimeFactors/PerronIntegral.lean) bounds the error by taking absolute values in this identity. The factor $s-1$ in $H$ removes the pole of $\zeta_K$, and the zero-free region ensures that the integrand is holomorphic throughout the rectangle used for the contour shift.

Using estimates for the [right edge](PrimeFactors/PerronRight.lean) and the [other edges and tails of the integral](PrimeFactors/PerronRect.lean), [`Perron.shift`](PrimeFactors/PerronShift.lean) moves the line of integration to $\Re s=1-b/\log T$. For sufficiently large $T$ and $1<\sigma\le 2$, this gives

$$
\left|\Psi_1(x)-\frac{(x-1)^2}2\right|
\ll_K x\left(T^2x^{1-b/\log T}+\frac{x^\sigma}{(\sigma-1)T}\right).
$$

The [choice of parameters](PrimeFactors/PerronParameters.lean) $a=\sqrt{b/10}$, $\sigma=1+1/\log x$, and $T=\exp(2a\sqrt{\log x})$ gives an error of $O_K(x^2\exp(-a\sqrt{\log x}))$. With $h=x\exp(-(a/4)\sqrt{\log x})$, [`Perron.unsmooth_exp`](PrimeFactors/PerronUnsmoothed.lean) takes the backward and forward difference quotients of $\Psi_1$ at $x$. Since $\Lambda_K(n)\ge0$, these quotients bound the sum without the factor $x-n$ from below and above.

Applying [`Perron.quantitative_pnt`](PrimeFactors/Perron.lean) yields [`prime_ideal_theorem`](PrimeFactors/FordQianProof.lean) in the weighted form

$$
\sum_{n\le x}\Lambda_K(n)
=x+O_K\left(x\exp(-c_K\sqrt{\log x})\right),\qquad c_K>0.
$$

The argument requires no numerical computation for any particular field.

## 5. From prime ideals to roots of a polynomial

Let $g_K(p)$ count the prime ideals above $p$ of residue degree one. For $x\ge1$, [`idealMangoldt_degreeOne`](PrimeFactors/IdealMangoldt.lean) gives

$$
\left|\sum_{n\le x}\Lambda_K(n)-\sum_{p\le x}g_K(p)\log p\right|
\le [K:\mathbb Q]\sqrt{x}\log x.
$$

A term with residue degree at least two or prime ideal exponent at least two can occur only for $p\le\sqrt x$.

The proof of [`exists_degreeOne`](PrimeFactors/KummerRoots.lean) takes $K$ to be the field generated by a root of $F$ and proves $\rho_F(p)=g_K(p)$ for all but finitely many primes. Scaling the root by the leading coefficient gives an algebraic integer, so $F$ need not be monic. Absorbing the finite sum over the exceptional primes and the error above, [`idealMangoldt_to_fq`](PrimeFactors/IdealMangoldt.lean) obtains, for some $c>0$,

$$
\theta_F(x):=\sum_{p\le x}\rho_F(p)\log p
=x+O_F\!\left(x\exp(-c\sqrt{\log x})\right).
$$

## 6. Partial summation and the two applications in Section 4

The proof of [`fordQian_of_theta_exp`](PrimeFactors/PowerToFQ.lean) puts $E(y)=\exp(-c\sqrt{\log y})$ and subtracts a boundary term to form the remainder

$$
R(y)=\sum_{p\le y}\frac{\rho_F(p)}p-\log\log y
-\frac{\theta_F(y)-y}{y\log y}.
$$

Estimating differences on intervals of length at most one and adding the estimates gives, for all sufficiently large $y$ and all $z\ge y$,

$$
|R(z)-R(y)|\le D_0\bigl(E(y)-E(z)\bigr).
$$

Thus the closed intervals with centers $R(y)$ and radii $D_0 E(y)$ are nested. The supremum of their left endpoints gives a single real number $b_F$ in every interval. The boundary term is itself $O_F(E(y))$, so restoring it preserves the exponential rate of decay.

The theorem [`ford_qian`](PrimeFactors/FordQianProof.lean) combines these results. Section 4 uses the estimate twice.

1. [`root_estimate_of_fq`](PrimeFactors/FordQian.lean) shows that the error tends to zero. [`proposition21_from_roots`](PrimeFactors/PointwiseProof.lean) then computes the main terms for the two prime ranges.
2. [`weighted_of_fq`](PrimeFactors/FordQian.lean) gives $\sum_{p\le y}\rho_F(p)\log(p)/p=\log y+O_F(1)$. The estimates [`small_sharp`](PrimeFactors/SmallSharp.lean) and [`indicator_sharp`](PrimeFactors/IndicatorSharp.lean) bound the contribution of small primes and the difference between the sizes of the two sets in the counting argument.

Finally, [`paper_from_ford_qian`](PrimeFactors/FQPath.lean) applies `seven_lower_of_means` to these two results to obtain the proportion required in Theorem 1.1. The proof of [`theorem11`](PrimeFactors/Paper.lean) supplies `ford_qian hirr` directly from irreducibility, leaving no separate Ford–Qian hypothesis. The entry `Used in theorem11: PrimeFactors.ford_qian` in the [verification log](verification.txt) confirms this dependency.
