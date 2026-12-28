# Ford–Qian 지수 오차항의 Lean 증명

첨부 원고 §4의 식 `eq:fq`를 검증했다. 출처는 [Ford–Qian, *The distribution of divisors of polynomials*, Lemma 2.1](https://ford126.web.illinois.edu/wwwpapers/HFxyz.pdf#page=4)이다. 첨부 원고의 식에 맞춰 $b_F\in\mathbb R$로 두고 감소율과 오차 상계의 계수에 양수 조건을 부여했다.

## 검증한 명제

$\mathbb Q$ 위에서 기약인 $F\in\mathbb Z[X]$를 고정한다. $\rho_F(p)$는 $0\le r<p$에서 $p\mid F(r)$인 정수 $r$의 개수이다. 어떤 $b\in\mathbb R$, $c,D>0$과 실수 $y_0$가 존재하여 모든 실수 $y\ge y_0$에 대해
$$
\left|\sum_{p\le y}\frac{\rho_F(p)}p-\log\log y-b\right|
\le D\exp(-c\sqrt{\log y})
$$
이다. 합은 소수에 대해서만 취한다. [`ford_qian_explicit`](PrimeFactors/FordQianProof.lean)은 소수의 범위와 이 부등식을 직접 표시한다. 같은 파일의 `ford_qian`은 이 결과를 원고 §4에 쓰이는 [`FordQian F`](PrimeFactors/FordQian.lean)의 형태로 제공한다.

[최종 정리](PrimeFactors/Paper.lean)의 마지막 줄은 `theorem11_from_ford_qian hd hdeg hirr (ford_qian hirr)`이다. 중간 정리의 마지막 인자에 증명한 값을 전달한다. 아래에 필요한 보조정리와 연결 관계를 정리했다. 모든 선언의 공통 접두사는 `PrimeFactors.`이다.

## 1. 격자점에서 데데킨트 제타함수까지

수체 $K$의 차수를 $r$이라 쓰고 $A_K(x)$를 노름이 $x$ 이하인 영이 아닌 정수 아이디얼의 수라 하자. [`idealA_landau`](PrimeFactors/Landau.lean)는 $x\ge1$에서
$$
A_K(x)=\kappa_K x+O_K(x^{1-1/r})
$$
를 증명한다. $\kappa_K$는 mathlib의 양수 상수 `dedekindZeta_residue K`이다.

- [아이디얼류별 계산](PrimeFactors/LandauClass.lean)에서 역류의 대표를 곱해 주아이디얼 문제로 바꾼다. 단위군의 기본영역과 꼬임 부분군의 크기를 이용해 중복도를 처리한다.
- [경계의 매개화](PrimeFactors/LandauChart.lean)에서 반지름, 실수 자리의 부호와 복소수 자리의 편각을 쓴다. [격자에 의한 덮개](PrimeFactors/LandauGrid.lean)와 [`cover_region`](PrimeFactors/LandauCover.lean)은 배율 $R$에서 경계를 고정된 반지름의 공 $O_K(R^{r-1})$개로 덮을 수 있음을 보인다.
- [기본영역의 평행이동](PrimeFactors/LandauCells.lean)으로 얻은 집합과 실제 영역의 차이는 경계 주변에만 있다. [`lattice_bound`](PrimeFactors/LandauLattice.lean)가 이 관찰을 격자점 수의 오차로 변환한다. 모든 아이디얼류를 더한 뒤 기존의 [극한](PrimeFactors/IdealCount.lean)으로 주항의 계수를 정한다.

$E_K(x)=A_K(x)-\kappa_K x$라 하면 $\Re s>1$에서
$$
H(s)=(s-1)\zeta_K(s)=s\left(\kappa_K+(s-1)
\int_1^\infty E_K(x)x^{-s-1}\,dx\right).
$$
[`ideal_continuation`](PrimeFactors/IdealContinuation.lean)은 오차항의 멜린 변환으로 $H$를 $\Re s>1-a$까지 정칙 연장한다. 여기서 $a>0$은 수체에 따라 정한다. $H(1)=\kappa_K\ne0$이며 필요한 띠에서 $H$는 다항식 크기로 제한된다.

## 2. 소아이디얼에 대한 로그 미분

[`idealMangoldt K n`](PrimeFactors/IdealMangoldtBase.lean)은 $N(\mathfrak p)^k=n$인 소아이디얼 $\mathfrak p$와 정수 $k\ge1$에 대해 $\log N(\mathfrak p)$를 더한다. 이를 $\Lambda_K(n)$이라 쓰자. [유한 합성곱](PrimeFactors/IdealMangoldtSum.lean)을 [디리클레 급수](PrimeFactors/IdealMangoldtSeries.lean)에 적용하면
$$
\zeta_K(s)\sum_{n\ge1}\Lambda_K(n)n^{-s}=-\zeta_K'(s)
\qquad(\Re s>1)
$$
가 성립한다. 이 식은 $\zeta_K(s)$로 나누기 전에 증명한다.

[`ideal_ZF`](PrimeFactors/IdealZF.lean)는 $\sigma>1$에서 $\lvert\zeta_K(\sigma)\zeta_K(\sigma+it)\rvert^2$가 $\sigma$에 대해 증가하지 않고 무한대에서 1로 수렴함을 사용한다. 따라서 이 영역에서는 제타함수가 0이 될 수 없다. 이제 급수를
$$
L(s)=\frac1{s-1}-\frac{H'(s)}{H(s)}
$$
와 동일시한다. $\Lambda_K(n)\ge0$과 $3+4\cos u+\cos(2u)=2(1+\cos u)^2$로부터
$$
3\Re L(\sigma)+4\Re L(\sigma+it)+\Re L(\sigma+2it)\ge0
$$
를 얻는다. 이로써 [`ZFInput`](PrimeFactors/ZFInput.lean)에 명시한 모든 조건을 충족한다.

## 3. 영점이 없는 영역

[`zero_free`](PrimeFactors/ZF.lean)는 어떤 $b,C>0$에 대해 충분히 큰 모든 $T$에서
$$
1-\frac b{\log T}\le\Re s\le 2,\quad |\Im s|\le T
\quad\Longrightarrow\quad
H(s)\ne0,\qquad
\left|\frac{H'(s)}{H(s)}\right|\le C(\log T)^2
$$
를 보인다. 여기서 $b$는 이 절에서만 쓰는 영점 배제 상수다. 모든 상수는 고정한 수체에 의존할 수 있다.

1. [해석적 로그](PrimeFactors/ZFRegular.lean)를 구성하고 Schwarz 보조정리를 이용해 원판에서 로그 미분을 제한한다.
2. 안쪽 원판에 영점이 있으면 [`extract_zero`](PrimeFactors/ZFLocal.lean)로 일차인수를 하나씩 제거한다. 각 단계에서 바깥 경계의 상한은 유지되고 중심의 절댓값은 적어도 두 배가 된다. [다항식 성장 상계](PrimeFactors/ZFGrowth.lean)와 중심의 하한이 제거 횟수를 제어한다.
3. [양성 부등식을 적용하는 단계](PrimeFactors/ZFPositive.lean)에서 $w=b_0/\log T$로 두고 가정한 영점 $\beta+it$를 $\sigma=1+8w$에서 조사한다. 영점의 기여 $4/(9w)$가 극의 기여 $3/(8w)$보다 크다. 매우 낮은 높이에서는 $H(1)\ne0$과 연속성을 사용한다. 높이를 두 배까지 다루고 띠의 폭을 줄여 로그 미분의 상계까지 얻는다.

## 4. Perron 적분으로 지수 오차 얻기

$\Psi_1(x)=\sum_{n\le x}\Lambda_K(n)(x-n)$로 두자. [커널](PrimeFactors/PerronKernel.lean), [주항](PrimeFactors/PerronMain.lean), [급수와 적분의 교환](PrimeFactors/PerronSeries.lean)을 함께 사용하면 $x\ge1$, $\sigma>1$에서 다음 등식이 나온다. 여기서 $s=\sigma+it$이다.
$$
\frac{(x-1)^2}{2x}-\frac{\Psi_1(x)}x
=\frac1{2\pi}\int_{-\infty}^\infty
\frac{x^s}{s(s+1)}\frac{H'(s)}{H(s)}\,dt.
$$
[`smooth_identity`](PrimeFactors/PerronIntegral.lean)는 이 등식의 절댓값을 취한 부등식을 제공한다. $H$에서 극을 미리 제거했으므로 이동하는 직사각형 내부의 적분함수는 정칙이다.

[오른쪽 경계](PrimeFactors/PerronRight.lean)와 [직사각형 및 적분 꼬리](PrimeFactors/PerronRect.lean)를 각각 추정한 뒤, [`shift`](PrimeFactors/PerronShift.lean)에서 왼쪽 변을 $\Re s=1-b/\log T$에 둔다. 충분히 큰 $T$, $1<\sigma\le 2$에서
$$
\left|\Psi_1(x)-\frac{(x-1)^2}2\right|
\ll_K x\left(T^2x^{1-b/\log T}+\frac{x^\sigma}{(\sigma-1)T}\right).
$$

[매개변수 선택](PrimeFactors/PerronParameters.lean)에서 $a=\sqrt{b/10}$, $\sigma=1+1/\log x$, $T=\exp(2a\sqrt{\log x})$를 쓴다. 오차는 $O_K(x^2\exp(-a\sqrt{\log x}))$가 된다. [`unsmooth_exp`](PrimeFactors/PerronUnsmoothed.lean)는 $h=x\exp(-(a/4)\sqrt{\log x})$에 대해 $x-h,x,x+h$에서의 유한차분을 취한다. $\Lambda_K(n)$이 음이 아니므로 양쪽 차분으로 $(x-n)$을 제거한 합을 끼울 수 있다.

[`quantitative_pnt`](PrimeFactors/Perron.lean)를 적용해 [`prime_ideal_theorem`](PrimeFactors/FordQianProof.lean)에서
$$
\sum_{n\le x}\Lambda_K(n)
=x+O_K\left(x\exp(-c_K\sqrt{\log x})\right),\qquad c_K>0
$$
를 얻는다. 이 단계는 특정 수체의 수치 계산을 요구하지 않는다.

## 5. 소아이디얼에서 다항식의 근으로

$g_K(p)$를 $p$ 위의 잉여차수 1인 소아이디얼의 수라 하자. [`idealMangoldt_degreeOne`](PrimeFactors/IdealMangoldt.lean)은 $x\ge 1$에서
$$
\left|\sum_{n\le x}\Lambda_K(n)-\sum_{p\le x}g_K(p)\log p\right|
\le [K:\mathbb Q]\sqrt{x}\log x
$$
를 보인다. 잉여차수가 2 이상이거나 소아이디얼의 지수가 2 이상인 항은 $p\le\sqrt x$에서만 나타난다.

[`exists_degreeOne`](PrimeFactors/KummerRoots.lean)은 $F$의 한 근으로 생성된 수체 $K$를 택해 유한 개의 예외 소수를 제외하고 $\rho_F(p)=g_K(p)$임을 증명한다. 이때 최고차항 계수를 이용해 정수적 원소를 만들므로 $F$가 모닉일 필요가 없다. [`idealMangoldt_to_fq`](PrimeFactors/IdealMangoldt.lean)는 예외 소수의 유한합과 위 오차를 흡수해 어떤 $c>0$에 대해
$$
\theta_F(x):=\sum_{p\le x}\rho_F(p)\log p
=x+O_F\!\left(x\exp(-c\sqrt{\log x})\right)
$$
를 얻는다.

## 6. 지수 오차를 유지하는 부분합과 원고 §4

[`fordQian_of_theta_exp`](PrimeFactors/PowerToFQ.lean)는 $E(y)=\exp(-c\sqrt{\log y})$로 두고 경계항을 뺀 나머지
$$
R(y)=\sum_{p\le y}\frac{\rho_F(p)}p-\log\log y
-\frac{\theta_F(y)-y}{y\log y}
$$
를 다룬다. 길이 1 이하인 구간에서 차이를 추정하고 그 결과를 더하면 충분히 큰 $y$와 모든 $z\ge y$에 대해
$$
|R(z)-R(y)|\le D_0\bigl(E(y)-E(z)\bigr)
$$
가 성립한다. 따라서 $R(y)$ 중심의 반지름 $D_0 E(y)$인 닫힌구간들은 서로 포개진다. 왼쪽 끝점들의 상한을 취해 이 모든 구간에 속하는 하나의 실수 $b_F$를 얻는다. 경계항 자체도 $O_F(E(y))$이므로 같은 지수 감소율이 유지된다.

[`ford_qian`](PrimeFactors/FordQianProof.lean)은 여기까지의 결과를 합친다. 원고 제4절에서는 같은 추정을 두 번 사용한다.

1. [`root_estimate_of_fq`](PrimeFactors/FordQian.lean)로 오차항이 0에 수렴함을 보이고, [`proposition21_from_roots`](PrimeFactors/PointwiseProof.lean)에서 두 소수 구간의 주항을 계산한다.
2. [`weighted_of_fq`](PrimeFactors/FordQian.lean)로 $\sum_{p\le y}\rho_F(p)\log(p)/p=\log y+O_F(1)$을 얻는다. [`small_sharp`](PrimeFactors/SmallSharp.lean)와 [`indicator_sharp`](PrimeFactors/IndicatorSharp.lean)가 작은 소수의 기여와 두 집합의 크기 차이를 제한한다.

[`paper_from_ford_qian`](PrimeFactors/FQPath.lean)은 두 결과를 `seven_lower_of_means`에 넣어 정리 1.1에 필요한 비율을 얻는다. [`theorem11`](PrimeFactors/Paper.lean)은 기약성에서 직접 얻은 `ford_qian hirr`을 사용하므로 Ford–Qian 추정을 별도 가정으로 받지 않는다. [검증 로그](verification.txt)의 `Used in theorem11: PrimeFactors.ford_qian`에서 실제 의존 관계를 확인할 수 있다.
