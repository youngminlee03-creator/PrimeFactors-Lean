# 원고와 Lean 증명의 대응

[정리 1.1](PrimeFactors/Paper.lean)의 `theorem11`은 $d\ge2$, 정수계수 다항식 $F$의 차수가 $d$라는 가정과 $\mathbb Q$ 위의 기약성만 요구한다. §3의 [점별 Bombieri–Weil 추정](BombieriWeil.md)과 §4의 [Ford–Qian 지수 오차](FordQian.md)는 모두 Lean에서 증명해 사용했다.

[상수](PrimeFactors/Constants.lean)는 $S=d^2+d+2$, $w=d(d-1)+2$, $\delta=1/(80S4^w)$, $\tau=(d-1)\varepsilon_d$로 쓴다. 선언 이름에는 공통 접두사 `PrimeFactors.`를 생략했다.

## 정리와 보조정리

| 원고 | Lean 선언과 검증 범위 |
|---|---|
| 정리 1.1 | [`theorem11`](PrimeFactors/Paper.lean)이 명시적인 $\varepsilon_d$와 $6\tau X$ 하한을 준다. [`mem_window`](PrimeFactors/Density.lean)가 실수 $X\ge0$에서 $(X,2X]$와 자연수 구간을 연결한다. [`polynomial_growth`](PrimeFactors/Growth.lean)가 충분히 큰 구간에서 $F(n)=0$을 배제한다. |
| 명제 2.1 | [`proposition21_from_roots`](PrimeFactors/PointwiseProof.lean)는 `root_estimate_of_fq (ford_qian hirr)`를 적용해 [허용 쌍](PrimeFactors/Ranges.lean)의 개수 합을 $X$로 나눈 [극한](PrimeFactors/Main.lean)이 $\bigl(\log((1+2\delta)/(1+\delta))\bigr)^{w+1}/w!$임을 증명한다. $Q$의 서로 다른 소인수에는 순서를 부여하지 않는다. |
| 보조정리 2.2 | [`lemma22_pointwise`](PrimeFactors/Original.lean)이 [`Lemma22`](PrimeFactors/Scales.lean)를 증명한다. $1\le h\le B^{4S\delta}$에서 상계는 $\ll_F B^{d-4S\delta}Y$이다. [등비격자](PrimeFactors/Partition.lean)는 1에서 시작해 공비 $1+1/\log X$로 나누고 허용 범위에 맞춰 자른다. [표본이 있는 직사각형](PrimeFactors/Boxes.lean)을 대상으로 하며 빈 합은 0이다. |
| 보조정리 3.1 | [`short_parametrization_of_irreducible`](PrimeFactors/Parametrization.lean)이 $Q$와 독립적으로 짧은 벡터, $m_u(t)=jp$, $g(u)=D\theta$, 합동식과 $D+\lvert g(-t)\rvert\ll_F B^{\binom d2}$를 준다. [`shortRow`](PrimeFactors/RowChoice.lean)는 최고차항 계수 $a$가 음수일 때 부호를 조정한다. |
| 보조정리 3.2 | [`concrete_boxes`와 `prime_support`](PrimeFactors/Construct.lean)가 [가중치와 배정](PrimeFactors/Rows.lean)을 구성하고, 가중치가 0이 아니면 $m_u(t)/j$가 소수임을 보인다. [`lemma32_pointwise`](PrimeFactors/Original.lean)가 합의 분리와 $O_F(B^{d-0.48}Y)$ 오차를 증명한다. |
| 보조정리 3.3 | [`lemma33`](PrimeFactors/Original.lean)이 모든 허용 이동에 대해 $\bigl(2(d-1)2^k-2\bigr)\sqrt\ell+1+d\,2^k$를 상계로 준다. [`SplitFactor`](PrimeFactors/Rational.lean)는 국소 인수의 대수적 조건이며 [`row_bounds_eventually`](PrimeFactors/RowBounds.lean)가 실제 인수에 대해 이를 확인한다. |
| 보조정리 3.4 | [`lemma34`](PrimeFactors/Original.lean)가 [`RationalData`](PrimeFactors/Assembly.lean)를 만족하는 상관합에 $\ll_d B^{1-16S\delta}$를 준다. [`rationalData_rowV`](PrimeFactors/CRTFactors.lean)가 서로 다른 두 모듈러스의 국소 인수로 이 조건을 구성한다. [반복 차분](PrimeFactors/Iteration.lean)과 [지수 계산](PrimeFactors/Decay.lean)에 $H=\lfloor B^{1/10}\rfloor$를 쓴다. |

## §3의 중간 단계와 표현상의 차이

- [위상 분해](PrimeFactors/PhaseSplit.lean) 뒤 [`sharp_phase_error`와 `kept_phase_rows`](PrimeFactors/PhaseSharp.lean)가 남긴 항의 위상 오차를 합쳐 $O_F(B^{-1/4}Y)$로 제한한다. [`lemma32_pointwise`](PrimeFactors/Original.lean)는 여기에 제외한 항의 개수를 더한다.
- [노름의 분해](PrimeFactors/NormSplit.lean)는 곱셈 행렬의 행렬식을 사용한다. [극점의 이동](PrimeFactors/Poles.lean)과 [부분분수의 소수체 환원](PrimeFactors/WeilReduction.lean)을 거쳐 [`bombieri_weil`](PrimeFactors/BombieriWeil.lean)을 적용한다. 여기서 증명한 범위는 소수체 위의 서로소 분자·분모, 최고차항 계수가 1인 제곱인수 없는 분모, $\deg A<\deg B$, $2\le\deg B<\ell$이다. [극점이 하나인 경우](PrimeFactors/SinglePole.lean)는 별도로 계산한다. [인용 문헌의 더 일반적인 명제](PrimeFactors/CitedBound.lean)는 이 증명의 가정에 들어가지 않는다.
- 두 모듈러스가 공유하는 소수의 인수는 따로 두어도 차분 횟수가 $2w-1$ 이하이다. [잉여류별 합산](PrimeFactors/Correlation.lean)은 전체 원소 수와 잉여류 수에 코시–슈바르츠 부등식을 적용한다. [평균을 이용한 별도 증명](PrimeFactors/Unconditional.lean)도 보조정리 2.2에 도달한다.

## §4의 오차항

| 단계 | 원고와 Lean의 비교 |
|---|---|
| 구간 오차 | [`erdos_turan`](PrimeFactors/ErdosTuran.lean)은 공통 격자 위의 유리수 표본과 [구간 형식](PrimeFactors/Intervals.lean) $(a,b]$에 적용된다. [`sharp_fixed`와 `sharp_discrepancy`](PrimeFactors/ETRectangles.lean)가 직사각형별 $O_F(X^{1-6\delta}\log X)$와 합산 후 $O_F(X^{1-6\delta}\log^5 X)$를 준다. [합산 부등식](PrimeFactors/Rectangles.lean)에는 주항에 대한 $O_F(1/\log X)$의 상대오차도 들어간다. |
| $Q$의 소인수 중복 | [`duplicate_error`](PrimeFactors/Duplicates.lean)가 원고와 같은 $\binom w2$ 계수의 상계를 증명한다. `prime_duplicate_bound_of_band`가 충분히 큰 $X$에서 이를 $d\binom w2 X^{-(1+\delta)/S}$ 이하로 제한한다. `localMass_limit_from_duplicates`는 중복을 제외하고 $1/w!$ 계수를 얻는다. |
| 소수에서의 근 개수 | [`ford_qian_explicit`](PrimeFactors/FordQianProof.lean)이 식 `eq:fq`의 상수항과 지수 오차를 증명한다. [`root_estimate_of_fq`](PrimeFactors/FordQian.lean)는 명제 2.1의 두 구간에서 필요한 극한을 제공한다. |
| 작은 소수의 로그합 | [`weighted_of_fq`](PrimeFactors/FordQian.lean)가 가중합의 $O_F(1)$ 오차를 증명한다. [`rho_prime_power_bounded`](PrimeFactors/RootCounts.lean)가 소수 거듭제곱에서의 근 개수를 균일하게 제한한다. [`small_sharp`](PrimeFactors/SmallSharp.lean)가 $\sum L(n)=X\log X+O_{F,C}(X)$를 준다. |
| 마지막 계수 | [`indicator_count`](PrimeFactors/Indicator.lean)가 실제 집합 $\mathcal A,\mathcal B$를 센다. [`indicator_sharp`](PrimeFactors/IndicatorSharp.lean)와 [`seven_lower_of_means`](PrimeFactors/PointwiseProof.lean)가 $\#\mathcal B\ge\#\mathcal A-\tau X-O_F(X/\log X)$와 $\#\mathcal A/X\ge8\tau+o_F(1)$을 합친다. [`paper_from_ford_qian`](PrimeFactors/FQPath.lean)이 $7\tau$로 수렴하는 하한으로부터 $6\tau$를 얻는다. |

## §4에서 인용한 지수 오차의 증명

첨부 원고의 식 `eq:fq`에는 다음 추정이 필요하다. [Ford–Qian, Lemma 2.1](https://ford126.web.illinois.edu/wwwpapers/HFxyz.pdf#page=4)

$$
\sum_{p\le y}\frac{\rho_F(p)}p
=\log\log y+b_F+O_F\!\left(\exp(-c_F'\sqrt{\log y})\right),
\qquad b_F\in\mathbb R,\quad c_F'>0.
$$

1. [`idealA_landau`](PrimeFactors/Landau.lean)로 아이디얼 개수의 오차를 얻고 [`ideal_continuation`](PrimeFactors/IdealContinuation.lean)으로 데데킨트 제타함수에서 극을 제거한 함수를 정칙 연장한다.
2. [`ideal_ZF`](PrimeFactors/IdealZF.lean)와 [`zero_free`](PrimeFactors/ZF.lean)가 영점이 없는 영역과 로그 미분의 상계를 준다. [`Perron.quantitative_pnt`](PrimeFactors/Perron.lean)로 [`prime_ideal_theorem`](PrimeFactors/FordQianProof.lean)을 도출한다.
3. [`idealMangoldt_to_fq`](PrimeFactors/IdealMangoldt.lean)에서 유한 개의 예외를 처리하고 [부분합](PrimeFactors/PowerToFQ.lean)을 취한다. [`ford_qian`](PrimeFactors/FordQianProof.lean)이 위 식의 Lean 표현인 [`FordQian F`](PrimeFactors/FordQian.lean)를 증명한다.
4. [`theorem11`](PrimeFactors/Paper.lean)의 증명항은 `theorem11_from_ford_qian hd hdeg hirr (ford_qian hirr)`이다. 따라서 중간 정리가 인자로 받는 지수 추정은 최종 정리의 가정에 남지 않는다.

[상세 해설](FordQian.md)에서 각 오차의 크기와 매개변수 선택을 확인할 수 있다.

## 부록. 소수합에 대한 별도 증명

`theorem11_elementary`는 아래 방법으로 비가중합의 $O_F(1/\log y)$ 오차를 얻는다. 주증명과 별도로 검증했다.

1. [`exists_degreeOne`](PrimeFactors/KummerRoots.lean)은 유한 개의 예외를 제외한 소수마다 $\rho(p)$가 해당 수체 $K$에서 $p$ 위에 놓인 잉여차수 1인 소아이디얼 수와 같음을 증명한다.
2. $r=[K:\mathbb Q]$라 하고 정수기저의 각 좌표가 $0,\ldots,T-1$을 움직이는 상자를 평행이동한다. [`norm_cube`](PrimeFactors/Cube.lean)는 상자 안에서 $T^r\le \lvert N(x)\rvert \le C T^r$를 보장한다. 노름이 $n\le CT^r$인 영이 아닌 아이디얼 $J$에 들어가는 비율은 $1/n+O_K(T^{-1}n^{1/r-1})$이다. [잉여류 대표원](PrimeFactors/CubeRep.lean)을 작게 택한 뒤 [상자 안팎의 격자점 수](PrimeFactors/CubeBase.lean)를 비교해 [오차](PrimeFactors/CubeError.lean)를 얻는다.
3. [`cube_convolution`](PrimeFactors/CubeConvolution.lean)이 주아이디얼의 소인수분해를 이용해 로그 노름의 평균을 소아이디얼 거듭제곱에 대한 합으로 바꾼다. [`cube_prime_error`](PrimeFactors/CubePrime.lean)와 [`cube_prime_total`](PrimeFactors/CubeTotal.lean)이 거듭제곱과 잉여차수 2 이상인 항들을 제어한다. 1차항의 오차는 [`cube_prime_sum`](PrimeFactors/CubeSum.lean)으로 합산한다.
4. [`degreePrimeSum_bounded`](PrimeFactors/MertensSharp.lean)는 $T=2^k$에서의 추정을 모든 충분히 큰 실수에 적용한다. 예외 소수의 유한합을 흡수해 $\sum_{p\le y}\rho(p)\log(p)/p=\log y+O_F(1)$를 얻고, [역방향 부분합](PrimeFactors/ReverseSum.lean)을 통해 비가중합의 상수항과 오차를 얻는다.

[증명 경로 검사](Audit.lean)는 주증명과 중간 정리, 이 부록의 증명, [평균화 경로](Averaging.md)에 대해 각각 필수 선언의 사용과 대체 경로의 배제를 확인한다.
