# 기약다항식 값의 큰 소인수에 관한 Lean 4 검증

Youngmin Lee의 *Large prime factors of values of irreducible polynomials* 원고에 있는 **정리 1.1, 명제 2.1, 보조정리 2.2와 3.1–3.4**를 Lean에서 증명했다. [최종 정리](PrimeFactors/Paper.lean) `PrimeFactors.theorem11`은 원고의 세 가정만 받는다.

원고 §3에서 쓰는 [점별 Bombieri–Weil 부등식](PrimeFactors/BombieriWeil.lean)과 §4의 [Ford–Qian 지수 오차항](PrimeFactors/FordQianProof.lean)을 모두 증명해 최종 정리에 사용했다. [원고 대조표](Correspondence.md)에 각 단계의 선언, 오차항, 형식화하면서 달라진 표현을 모았다.

- [Ford–Qian 증명 해설](FordQian.md)은 아이디얼 개수의 오차에서 시작해 데데킨트 제타함수의 영점이 없는 영역, 소아이디얼 정리, 부분합을 거쳐 원고의 식 `eq:fq`를 얻는 과정을 설명한다.
- [Bombieri–Weil 증명 해설](BombieriWeil.md)은 소수체의 유리함수를 확장체로 올려 원고에서 쓰는 상수를 얻는 과정을 설명한다.
- [검증 기록](verification.txt)에서 정리의 가정과 결론, 실제 사용한 선언, 공리 목록과 커널 재검사 결과를 볼 수 있다.

## 증명된 명제

$d\ge2$이고 $F\in\mathbb Z[x]$의 차수가 $d$이며 $F$가 $\mathbb Q$ 위에서 기약이라고 하자. $S=d^2+d+2$, $w=d(d-1)+2$라 두면
$$
\varepsilon_d=\frac{\left(\log\left(1+\frac1{80S\,4^w+1}\right)\right)^{w+1}}
 {8(d-1)w!\,2^{S(d+1)}},\qquad c_d=6(d-1)\varepsilon_d.
$$
이때 어떤 실수 $X_0$가 존재하여 모든 실수 $X\ge X_0$에 대해
$$
\#\{n\in\mathbb Z:X<n\le 2X,\ P^+(F(n))>n^{1+\varepsilon_d}\}\ge c_dX.
$$

- Lean의 명시적인 가정은 `2 ≤ d`, `F.natDegree = d`, `Irreducible (F.map (Int.castRingHom ℚ))` 세 가지다. 모닉 조건이나 최고차항의 부호 조건은 없다. 상수의 양수성은 [Constants.lean](PrimeFactors/Constants.lean)의 `epsilon_pos`와 `proportion_pos`에 있다.
- `largestPrime m`은 $\lvert m\rvert$의 소인수 집합의 최댓값이다. 소인수가 없으면 0으로 정했다. [Growth.lean](PrimeFactors/Growth.lean)의 다항식 성장 추정으로 충분히 큰 $X$와 구간 안의 모든 $n$에 대해 $F(n)\ne 0$임을 보였다. $\lvert F(n)\rvert=1$인 경우에도 큰 소인수 조건은 거짓이다.
- [Density.lean](PrimeFactors/Density.lean)의 `mem_window`가 $X\ge0$에서 자연수 구간 $\lfloor X\rfloor<n\le\lfloor2X\rfloor$과 실수 부등식의 동치를 증명한다. `theorem11`은 $X_0$의 존재를 증명하며 그 수치를 계산하지 않는다.

## 최종 정리의 증명

[Paper.lean](PrimeFactors/Paper.lean)의 `theorem11`은 아래 항으로 끝난다.

```lean
theorem11_from_ford_qian hd hdeg hirr (ford_qian hirr)
```

[`ford_qian_explicit`](PrimeFactors/FordQianProof.lean)은 기약성으로부터 어떤 $b_F\in\mathbb R$, $c_F',D_F>0$ 및 $y_0\in\mathbb R$가 존재하여 모든 실수 $y\ge y_0$에서
$$
\left|\sum_{p\le y}\frac{\rho_F(p)}p-\log\log y-b_F\right|
\le D_F\exp\!\left(-c_F'\sqrt{\log y}\right)
$$
임을 증명한다. $\rho_F(p)$는 법 $p$에서의 근의 개수이며 합은 소수에 대해서만 취한다. `ford_qian hirr`은 같은 추정을 [`FordQian F`](PrimeFactors/FordQian.lean)의 형태로 제공한다. [원고 §4의 증명](PrimeFactors/FQPath.lean)은 이 추정으로 명제 2.1에 필요한 극한과 $\sum_{p\le y}\rho_F(p)\log(p)/p=\log y+O_F(1)$을 얻는다.

| 선언 | 추가 가정 | 역할 |
|---|---|---|
| `theorem11` | 없음 | 원고의 점별 지수합 추정과 지수 오차항을 모두 사용한 최종 정리 |
| `theorem11_from_ford_qian` | `FordQian F` | 지수 오차를 인자로 분리한 중간 정리. 위 코드에서 마지막 인자를 채운다. |
| `theorem11_elementary` | 없음 | 소수합을 [정수기저를 사용한 방법](PrimeFactors/MertensSharp.lean)으로 추정하는 별도 증명 |
| `theorem11_averaged` | 없음 | [이동을 평균하는 방법](Averaging.md)을 이용한 별도 증명 |

[`seven_lower_of_means`](PrimeFactors/PointwiseProof.lean)는 정리 1.1에 등장하는 집합의 크기를 $X$로 나눈 값에 대해 $7(d-1)\varepsilon_d$로 수렴하는 하한을 준다. 충분히 큰 $X$에서 $6(d-1)\varepsilon_d$가 따라온다. [`main_seven_liminf`](PrimeFactors/Seven.lean)는 별도 증명에서 이보다 강한 하극한 하한도 명시적으로 제공한다.

### Bombieri–Weil 부등식의 범위

[`bombieri_weil`](PrimeFactors/BombieriWeil.lean)은 [`PolynomialFractionWeil`](PrimeFactors/WeilReduction.lean)의 증명이다. 소수체에서 서로소인 $A,B$에 대해 $B$가 모닉이고 제곱인수가 없으며 $\deg A<s=\deg B$와 $2\le s<p$이면, 모든 비자명한 가법 지표에 대해
$$
\left|\sum_{x\in\mathbb F_p,\ B(x)\ne0}\psi(A(x)/B(x))\right|\le(2s-2)\sqrt p+1.
$$
[`simplePoleWeil`](PrimeFactors/BombieriWeil.lean)은 [극점 하나의 경우](PrimeFactors/SinglePole.lean)를 포함한다. 이 범위가 보조정리 3.3에 충분한 이유도 [Lean에서 증명](PrimeFactors/Rational.lean)했다. 더 일반적인 극점을 허용하는 [외부 인용 명제](PrimeFactors/CitedBound.lean)는 비교용이며 주증명에 들어가지 않는다. [Eichenauer-Herrmann과 Niederreiter, Lemma 1, p. 270](https://matwbn.icm.edu.pl/ksiazki/aa/aa67/aa6736.pdf#page=2)

## 재현 및 검사

Lean 4.24.0과 mathlib v4.24.0을 사용했다. [lean-toolchain](lean-toolchain)과 [lake-manifest.json](lake-manifest.json)에 버전이 고정돼 있다.

elan과 Git을 설치한 후 이 저장소를 복제하고 저장소 최상위 폴더에서 아래 명령을 실행한다. 처음 실행할 때 도구와 의존성, 캐시를 받기 위한 인터넷 연결이 필요하다.

```bash
bash verify.sh
```

[검증 기록](verification.txt)을 생성할 때는 [verify.sh](verify.sh)에 `--local` 옵션을 주어 인접한 `work` 폴더의 Lean 및 mathlib 캐시를 재사용했다. 프로젝트 소스만 새 빌드 경로에 복사해 컴파일했다. 새로 복제한 저장소에서는 위의 기본 명령을 사용한다. 별도 환경에서의 온라인 설치 과정은 시험하지 않았다.

1. `lake build`로 [수학 모듈](PrimeFactors.lean) 175개와 최상위 모듈을 컴파일했다.
2. [Audit.lean](Audit.lean)으로 `theorem11`의 증명에 지정한 주요 선언 158개가 쓰였음을 확인했다. 이 중에는 `ford_qian`, `prime_ideal_theorem`, `zero_free`, `bombieri_weil`, `lemma33`, `lemma34`, `erdos_turan`이 있다. `weighted_prime_roots`, `norm_cube`, `main_unconditional` 등 다른 경로에 속하는 선언 13개가 사용되지 않았음도 확인했다. 중간 정리와 별도 증명도 각각 검사했다.
3. 프로젝트 전체가 의존하는 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다. 수학 소스에 `sorry`, `admit`, 사용자 정의 공리, `native_decide`가 없다. 공리 목록과 별개로 [검증 기록](verification.txt)에 정리의 가정과 결론도 출력했다.
4. [Replay.lean](Replay.lean)은 외부 의존성만 로드한 환경에서 **프로젝트 선언 2,050개**를 Lean 커널로 재검사했다. 정의와 자동 생성 선언도 이 수에 포함된다. 외부 환경에 이미 존재한 두 자동 생성 보조정리 `IsLocalization.integerNormalization.congr_simp`와 `ZMod.instField.congr_simp`는 타입과 증명 등 선언 정보가 동일함을 확인하고 중복 등록에서 제외했다.

검증 대상은 원고에서 증명하는 번호가 붙은 명제들과 그 증명에 필요한 수학적 내용이다. 서론의 선행 연구 전체나 인용 문헌의 모든 일반화는 범위에 포함하지 않았다. 자연어 원고와 Lean 명제의 대응은 [정리별 대조표](Correspondence.md)에서 확인할 수 있다.

[LandauClass.lean](PrimeFactors/LandauClass.lean)의 아이디얼류 대응 중 일부는 mathlib의 `NumberTheory/NumberField/Ideal/Asymptotics.lean`을 수정해 사용했다. 해당 코드의 저작권 표시와 [Apache 2.0 라이선스](LICENSE-mathlib.txt)를 포함했다.
