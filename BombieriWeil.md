# 보조정리 3.3에 필요한 Bombieri–Weil 부등식

[일반 명제의 정의](PrimeFactors/WeilReduction.lean)와 [증명을 조립하는 파일](PrimeFactors/BombieriWeil.lean)을 함께 보면 어떤 부등식을 증명했는지 확인할 수 있다. 선언 이름의 공통 접두사 `PrimeFactors.`는 아래에서 생략한다.

소수 $p$, $\mathbb F_p$의 비자명한 가법 지표 $\psi$, 다항식 $A,B\in\mathbb F_p[T]$를 고정한다. $B$는 최고차항 계수가 $1$이고 제곱인수가 없으며, $A$와 $B$는 서로소이다. $\deg A<s=\deg B$이고 $2\le s<p$라면 `bombieri_weil`이 증명하는 명제는
$$
\left|\sum_{\substack{x\in\mathbb F_p\\B(x)\ne0}}
\psi\left(\frac{A(x)}{B(x)}\right)\right|
\le (2s-2)\sqrt p+1
$$
이다. 분모가 소수체 위에서 일차식의 곱으로 분해된다는 가정은 없다. `simplePoleWeil`은 원고에 등장하는 부분분수 표현에 같은 부등식을 적용하며, 극점 하나인 경우도 포함한다. [원고가 인용한 일반형](PrimeFactors/CitedBound.lean)은 증명에 사용하는 가정이 아니다.

## 1. 확장체의 지수합과 계수

$f=A/B$라 쓰자. $\psi$를 대수적 폐포 $K$의 가법 지표 $\chi$로 연장한다. $1$을 $1$로 보내는 $\mathbb F_p$ 선형 사영 $K\to\mathbb F_p$를 택하면 된다. $w(x)$를 정칙점에서는 $\chi(f(x))$, 극점에서는 $0$으로 정한다. 다음 두 수열을 정의한다.

$$
a_m=\sum_{\substack{M\in\mathbb F_p[T]\ \mathrm{monic}\\ \deg M=m}}
\ \prod_{M(x)=0}w(x),\qquad
S_n=\sum_{x^{p^n}=x}\ \prod_{i=0}^{n-1}w(x^{p^i})\quad(n\ge1).
$$

첫 번째 곱은 중복도를 센다. 두 번째 곱은 정칙점에서 $\psi(\operatorname{Tr} f(x))$이다. 따라서 $S_1$이 목표 합이다. $M$의 근 하나를 중복도까지 고려해 표시하고 그 근의 최소다항식이 나누는 횟수를 세면
$$
a_0=1,\qquad n a_n=\sum_{j=1}^n a_{n-j}S_j.
$$
Frobenius 궤도 길이가 $j$를 나누는 조건이 바로 $x^{p^j}=x$이다. 이 유한합 항등식은 [BWEuler.lean](PrimeFactors/BWEuler.lean)의 `bw_recurrence`이다. [기본 정의](PrimeFactors/BWBase.lean)와 [소수체와의 연결](PrimeFactors/BWBridge.lean)에는 `bw_extend`, `bw_initial`, `bw_sum_one`이 있다.

## 2. 유한한 차수와 근 1

$M$과 $B$에 공통근이 있으면 $M$의 가중치는 0이다. 공통근이 없으면 부분분수와 로그 미분으로 그 가중치는
$$
\chi\left(-\sum_{B(\beta)=0}
\frac{A(\beta)}{B'(\beta)}
\frac{M'(\beta)}{M(\beta)}\right)
$$
가 된다. $AH\equiv s^{-1}\pmod{B}$인 $H$를 잡고
$$
M\longmapsto M-B\big((MH)\bmod B\big)
$$
로 바꾼다. 각 극점은 위상에 $s^{-1}$씩 더한다. 따라서 가중치에 $\chi(1)\ne1$이 곱해진다. 공통근이 있는 경우에도 가중치 0은 유지된다.

이 변환은 가역이고 차수 $m\ge2s$인 모닉 다항식 전체를 순열한다. 차수 $2s$ 미만에서는 0이 아닌 다항식을 최고차항 계수로 나누어 모닉 대표를 취한다. 상수배가 가중치를 바꾸지 않으므로 이 범위 전체의 합도 사라진다. 따라서
$$
a_m=0\quad(m\ge2s),\qquad
P(U)=\sum_{m=0}^{2s-1}a_m U^m,\qquad P(1)=0.
$$
이 과정은 [로그 미분](PrimeFactors/BWLog.lean), [다항식의 순열](PrimeFactors/BWTwist.lean), [계수의 소멸](PrimeFactors/BWTerminate.lean)에서 검증했다.

## 3. Stepanov 방법으로 확장체 전체에서 얻는 추정

$q=p^{n+1}$, $R=p^n$이라 하자. $c\in\mathbb F_p$에 대해 정칙점 중 $\operatorname{Tr} f(x)=c$인 $x\in\mathbb F_q$의 수를 $N_c$라 하자. 먼저
$$
N_c\le R+C_{p,s}\sqrt q
$$
를 보인다. 여기서는 상수가 $p$에 의존해도 된다. 필요한 것은 $n$에 관해 균일한 상계다.

$D=B^R$라 두고 $\sum_{i=0}^n f^{p^i}-c=N/D$로 나타낸다. $B$의 단순근 $\alpha$에서 $D$의 영점 차수는 $R$이고 $N(\alpha)\ne0$이다. 다음 다항식들의 선형결합을 만든다.
$$
(T-\alpha)^i (T-\alpha)^{qj} N^{p-1-k}D^k,
\qquad 0\le i<R,\quad 0\le j<V,\quad 0\le k<p.
$$
$\alpha$에서의 영점 차수 $i+R(k+pj)$가 전부 다르므로 계수가 모두 0인 경우에만 영다항식이 된다. [BWOrder.lean](PrimeFactors/BWOrder.lean)이 이 부분을 증명한다.

각 정칙점 $x$에서 $(T-x)^M$을 법으로 계산한다. $M\le q$이면 $(T-\alpha)^q\equiv x-\alpha^q$이다. $E=B^M$로 놓고
$$
L/E=\sum_{\substack{0\le i\le n\\p^i<M}} f^{p^i}
$$
로 두면, $p^i\ge M$인 항은 $x$에서의 값으로 바꿀 수 있다. 따라서 해당 자취값을 갖는 점에서는 $N/D$가 $L(T)/E(T)-L(x)/E(x)$와 합동이다. 공통 분모를 없앤 다음 $x$를 $T+Z$로 바꾸어 $Z^0,\ldots,Z^{M-1}$의 계수가 항등적으로 사라지도록 한다. 미지수는 $RVp$개이고 선형조건은 최대 $M(R+V+2pMs+1)$개다. 조건의 수가 더 적으면 0이 아닌 해가 있다.

[국소 합동식](PrimeFactors/BWTrace.lean), [차원 계산](PrimeFactors/BWDimension.lean), [보조다항식](PrimeFactors/BWAux.lean), [나눗셈 조건으로의 변환](PrimeFactors/BWTransfer.lean)을 합치면, 각 점에서 적어도 $M$차로 사라지는 영이 아닌 다항식을 얻는다. 그 차수로부터
$$
M N_c\le R+qV+pRs
$$
가 따른다. $t=\lfloor\sqrt{R/(4+2p^2s)}\rfloor$가 양수이면 $V=t+1$, $M=pt$로 잡는다. $t=0$이면 $N_c\le q$를 쓴다. [매개변수 선택](PrimeFactors/BWParameters.lean)과 [BW.step_fibre 및 BW.trace_bound](PrimeFactors/BWStepanov.lean)가 이 추정을 마무리한다.

모든 자취값에 대한 $N_c$의 합은 $q-s$ 이상이고 $\sum_c\psi(c)=0$이다. 위의 상계에서 $N_c$를 뺀 음이 아닌 양들을 합산하면
$$
|S_m|\le C'_{p,s}\sqrt{p^m}\qquad(m\ge1)
$$
를 얻는다. [BWDistribution.lean](PrimeFactors/BWDistribution.lean)의 `bw_growth`이다.

## 4. 소수체에서 정확한 상수 얻기

1절의 점화식은 $P'(U)=P(U)\sum_{m\ge1}S_m U^{m-1}$라는 계수 항등식이다. 우변의 급수는 $|U|<1/\sqrt p$에서 절대수렴한다. 만일 그 안에 중복도 $r$인 근 $u$가 있다면, 먼저 양쪽에서 $(U-u)^{r-1}$을 약분하고 $u$를 대입한다. 좌변은 0이 아니고 우변은 0이어서 모순이다. 이 약분으로 중근까지 처리한다.

$P(0)=1$이고 차수는 $2s-1$ 이하이며, 근 가운데 하나는 $1$이다. 나머지 근의 역수의 절댓값은 $\sqrt p$ 이하이다. 따라서 $|S_1|=|a_1|\le 1+(2s-2)\sqrt p$이다. [PowerBound.lean](PrimeFactors/PowerBound.lean)이 이 추론을 다룬다.

## 5. 원고의 완전합으로 돌아가기

[극점의 이동](PrimeFactors/Poles.lean)과 [차분된 국소 합](PrimeFactors/Weil.lean)에서 $k$회 차분한 뒤에도 극점이 적어도 하나 남으며 최대 $(d-1)2^k$개임을 증명한다. [WeilReduction.lean](PrimeFactors/WeilReduction.lean)은 Frobenius와 양립하는 부분분수를 소수체 계수의 기약분수로 내린다. [SinglePole.lean](PrimeFactors/SinglePole.lean)은 극점 하나일 때 역원 치환으로 절댓값이 1임을 보인다.

원래 합에서 빠지는 예외점의 수는 $d\,2^k$ 이하이다. [보조정리 3.3](PrimeFactors/Original.lean)의 최종 상계는 원고와 같은
$$
\big(2(d-1)2^k-2\big)\sqrt\ell+1+d\,2^k
$$
이다. 이 선언을 `lemma34`에서 직접 사용한다.

