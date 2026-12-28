# Large prime factors of values of irreducible polynomials

This repository formalizes Youngmin Lee's paper *Large prime factors of values of irreducible polynomials* in Lean 4. It covers **Theorem 1.1, Proposition 2.1, Lemma 2.2, and Lemmas 3.1–3.4**.

The main result is [`PrimeFactors.theorem11`](PrimeFactors/Paper.lean). Its proof uses the [pointwise Bombieri–Weil bound](PrimeFactors/BombieriWeil.lean) from §3 and the [Ford–Qian estimate with an exponential error term](PrimeFactors/FordQianProof.lean) from §4. Both estimates are proved in Lean in the forms used in the paper.

- The [correspondence guide](Correspondence.md) matches each numbered result with its Lean declarations and explains where the formalization uses different conventions.
- The [Bombieri–Weil proof](BombieriWeil.md) explains how estimates over extension fields yield the precise constant in the character sum over the prime field.
- The [Ford–Qian proof](FordQian.md) follows the argument from counting ideals through a zero-free region for the Dedekind zeta function, the prime ideal theorem, and partial summation.
- The [verification log](verification.txt) records the theorem statements, proof dependencies, axioms, and results of the kernel checks.

## Reproduce the verification

With Git and elan installed, run

```bash
git clone https://github.com/youngminlee03-creator/PrimeFactors-Lean.git
cd PrimeFactors-Lean
bash verify.sh
```

The first run needs an internet connection to download the toolchain, dependencies, and cached builds. The [toolchain file](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean 4.24.0 and mathlib v4.24.0.

The [verification script](verify.sh) builds the project, checks proof dependencies and axioms, and replays the project declarations in the Lean kernel. The [recorded run](verification.txt) used `--local` to reuse an existing Lean installation and mathlib cache in an adjacent `work` directory. It compiled the project sources in a fresh build directory. Use the default command above for a fresh clone. The initial online setup has not been tested in a separate environment.

## Theorem 1.1

Let $F\in\mathbb Z[x]$ have degree $d\ge 2$ and be irreducible over $\mathbb Q$. Write $P^+(m)$ for the largest prime divisor of $\lvert m\rvert$. Put $S=d^2+d+2$ and $w=d(d-1)+2$, and define

$$
\varepsilon_d=\frac{\left(\log\left(1+\frac{1}{80S\,4^w+1}\right)\right)^{w+1}}
 {8(d-1)w!\,2^{S(d+1)}},\qquad c_d=6(d-1)\varepsilon_d.
$$

There exists a real number $X_0$ such that every real $X\ge X_0$ satisfies

$$
\#\{n\in\mathbb Z:X<n\le 2X,\ P^+(F(n))>n^{1+\varepsilon_d}\}\ge c_dX.
$$

The three hypotheses in Lean are `2 ≤ d`, `F.natDegree = d`, and `Irreducible (F.map (Int.castRingHom ℚ))`. The leading coefficient may have either sign, and $F$ need not be monic. The lemmas `epsilon_pos` and `proportion_pos` in [Constants.lean](PrimeFactors/Constants.lean) establish positivity of both constants. The proof establishes the existence of $X_0$ without computing a numerical value.

Lean defines `largestPrime m` as the maximum of the set of prime divisors of $\lvert m\rvert$, with value zero for the empty set. The [polynomial growth estimate](PrimeFactors/Growth.lean) ensures that $F(n)\ne 0$ throughout the interval for sufficiently large $X$. If $\lvert F(n)\rvert=1$, the large prime factor condition fails. For $X\ge 0$, [`mem_window`](PrimeFactors/Density.lean) identifies the interval $X<n\le 2X$ with the natural numbers satisfying $\lfloor X\rfloor<n\le\lfloor 2X\rfloor$.

## How the main proof works

The proof of `theorem11` in [Paper.lean](PrimeFactors/Paper.lean) ends with

```lean
theorem11_from_ford_qian hd hdeg hirr (ford_qian hirr)
```

The final argument `ford_qian hirr` proves the estimate needed in §4 from irreducibility alone.

| Declaration | Additional hypothesis | Role |
|---|---|---|
| `theorem11` | None | Follows the paper using both the pointwise bound and the exponential error term. |
| `theorem11_from_ford_qian` | `FordQian F` | Isolates the argument of §4 so the estimate can be supplied as the final argument above. |
| `theorem11_elementary` | None | Estimates the prime sums using an [integral basis](PrimeFactors/MertensSharp.lean). |
| `theorem11_averaged` | None | Uses an alternative argument that [averages over shifts](Averaging.md). |

### The Bombieri–Weil bound in §3

The theorem [`bombieri_weil`](PrimeFactors/BombieriWeil.lean) proves [`PolynomialFractionWeil`](PrimeFactors/WeilReduction.lean). Let $p$ be prime and let $A,B\in\mathbb F_p[T]$ be coprime. Suppose that $B$ is monic and squarefree, $\deg A<s=\deg B$, and $2\le s<p$. For every nontrivial additive character $\psi$ of $\mathbb F_p$,

$$
\left|\sum_{x\in\mathbb F_p,\ B(x)\ne0}\psi(A(x)/B(x))\right|\le(2s-2)\sqrt p+1.
$$

The theorem [`simplePoleWeil`](PrimeFactors/BombieriWeil.lean) also covers the [single-pole case](PrimeFactors/SinglePole.lean). The [reduction for Lemma 3.3](PrimeFactors/Rational.lean) proves that these cases suffice. The project records the [more general statement](PrimeFactors/CitedBound.lean) from [Eichenauer-Herrmann and Niederreiter, Lemma 1, p. 270](https://matwbn.icm.edu.pl/ksiazki/aa/aa67/aa6736.pdf#page=2) for comparison. The main proof is independent of that statement.

### The Ford–Qian estimate in §4

Let $\rho_F(p)$ denote the number of roots of $F$ modulo $p$. The theorem [`ford_qian_explicit`](PrimeFactors/FordQianProof.lean) gives constants $b_F\in\mathbb R$, $c_F',D_F>0$, and $y_0\in\mathbb R$ such that for every real $y\ge y_0$,

$$
\left|\sum_{p\le y}\frac{\rho_F(p)}p-\log\log y-b_F\right|
\le D_F\exp\!\left(-c_F'\sqrt{\log y}\right).
$$

The sum runs over primes. The [proof of §4](PrimeFactors/FQPath.lean) uses this estimate, expressed as [`FordQian F`](PrimeFactors/FordQian.lean), to obtain both the limit in Proposition 2.1 and the weighted estimate $\sum_{p\le y}\rho_F(p)\log(p)/p=\log y+O_F(1)$.

The lemma [`seven_lower_of_means`](PrimeFactors/PointwiseProof.lean) gives a lower bound for the count in Theorem 1.1 divided by $X$. This bound tends to $7(d-1)\varepsilon_d$, which yields the stated $6(d-1)\varepsilon_d$ for sufficiently large $X$. The alternative proof also states the stronger lower bound on the limit inferior explicitly in [`main_seven_liminf`](PrimeFactors/Seven.lean).

## What the verification checks

1. `lake build` compiled 175 mathematical modules and the [top-level module](PrimeFactors.lean).
2. [Audit.lean](Audit.lean) confirmed that the proof of `theorem11` uses all 158 declarations selected for the dependency check. These include `ford_qian`, `prime_ideal_theorem`, `zero_free`, `bombieri_weil`, `lemma33`, `lemma34`, and `erdos_turan`. It also ruled out 13 declarations from other proof paths, including `weighted_prime_roots`, `norm_cube`, and `main_unconditional`. It checked the intermediate theorem and both alternative proofs separately.
3. The only axioms used across the project are `propext`, `Classical.choice`, and `Quot.sound`. The mathematical sources contain no `sorry`, `admit`, user-defined axioms, or `native_decide`. The [log](verification.txt) prints the hypotheses and conclusions alongside the axiom checks.
4. [Replay.lean](Replay.lean) rechecked **2,050 project declarations** in the Lean kernel, starting from an environment containing only external dependencies. This count includes definitions and automatically generated declarations. Two generated lemmas, `IsLocalization.integerNormalization.congr_simp` and `ZMod.instField.congr_simp`, were already present in the imported environment. The script checked that their declarations, including types and proofs, were identical before skipping duplicate registration.

The formalization covers the numbered results proved in the paper and the mathematics needed for their proofs. The historical results surveyed in the introduction and the full generality of all cited works are outside its scope. The [correspondence guide](Correspondence.md) explains how the formal statements match the paper.

## Attribution

Parts of the ideal class correspondence in [LandauClass.lean](PrimeFactors/LandauClass.lean) adapt code from mathlib's `NumberTheory/NumberField/Ideal/Asymptotics.lean`. The file retains the copyright notice, and the repository includes the [Apache 2.0 license](LICENSE-mathlib.txt).
