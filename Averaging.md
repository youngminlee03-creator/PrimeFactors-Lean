# An averaged proof of the exponential sum estimate

This note covers the alternative proof in [Unconditional.lean](PrimeFactors/Unconditional.lean), exported as `theorem11_averaged`. The main proof `theorem11` uses the [pointwise Bombieri–Weil estimate](PrimeFactors/BombieriWeil.lean) in [Lemma 3.3](PrimeFactors/Original.lean).

Use the notation of the manuscript and put
$$
S=d^2+d+2,\qquad w=d(d-1)+2,\qquad K=2w-1,\qquad
\delta=(80S\,4^w)^{-1},\qquad \eta=4S\delta.
$$
Fix an occupied rectangle and a frequency $1\le h\le B^\eta$. Fix one row $(u,j)$ in Lemma 3.2. All constants below are uniform in that choice. Write $b=aD>0$ with the sign convention of the manuscript. The project also treats negative leading coefficients by adjusting the signs of $D$ and $g$.

For each right index $(Q,r)$, write $V_{Q,r}$ as a product of local factors by the Chinese remainder theorem. For $q\mid Q$ the factor is
$$
W_{Q,r,q}(t)=
\begin{cases}
e_q\!\left(\dfrac{hj(br-g(-t))}{(Q/q)b\,m_u(t)}\right), & q\nmid m_u(t),\\
0,& q\mid m_u(t).
\end{cases}
$$
Here $Q$ is squarefree, has $w$ prime factors and is coprime to $b$. Each $q$ lies between $B^{1/2-\delta}$ and $B^{1/2+\delta}$, by the ranges of $B$ and $q$. The number of pairs with a fixed modulus is at most $d^w$, and $Q\le 2Y$. Also $Y\ge B^{(w-1)/2}\ge B^{1.04}$.

## 1. An average over scalar multiples

For $W=W_{Q,r,q}$ and $v\in\mathbb Z$ set $\Delta_v W(t)=W(t+v)\overline{W(t)}$. Define
$$
M_k(W)=
\sum_{v_1,\ldots,v_k\in\mathbb F_q^\times}
\left|\sum_{t\bmod q}\Delta_{v_k}\cdots\Delta_{v_1} W(t)\right|.
$$
For $k=0$ this is the modulus of the complete sum. We claim that
$$
\sum_{\lambda=1}^{q-1} M_k(W^\lambda)
  \le L q^{k+3/2},\qquad L=(d-1)2^K,\qquad 0\le k\le K.
$$
Take $X$ sufficiently large that $q>L$ and that the splitting and interpolation identities of Lemma 3.3 hold. Fix a tuple of shifts. Outside the union of the excluded translates, the differenced function equals $\psi(f(t))$ for a nontrivial additive character $\psi$ of $\mathbb F_q$. On the excluded set the function is zero. The initial phase has $d-1$ simple poles, since the numerator cancels exactly the distinguished root. At each step the new poles lie in the union of two translates of the old set. A nonempty set of fewer than $q$ poles cannot be invariant under a nonzero translation, whose orbits have size $q$. Thus at least one pole remains, and there are at most $(d-1)2^k$. The coefficients obtained by clearing the simple fractions are fixed by Frobenius. Consequently $f=A/B_0$ for coprime polynomials over $\mathbb F_q$ with
$$
\deg A < \deg B_0\le L.
$$
All poles are excluded. Further exclusions have no effect on the following upper bound. On the allowed set $T$, each value $y$ of $f$ has at most $L$ preimages, since $A-yB_0$ is nonzero. By orthogonality,
$$
\sum_{\lambda=0}^{q-1}
\left|\sum_{t\in T}\psi(f(t))^\lambda\right|^2
=q\,\#\{(t,t')\in T^2:f(t)=f(t')\}
\le Lq^2.
$$
The term at $\lambda=0$ is used only on $T$. For positive $\lambda$, taking powers commutes with each multiplicative difference and preserves every excluded zero. Cauchy–Schwarz bounds the sum of absolute values over nonzero scalars by $\sqrt L q^{3/2}\le Lq^{3/2}$. Summing over at most $q^k$ tuples proves the claim.

See [ScalarOrthogonality](PrimeFactors/ScalarOrthogonality.lean), [ScalarPoles](PrimeFactors/ScalarPoles.lean) and [ScalarMass](PrimeFactors/ScalarMass.lean).

## 2. Counting the exceptional right indices

Call a factor good if $M_k(W)\le q^{k+3/4}$ for every $0\le k\le K$. By the preceding estimate the number of $\lambda\in\mathbb F_q^\times$ for which $W^\lambda$ fails this test is at most $(K+1)Lq^{3/4}$.

For a fixed $q$ and a fixed residue $r\bmod q$, choose one occurring reference pair $(Q_0,r_0)$ if there is any. For every other pair with this residue the corresponding factor is the power of the reference factor with exponent
$$
\lambda\equiv (Q_0/q)(Q/q)^{-1}\pmod q,\qquad 1\le\lambda\le q-1.
$$
Squarefreeness makes both cofactors units. Since the map from the cofactor residue to $\lambda$ is injective and $F$ has at most $d$ roots modulo $q$, at most $d(K+1)Lq^{3/4}$ residues of $Q/q\bmod q$ can give a bad factor.

For each such residue there are at most $1+2Y/q^2\le 3Y/q^2$ choices of $Q$. Restoring the at most $d^w$ roots at each $Q$ and summing over $q$ gives
$$
\#\{(Q,r):\text{some factor is bad}\}
\ll_d Y B^{0.52}(B^{0.48})^{-5/4}=Y B^{-0.08}\,O_d(1).
$$
This estimate is taken over a whole row before splitting into classes modulo $b$. Each pair occurs in only one class. The triangle inequality bounds its total exceptional contribution by $O_d(BY B^{-0.08})$ per row.

See [ScalarCount](PrimeFactors/ScalarCount.lean), [LocalScalar](PrimeFactors/LocalScalar.lean), [BadModuli](PrimeFactors/BadModuli.lean) and [Exceptional](PrimeFactors/Exceptional.lean).

## 3. Averaging through the differencing steps

Take good indices $(Q,r),(Q',r')$ with $Q\ne Q'$. Choose $q\mid Q$ with $q\nmid Q'$, which exists because both squarefree moduli have $w$ factors. Their correlation has integrand $W(t)\prod_{i=1}^k U_i(t)$ where $W=W_{Q,r,q}$ is good and each $U_i$ is bounded by one and periodic of period $q_i$ coprime to $q$. Keeping repeated periods as separate factors is harmless, and $k\le K$.

Set $H=\lfloor B^{1/2-2\delta}\rfloor$. Then $1\le H<q$ and $Hq_i\le B$. The averaged van der Corput inequality for any subinterval $J\subseteq\mathcal I$ is
$$
\left(\frac{|\sum_{t\in J}U_i(t)V(t)|}{B}\right)^2
\ll H^{-1}+
\frac1H\sum_{a=1}^{H}
\frac{|\sum_{t\in J\cap(J-aq_i)}\Delta_{aq_i} V(t)|}{B}.
$$
Indeed, average $H$ translates by multiples of $q_i$, then apply Cauchy–Schwarz to a set of size $O(B)$. The diagonal contributes $O(1/H)$ and each positive difference of translate indices has multiplicity at most $H$.

Writing $Z$ for the sum on $\mathcal I$ of the original correlation integrand, iteration gives
$$
\left(\frac{|Z|}{B}\right)^{2^k}
\ll_k \frac1H+\frac qB+\frac{M_k(W)}{qH^k}.
$$
For $k=0$, split the interval into complete periods and a remainder of length less than $q$, using $|\mathcal I|\le 5B$. For the induction step raise the one-step bound to $2^{k-1}$ and apply convexity to the average. The other factors retain their periods and modulus bounds. The map $a\mapsto aq_i\bmod q$ is injective on $1,\ldots,H$ with nonzero image, so the sum of the mass terms in the induction hypothesis is bounded by $M_k(W)$. This is why a full average over nonzero shifts suffices.

Since $W$ is good and $q/H\le 2 B^{3\delta}$,
$$
\frac{M_k(W)}{qH^k}\le(q/H)^k q^{-1/4}
\le 2^k B^{3k\delta-(1/2-\delta)/4}
\le 2^k B^{-1/10}.
$$
The last inequality follows from $k\le 2w-1$ and $\delta=1/(80S4^w)$. The other two terms are also $O(B^{-1/10})$. Since $1/(10\cdot 2^K)=16S\delta$, we obtain $|Z|\ll_d B^{1-16S\delta}$ for all pairs of good indices with distinct moduli.

See [AvgIteration](PrimeFactors/AvgIteration.lean), [AvgDecay](PrimeFactors/AvgDecay.lean) and [LightCRT](PrimeFactors/LightCRT.lean).

## 4. Completing the row sum

For the good indices let $N_s$ be the count in class $s\bmod b$. Cauchy–Schwarz in $t$, the bound $d^w$ on multiplicity for equal moduli, and the preceding estimate bound the contribution of this class by
$$
O_d\!\left(B\sqrt{N_s}+ B^{1-8S\delta}N_s\right).
$$
Now $\sum_s N_s\ll_d Y$, $\sum_s\sqrt{N_s}\ll_d\sqrt{bY}$ and $b\ll_F Y/B^{1/2}$. Adding the exceptional contribution gives a bound per row of
$$
O_F\!\left(BY\left(B^{-1/4}+B^{-8S\delta}+B^{-0.08}\right)\right)
= O_F(B^{1-\eta}Y).
$$
Here $\eta=4S\delta\le 1/20$. Summing over $O_F(B^{d-1})$ rows and including the $O_F(B^{d-0.48}Y)$ error of Lemma 3.2 proves the required $O_F(B^{d-\eta}Y)$ estimate.

See [LightRow](PrimeFactors/LightRow.lean) and [Unconditional](PrimeFactors/Unconditional.lean). The formal proof proceeds to Proposition 2.1 and Theorem 1.1 without a pointwise character-sum hypothesis.

