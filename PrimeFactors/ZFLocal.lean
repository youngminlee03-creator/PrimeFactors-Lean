import PrimeFactors.ZFRegular

/-!
# Local control of the logarithmic derivative in the presence of zeros

Dividing by one linear factor and multiplying by twice the inner radius
does not increase the boundary bound on the outer circle. Each such step
at least doubles the modulus at the centre. This supplies a finite budget
for the number of factors, with multiplicity.
-/

noncomputable section
namespace PrimeFactors.ZF
open Metric Set Complex

variable {f g : ℂ → ℂ} {c z ρ : ℂ} {r M A : ℝ}

theorem extract_zero (hr : 0 < r) (hd : DifferentiableOn ℂ f (closedBall c (4*r)))
    (hb : ∀ x ∈ closedBall c (4*r), ‖f x‖ ≤ M) (hρ : ρ ∈ ball c r) (hz : f ρ = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall c (4*r)) ∧
      (∀ x ∈ closedBall c (4*r), ‖g x‖ ≤ M) ∧
      2 * ‖f c‖ ≤ ‖g c‖ ∧ ∀ x, (x-ρ) * g x = ((2*r : ℝ) : ℂ) * f x := by
  have hr' : 0 < 4*r := by positivity
  have hρ' : dist ρ c < r := mem_ball.mp hρ
  have hin : ρ ∈ ball c (4*r) := mem_ball.mpr (by linarith)
  let g := fun x => ((2*r : ℝ) : ℂ) * dslope f ρ x
  have hg : DifferentiableOn ℂ g (closedBall c (4*r)) :=
    ((differentiableOn_dslope (closedBall_mem_nhds_of_mem hin)).mpr hd).const_mul _
  have he (x : ℂ) : (x-ρ) * g x = ((2*r : ℝ) : ℂ) * f x := by
    dsimp [g]
    have h := sub_smul_dslope f ρ x
    rw [smul_eq_mul, hz, sub_zero] at h
    rw [mul_left_comm, h]
  have hnorm (x : ℂ) : dist x ρ * ‖g x‖ = 2 * r * ‖f x‖ := by
    have h := congrArg norm (he x)
    rw [norm_mul (x-ρ) (g x), norm_mul _ (f x), norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm] at h
    exact h
  refine ⟨g,hg,?_,?_,he⟩
  · have hgc : DiffContOnCl ℂ g (ball c (4*r)) :=
      DifferentiableOn.diffContOnCl (by rw [closure_ball c hr'.ne']; exact hg)
    intro x hx
    rw [← closure_ball c hr'.ne'] at hx
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hgc ?_ hx
    intro y hy
    rw [frontier_ball c hr'.ne', mem_sphere] at hy
    have hdist : 2*r ≤ dist y ρ := by linarith [dist_triangle y ρ c]
    apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
    refine (mul_le_mul_of_nonneg_right hdist (norm_nonneg _)).trans ?_
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (hb y (mem_closedBall.mpr hy.le)) (by positivity)
  · apply le_of_mul_le_mul_left _ hr
    rw [mul_left_comm, ← mul_assoc, ← hnorm]
    exact mul_le_mul_of_nonneg_right (by rw [dist_comm]; exact hρ'.le) (norm_nonneg _)

private theorem extracted_log {b : ℂ} (hb : b ≠ 0) (he : ∀ x, (x-ρ) * g x = b * f x)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (hz : f z ≠ 0) :
    deriv f z / f z = 1 / (z-ρ) + deriv g z / g z := by
  have hmul : (z-ρ) * g z ≠ 0 := (he z).symm ▸ mul_ne_zero hb hz
  obtain ⟨hzρ,hgz⟩ := mul_ne_zero_iff.mp hmul
  have hder := congrArg (fun u : ℂ → ℂ => deriv u z) (funext he)
  have hl := ((hasDerivAt_id' z).sub_const ρ).mul hg.hasDerivAt
  change deriv ((fun x => x - ρ) * g) z = deriv (fun x => b * f x) z at hder
  rw [hl.deriv, deriv_const_mul b hf, one_mul] at hder
  rw [← mul_div_mul_left _ _ hb, ← he z, ← hder]
  field_simp

/-- The real part detects a prescribed zero. The norm estimate applies
where every zero in the disc is at distance at least u. -/
structure Control (f : ℂ → ℂ) (c : ℂ) (r E N : ℝ) : Prop where
  base : ∀ z : ℂ, dist z c ≤ r/2 → 1 < z.re → -E ≤ (deriv f z / f z).re
  root : ∀ ρ ∈ ball c r, f ρ = 0 → ∀ z : ℂ, dist z c ≤ r/2 → 1 < z.re →
    (1 / (z-ρ)).re - E ≤ (deriv f z / f z).re
  bound : ∀ z : ℂ, dist z c ≤ r/2 → ∀ u : ℝ, 0 < u →
    (∀ ρ ∈ ball c r, f ρ = 0 → u ≤ dist z ρ) →
    f z ≠ 0 ∧ ‖deriv f z / f z‖ ≤ E + N / u

private theorem control_empty {N : ℝ} (hN : 0 ≤ N) (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (closedBall c (4*r))) (ha : 0 < A)
    (hb : ∀ x ∈ closedBall c (4*r), ‖f x‖ ≤ M) (hg : M < ‖f c‖ * Real.exp A)
    (hne : ∀ x ∈ ball c r, f x ≠ 0) :
    Control f c r (4 * A * r / (r/4)^2) N := by
  have hsub : ball c r ⊆ closedBall c (4*r) :=
    fun x hx => mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  have h (z : ℂ) (hz : dist z c ≤ r/2) := regular_bound (hd.mono hsub) hne ha
    (fun x hx => (hb x (hsub hx)).trans_lt hg) (show 0 < r/4 by positivity)
    (z := z) (by linarith)
  constructor
  · intro z hz _
    exact (abs_le.mp ((abs_re_le_norm _).trans (h z hz))).1
  · intro ρ hρ hzero
    exact (hne ρ hρ hzero).elim
  · intro z hz u hu _
    exact ⟨hne z (mem_ball.mpr (by linarith)), le_add_of_le_of_nonneg (h z hz)
      (div_nonneg hN hu.le)⟩

private theorem control_insert {E N : ℝ} {b : ℂ} (hb : b ≠ 0) (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (closedBall c (4*r)))
    (hg : DifferentiableOn ℂ g (closedBall c (4*r)))
    (hright : ∀ x ∈ ball c r, f x = 0 → x.re ≤ 1)
    (hρ : ρ ∈ ball c r) (hzero : f ρ = 0) (he : ∀ x, (x-ρ) * g x = b * f x)
    (h : Control g c r E N) : Control f c r E (N+1) := by
  have hlog (z : ℂ) (hz : dist z c ≤ r/2) (hnz : f z ≠ 0) :
      deriv f z / f z = 1/(z-ρ) + deriv g z / g z := by
    have hz' : z ∈ ball c (4*r) := mem_ball.mpr (by linarith)
    exact extracted_log hb he (hd.differentiableAt (closedBall_mem_nhds_of_mem hz'))
      (hg.differentiableAt (closedBall_mem_nhds_of_mem hz')) hnz
  have hpos (z : ℂ) (hz : 1 < z.re) : 0 ≤ (1 / (z-ρ)).re := by
    rw [one_div, inv_re, sub_re]
    exact div_nonneg (sub_nonneg.mpr ((hright _ hρ hzero).trans hz.le)) (normSq_nonneg _)
  have hne (z : ℂ) (hz : dist z c ≤ r/2) (hzr : 1 < z.re) : f z ≠ 0 :=
    fun he => hzr.not_ge (hright _ (mem_ball.mpr (by linarith)) he)
  constructor
  · intro z hz hzr
    rw [hlog z hz (hne z hz hzr), add_re]
    exact le_add_of_nonneg_of_le (hpos z hzr) (h.base z hz hzr)
  · intro x hx hzero' z hz hzr
    rw [hlog z hz (hne z hz hzr), add_re]
    by_cases heq : x = ρ
    · rw [heq, sub_eq_add_neg]
      exact add_le_add le_rfl (h.base z hz hzr)
    · have hxg : g x = 0 := (mul_eq_zero.mp (show (x-ρ) * g x = 0 by
        rw [he, hzero', mul_zero])).resolve_left (sub_ne_zero.mpr heq)
      exact le_add_of_nonneg_of_le (hpos z hzr) (h.root x hx hxg z hz hzr)
  · intro z hz u hu hsep
    have hz' : z ∈ ball c r := mem_ball.mpr (by linarith)
    have hnf : f z ≠ 0 := fun hf => hu.not_ge (by simpa using hsep z hz' hf)
    have hsep' (x : ℂ) (hx : x ∈ ball c r) (hzero' : g x = 0) : u ≤ dist z x := by
      apply hsep x hx
      exact (mul_eq_zero.mp (show b * f x = 0 by rw [← he, hzero', mul_zero])).resolve_left hb
    have hinv : ‖1 / (z-ρ)‖ ≤ 1 / u := by
      rw [norm_div, norm_one, ← dist_eq_norm]
      exact one_div_le_one_div_of_le hu (hsep ρ hρ hzero)
    refine ⟨hnf,?_⟩
    rw [hlog _ hz hnf]
    exact (norm_add_le _ _).trans ((add_le_add hinv (h.bound z hz u hu hsep').2).trans_eq
      (by ring))

/-- A local approximation estimate that counts the linear factors
implicitly by the number of centre doublings still available. -/
theorem local_control (hr : 0 < r) (ha : 0 < A) (n : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall c (4*r)))
    (hb : ∀ x ∈ closedBall c (4*r), ‖f x‖ ≤ M)
    (hright : ∀ x ∈ ball c r, f x = 0 → x.re ≤ 1)
    (hg : M < ‖f c‖ * Real.exp A) (hn : M < ‖f c‖ * 2^n) :
    Control f c r (4 * A * r / (r/4)^2) n := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, mul_one] at hn
    exact (hn.not_ge (hb c (mem_closedBall_self (by positivity)))).elim
  | succ n ih =>
    by_cases hne : ∀ x ∈ ball c r, f x ≠ 0
    · exact control_empty (by positivity) hr hd ha hb hg hne
    push Not at hne
    obtain ⟨ρ,hρ,hzero⟩ := hne
    obtain ⟨g,hgd,hgb,hgc,he⟩ := extract_zero hr hd hb hρ hzero
    have h2 : ((2*r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    rw [Nat.cast_succ]
    refine control_insert h2 hr hd hgd hright hρ hzero he (ih hgd hgb ?_ ?_ ?_)
    · intro x hx hxg
      exact hright _ hx ((mul_eq_zero.mp (show ((2*r : ℝ) : ℂ) * f x = 0 by
        rw [← he, hxg, mul_zero])).resolve_left h2)
    · refine hg.trans_le (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      linarith [norm_nonneg (f c)]
    · rw [pow_succ, ← mul_assoc, mul_comm _ 2, ← mul_assoc] at hn
      exact hn.trans_le (mul_le_mul_of_nonneg_right hgc (by positivity))

end PrimeFactors.ZF
