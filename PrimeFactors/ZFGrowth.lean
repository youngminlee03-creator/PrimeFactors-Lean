import PrimeFactors.ZFLocal

/-! Uniform logarithmic control on discs along vertical lines. -/

noncomputable section
namespace PrimeFactors.ZF
open Metric Set Filter Complex

variable {H : ℂ → ℂ} {a σ R r : ℝ}

def pt (σ t : ℝ) : ℂ := σ + t * I

@[simp] theorem pt_re (σ t : ℝ) : (pt σ t).re = σ := by simp [pt]
@[simp] theorem pt_im (σ t : ℝ) : (pt σ t).im = t := by simp [pt]
@[simp] theorem pt_zero (σ : ℝ) : pt σ 0 = (σ : ℂ) := by simp [pt]
@[simp] theorem pt_eta (s : ℂ) : pt s.re s.im = s := re_add_im s

@[simp] theorem dist_pt (σ τ t : ℝ) : dist (pt σ t) (pt τ t) = |σ-τ| := by
  rw [dist_eq_norm, pt, pt, add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs]

theorem dist_pt_im (s : ℂ) (σ : ℝ) : dist s (pt σ s.im) = |s.re-σ| := by
  simpa only [pt_eta] using dist_pt s.re σ s.im

theorem dist_re_le (x y : ℂ) : |x.re - y.re| ≤ dist x y := by
  rw [dist_eq_norm, ← sub_re]
  exact abs_re_le_norm _

theorem dist_im_le (x y : ℂ) : |x.im - y.im| ≤ dist x y := by
  rw [dist_eq_norm, ← sub_im]
  exact abs_im_le_norm _

theorem disk_growth (h : ZFInput H a) (hσ : 1 < σ) (hσ' : σ ≤ 2)
    (hR : R ≤ 1) (hr : 1-a < σ-R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ 4*T →
      let c := pt σ t
      DifferentiableOn ℂ H (closedBall c R) ∧
      ∃ M : ℝ, (∀ x ∈ closedBall c R, ‖H x‖ ≤ M) ∧
        M < ‖H c‖ * Real.exp (D * Real.log T) := by
  obtain ⟨C,hC,hgrowth⟩ := h.growth
  obtain ⟨m,hm,hmin⟩ := h.lower σ hσ
  have hc := zero_lt_one.trans_le hC
  refine ⟨1+2*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (6 : ℝ), eventually_gt_atTop (C / m)] with T ht ht'
  have ht0 : 0 < T := by linarith
  intro t hu
  let c := pt σ t
  have hcx (x : ℂ) (hx : x ∈ closedBall c R) : 1 - a < x.re ∧ x.re ≤ 4 := by
    have hxd := abs_le.mp ((dist_re_le x c).trans (mem_closedBall.mp hx))
    rw [show c.re = σ from pt_re _ _] at hxd
    constructor <;> linarith
  refine ⟨fun x hx => (h.hol x (hcx x hx).1).differentiableWithinAt,
    C * Real.exp (2 * C * Real.log T), ?_, ?_⟩
  · intro x hx
    refine (hgrowth x (hcx x hx).1 (hcx x hx).2).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    have hcn : ‖c‖ ≤ 2 + 4*T := by
      refine (norm_le_abs_re_add_abs_im c).trans ?_
      simp only [c, pt_re, pt_im, abs_of_pos (zero_lt_one.trans hσ)]
      exact add_le_add hσ' hu
    have hxn : ‖x‖ + 2 ≤ T ^ 2 := by
      have hnorm := norm_le_norm_sub_add x c
      rw [← dist_eq_norm] at hnorm
      nlinarith [mem_closedBall.mp hx]
    refine (Real.rpow_le_rpow (by positivity) hxn hc.le).trans_eq ?_
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    push_cast
    congr 1
    ring
  · have hmt := (div_lt_iff₀ hm).mp ht'
    have hmt' : C < ‖H c‖ * T := hmt.trans_le (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hmin c (pt_re _ _)) ht0.le)
    rw [add_mul, one_mul, Real.exp_add, Real.exp_log ht0, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hmt' (Real.exp_pos _)

private theorem Control.mono {c : ℂ} {E N V : ℝ}
    (h : Control H c r E N) (he : E ≤ V) (hn : N ≤ V) : Control H c r V V := by
  refine ⟨fun z hz hr => (neg_le_neg he).trans (h.base z hz hr),
    fun ρ hρ hzero z hz hr => ?_, fun z hz u hu hs => ?_⟩
  · exact (sub_le_sub_left he _).trans (h.root ρ hρ hzero z hz hr)
  · obtain ⟨hne, hlog⟩ := h.bound z hz u hu hs
    exact ⟨hne, hlog.trans (add_le_add he (div_le_div_of_nonneg_right hn hu.le))⟩

/-- A fixed small disc straddles the boundary of absolute convergence.
Its logarithmic derivative error and zero count are both O(log T). -/
theorem vertical_control (h : ZFInput H a) :
    ∃ r K : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < K ∧
      ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ 4*T →
        let V := K * Real.log T
        Control H (pt (1+r/4) t) r V V := by
  let r := min (a/8) (1/8)
  have hr : 0 < r := lt_min (by linarith [h.ha]) (by norm_num)
  have hr' : r ≤ 1/8 := min_le_right _ _
  have hra : r ≤ a/8 := min_le_left _ _
  obtain ⟨D,hD,hg⟩ := disk_growth (σ := 1+r/4) (R := 4*r) h (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K := 4 * D * r / (r/4)^2 + (D / Real.log 2 + 1)
  refine ⟨r,K,hr,by linarith,by unfold K; positivity,?_⟩
  filter_upwards [hg, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL
  have hl := zero_lt_one.trans_le hL
  intro t ht
  let c := pt (1+r/4) t
  let A := D * Real.log T
  let n := ⌈A / Real.log 2⌉₊
  obtain ⟨hd,M,hb,hM⟩ := hT t ht
  have hn : Real.exp A ≤ (2:ℝ)^n := by
    have hn' := (div_le_iff₀ h2).mp (Nat.le_ceil (A / Real.log 2))
    refine (Real.exp_le_exp.mpr hn').trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have hcontrol := local_control hr (show 0 < A by unfold A; positivity) n hd hb
    (fun x _ he => le_of_not_gt fun hgt => h.right x hgt he) hM
    (hM.trans_le (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  refine hcontrol.mono ?_ ?_
  · unfold K A
    rw [add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · have hn' := Nat.ceil_lt_add_one (show 0 ≤ A / Real.log 2 by unfold A; positivity)
    refine hn'.le.trans ?_
    unfold K A
    rw [add_mul]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add le_rfl hL

/-- To the right of any fixed line σ>1 there are no zeros to remove. -/
theorem right_bound (h : ZFInput H a) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, 1 + r/4 ≤ s.re →
      s.re ≤ 2 → |s.im| ≤ T → ‖deriv H s / H s‖ ≤ K * Real.log T := by
  obtain ⟨D,hD,hg⟩ := disk_growth (σ := 2) (R := 1) h one_lt_two le_rfl le_rfl
    (by linarith [h.ha])
  refine ⟨4 * D / (r/8)^2, by positivity,?_⟩
  filter_upwards [hg,eventually_gt_atTop (1:ℝ)] with T hT ht
  intro s hs hs' hi
  have hlog := Real.log_pos ht
  let c := pt 2 s.im
  obtain ⟨hd,M,hb,hM⟩ := hT s.im (by linarith)
  have hne (x : ℂ) (hx : x ∈ ball c 1) : H x ≠ 0 := by
    have hxr := abs_lt.mp ((dist_re_le x c).trans_lt (mem_ball.mp hx))
    rw [show c.re = 2 from pt_re _ _] at hxr
    exact h.right x (by linarith)
  have hz : dist s c + 2*(r/8) ≤ 1 := by
    rw [dist_pt_im, abs_of_nonpos (sub_nonpos.mpr hs')]
    linarith
  exact (regular_bound (hd.mono ball_subset_closedBall) hne (mul_pos hD hlog)
    (fun x hx => (hb x (ball_subset_closedBall hx)).trans_lt hM)
    (by positivity) hz).trans_eq (by ring)

end PrimeFactors.ZF
