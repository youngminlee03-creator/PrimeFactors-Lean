import PrimeFactors.FordQian

/-!
# From a quantitative prime ideal theorem to the Ford–Qian estimate

The partial summation argument uses intervals of length at most one. Removing
the boundary term makes the change in the remainder on each interval bounded
by a constant times the decrease of the exponential error function.
-/

noncomputable section
namespace PrimeFactors
open Filter Real Finset

namespace ThetaPartial

private def theta (F : Polynomial ℤ) (x : ℝ) :=
  ∑ p ∈ primeThrough x, (rho F p : ℝ) * log p

private def unweighted (F : Polynomial ℤ) (x : ℝ) :=
  ∑ p ∈ primeThrough x, rootWeight F p

private def residual (F : Polynomial ℤ) (x : ℝ) :=
  unweighted F x - log (log x) - (theta F x - x) / (x * log x)

private def decay (a x : ℝ) := exp (-a * sqrt (log x))

private theorem log_band {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ log y - log x ∧ log y - log x ≤ (y-x)/x := by
  constructor
  · have h := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at h
    rw [sub_div, div_self hy.ne']
    linarith only [h]
  · rw [sub_div, div_self hx.ne', ← log_div hy.ne' hx.ne']
    exact log_le_sub_one_of_pos (div_pos hy hx)

private theorem log_log_band {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (y-x)/(y * log y) ≤ log (log y) - log (log x) ∧
      log (log y) - log (log x) ≤ (y-x)/(x * log x) := by
  have hx0 := zero_lt_one.trans hx
  have hy := hx.trans_le hxy
  obtain ⟨h₁,h₂⟩ := log_band hx0 (hx0.trans_le hxy)
  obtain ⟨h₃,h₄⟩ := log_band (log_pos hx) (log_pos hy)
  rw [← div_div, ← div_div]
  exact ⟨(div_le_div_of_nonneg_right h₁ (log_pos hy).le).trans h₃,
    h₄.trans (div_le_div_of_nonneg_right h₂ (log_pos hx).le)⟩

private theorem prime_band (F : Polynomial ℤ) {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (theta F y - theta F x) / (y * log y) ≤ unweighted F y - unweighted F x ∧
      unweighted F y - unweighted F x ≤ (theta F y - theta F x) / (x * log x) := by
  have hx0 := zero_lt_one.trans hx
  have hy0 := hx0.trans_le hxy
  have hs : primeThrough x ⊆ primeThrough y := by
    intro p hp
    obtain ⟨hpr, hp⟩ := (mem_primeThrough hx0.le).mp hp
    exact (mem_primeThrough hy0.le).mpr ⟨hpr, hp.trans hxy⟩
  have hw (p : ℕ) : 0 ≤ rootWeight F p := by unfold rootWeight; positivity
  have hid (p : ℕ) (hp : p.Prime) :
      (rho F p : ℝ) * log p = rootWeight F p * (p * log p) := by
    unfold rootWeight
    rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hp.pos).ne']
  have hl := log_pos hx
  have hr := log_pos (hx.trans_le hxy)
  unfold theta unweighted
  rw [div_le_iff₀ (mul_pos hy0 hr), le_div_iff₀ (mul_pos hx0 hl),
    ← sum_sdiff_eq_sub hs, ← sum_sdiff_eq_sub hs, sum_mul, sum_mul]
  constructor
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hpr, hp⟩ := (mem_primeThrough hy0.le).mp (mem_sdiff.mp hp).1
    rw [hid p hpr]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hp (log_le_log (Nat.cast_pos.mpr hpr.pos) hp)
        (log_nonneg (by exact_mod_cast hpr.one_le)) hy0.le) (hw p)
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    have hpr := ((mem_primeThrough hy0.le).mp hp).1
    have hxp : x ≤ p := le_of_not_ge fun he => hp' ((mem_primeThrough hx0.le).mpr ⟨hpr,he⟩)
    rw [hid p hpr]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hxp (log_le_log hx0 hxp) hl.le (Nat.cast_nonneg _)) (hw p)

private theorem residual_band {F : Polynomial ℤ} {x y M : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (h₁ : theta F y - x ≤ M) (h₂ : y - theta F x ≤ M) :
    |residual F y - residual F x| ≤ M * (1/(x * log x) - 1/(y * log y)) := by
  have hx0 := zero_lt_one.trans hx
  obtain ⟨hl,hu⟩ := prime_band F hx hxy
  obtain ⟨h₃,h₄⟩ := log_log_band hx hxy
  have hgap : 0 ≤ 1/(x * log x) - 1/(y * log y) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hx0 (log_pos hx))
      (mul_le_mul hxy (log_le_log hx0 hxy) (log_pos hx).le (hx0.trans_le hxy).le))
  have h₅ := mul_le_mul_of_nonneg_right h₁ hgap
  have h₆ := mul_le_mul_of_nonneg_right h₂ hgap
  rw [abs_sub_le_iff]
  unfold residual
  simp only [div_eq_mul_inv] at hl hu h₃ h₄ h₅ h₆ ⊢
  constructor
  · linarith only [hu,h₃,h₅]
  · linarith only [hl,h₄,h₆]

private theorem kernel_band {x y : ℝ} (hx : 0 < x) (hL : 1 ≤ log x)
    (hxy : x ≤ y) (hstep : log y - log x ≤ 1) :
    x * (1/(x * log x) - 1/(y * log y)) ≤ 6 * (√(log y) - √(log x)) := by
  have hy := hx.trans_le hxy
  have hlog := log_le_log hx hxy
  have hl := zero_lt_one.trans_le hL
  have hr := hl.trans_le hlog
  have h₀ := sub_nonneg.mpr hlog
  have h₁ := (log_band hx hy).1
  have h₂ := div_le_self h₀ (hL.trans hlog)
  have h₃ : √(log x) ≤ log x := sqrt_le_iff.mpr ⟨hl.le, by nlinarith⟩
  have h₄ : √(log y) ≤ log y := sqrt_le_iff.mpr ⟨hr.le, by nlinarith⟩
  have h₅ : √(log y) + √(log x) ≤ 3 * log x := by linarith
  have h₆ := sub_nonneg.mpr (sqrt_le_sqrt hlog)
  calc
    _ = ((log y - log x) / log y) / log x + ((y-x)/y) / log y := by field_simp; ring
    _ ≤ (log y - log x) / log x + (log y - log x) / log x := by
      exact add_le_add (div_le_div_of_nonneg_right h₂ hl.le)
        ((div_le_div_of_nonneg_right h₁ hr.le).trans (div_le_div_of_nonneg_left h₀ hl hlog))
    _ ≤ _ := by
      rw [← add_div, div_le_iff₀ hl]
      nlinarith only [mul_le_mul_of_nonneg_right h₅ h₆, sq_sqrt hl.le, sq_sqrt hr.le]

private theorem decay_antitone {x y a : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x ≤ y) :
    decay a y ≤ decay a x :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt (log_le_log hx hxy)) (by linarith))

private theorem decay_band {x y a : ℝ} (ha : 0 < a) (hx : 0 < x) (hL : 1 ≤ log x)
    (hxy : x ≤ y) (hstep : log y - log x ≤ 1) :
    decay a x * (√(log y) - √(log x)) ≤ (1+a)/a * (decay a x - decay a y) := by
  have hl := zero_lt_one.trans_le hL
  have hr := hl.trans_le (log_le_log hx hxy)
  have hδ : √(log y) - √(log x) ≤ 1 := by
    rw [sub_le_iff_le_add, sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [hstep, sq_sqrt hl.le, sqrt_nonneg (log x)]⟩
  have h₁ : (a * (√(log y) - √(log x)) + 1) * decay a y ≤ decay a x := by
    unfold decay
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have h₂ := mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr (decay_antitone ha hx hxy))
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ha.le]

private theorem decay_lower {x a : ℝ} (hx : 0 < x) (hL : a^2 ≤ log x) :
    1 ≤ x * decay a x := by
  have h := le_sqrt_of_sq_le hL
  have h₁ := mul_le_mul_of_nonneg_right h (sqrt_nonneg (log x))
  rw [← sq, sq_sqrt ((sq_nonneg a).trans hL)] at h₁
  unfold decay
  conv_rhs => lhs; rw [← exp_log hx]
  rw [← exp_add, one_le_exp_iff]
  linarith

private def radius (a C x : ℝ) := (1 + 2*C) * 6 * ((1+a)/a) * decay a x

private theorem local_step {F : Polynomial ℤ} {x y a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hx : 1 < x) (hL : 1 ≤ log x) (haL : a^2 ≤ log x)
    (hxy : x ≤ y) (hstep : y - x ≤ 1)
    (hex : |theta F x - x| ≤ C * x * decay a x)
    (hey : |theta F y - y| ≤ C * y * decay a y) :
    |residual F y - residual F x| ≤ radius a C x - radius a C y := by
  have hx0 := zero_lt_one.trans hx
  have hy0 := hx0.trans_le hxy
  have hexp : 0 < decay a x := exp_pos _
  have hlogstep := (log_band hx0 hy0).2.trans
    ((div_le_self (sub_nonneg.mpr hxy) hx.le).trans hstep)
  have hgap := hstep.trans (decay_lower hx0 haL)
  have hupper : C * y * decay a y ≤ C * (2*x) * decay a x :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hstep,hx]) hC.le)
      (decay_antitone ha hx0 hxy) (exp_pos _).le (by positivity)
  have h₁ : theta F y - x ≤ (1+2*C) * x * decay a x := by
    linarith only [hgap,(abs_le.mp hey).2,hupper]
  have h₂ : y - theta F x ≤ (1+2*C) * x * decay a x := by
    linarith only [hgap,(abs_le.mp hex).1,mul_nonneg (mul_nonneg hC.le hx0.le) hexp.le]
  calc
    _ ≤ _ := residual_band hx hxy h₁ h₂
    _ = (1+2*C) * decay a x * (x * (1/(x * log x) - 1/(y * log y))) := by ring
    _ ≤ (1+2*C) * decay a x * (6 * (√(log y) - √(log x))) :=
      mul_le_mul_of_nonneg_left (kernel_band hx0 hL hxy hlogstep) (by positivity)
    _ = (1+2*C) * 6 * (decay a x * (√(log y) - √(log x))) := by ring
    _ ≤ (1+2*C) * 6 * ((1+a)/a * (decay a x - decay a y)) :=
      mul_le_mul_of_nonneg_left (decay_band ha hx0 hL hxy hlogstep) (by positivity)
    _ = _ := by unfold radius; ring

private theorem telescope {F : Polynomial ℤ} {a C T : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hT : ∀ x, T ≤ x → 1 < x ∧ 1 ≤ log x ∧ a^2 ≤ log x ∧ |theta F x - x| ≤ C * x * decay a x)
    {x y : ℝ} (hx : T ≤ x) (hxy : x ≤ y) :
    |residual F y - residual F x| ≤ radius a C x - radius a C y := by
  have hstep {u v : ℝ} (hu : T ≤ u) (huv : u ≤ v) (hgap : v-u ≤ 1) :=
    local_step ha hC (hT u hu).1 (hT u hu).2.1 (hT u hu).2.2.1 huv hgap
      (hT u hu).2.2.2 (hT v (hu.trans huv)).2.2.2
  suffices ∀ n : ℕ, ∀ u : ℝ, T ≤ u → u ≤ y → y-u ≤ n →
      |residual F y - residual F u| ≤ radius a C u - radius a C y from
    this ⌈y-x⌉₊ x hx hxy (Nat.le_ceil _)
  intro n
  induction n with
  | zero =>
    intro u hu huy hspan
    exact hstep hu huy (by push_cast at hspan; linarith)
  | succ n ih =>
    intro u hu huy hspan
    rcases le_or_gt (y-u) 1 with h | h
    · exact hstep hu huy h
    have hleft := hstep (v := u+1) hu (by linarith) (by linarith)
    rw [Nat.cast_succ] at hspan
    have hright := ih (u+1) (by linarith) (by linarith) (by linarith)
    exact (abs_sub_le _ (residual F (u+1)) _).trans
      ((add_le_add hright hleft).trans_eq (by ring))

private theorem nested_intervals (T : ℝ) (f r : ℝ → ℝ)
    (hr : ∀ x, 0 ≤ r x)
    (hf : ∀ x y, T ≤ x → x ≤ y → |f y - f x| ≤ r x - r y) :
    ∃ b : ℝ, ∀ x, T ≤ x → |f x - b| ≤ r x := by
  let S := (fun x => f x - r x) '' Set.Ici T
  have hne : S.Nonempty := ⟨_,T,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hu (y : ℝ) (hy : T ≤ y) : ∀ z ∈ S, z ≤ f y + r y := by
    rintro _ ⟨x,hx,rfl⟩
    change T ≤ x at hx
    rcases le_total x y with h | h
    · linarith only [(abs_sub_le_iff.mp (hf x y hx h)).2, hr y]
    · linarith only [(abs_sub_le_iff.mp (hf y x hy h)).1, hr x]
  have hb : BddAbove S := ⟨_,hu T le_rfl⟩
  refine ⟨sSup S,?_⟩
  intro x hx
  have hl := le_csSup hb (show f x - r x ∈ S from ⟨x,hx,rfl⟩)
  have hh := csSup_le hne (hu x hx)
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hl,hh]

end ThetaPartial

open ThetaPartial

/-- A prime-root Chebyshev estimate with classical exponential decay implies
the corresponding reciprocal-prime estimate, retaining the exponent. -/
theorem fordQian_of_theta_exp {F : Polynomial ℤ}
    (h : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ p ∈ primeThrough x, (rho F p : ℝ) * log p) - x| ≤ C * x * exp (-a * sqrt (log x))) :
    FordQian F := by
  obtain ⟨a,C,ha,hC,h⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_log_atTop.eventually_ge_atTop 1).and
      ((tendsto_log_atTop.eventually_ge_atTop (a^2)).and h)))
  obtain ⟨b,hb⟩ := nested_intervals T (residual F) (radius a C)
    (fun x => by unfold radius decay; positivity)
    (fun _ _ hx hxy => telescope ha hC hT hx hxy)
  refine ⟨b,a,(1+2*C) * 6 * ((1+a)/a) + C,ha,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with x hx
  obtain ⟨hx₁,hL,_,he⟩ := hT x hx
  have hx₀ := zero_lt_one.trans hx₁
  have hl := log_pos hx₁
  have herr : |(theta F x - x) / (x * log x)| ≤ C * decay a x := by
    rw [abs_div, abs_of_pos (mul_pos hx₀ hl), div_le_iff₀ (mul_pos hx₀ hl)]
    apply he.trans
    change C * x * decay a x ≤ _
    have ha₀ : 0 < decay a x := exp_pos _
    linarith only [le_mul_of_one_le_right (mul_nonneg (mul_nonneg hC.le hx₀.le) ha₀.le) hL]
  rw [add_mul]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (hb x hx) herr))
  unfold ThetaPartial.residual unweighted
  congr 1
  ring

/-- In particular, a power saving in the prime-root Chebyshev estimate suffices. -/
theorem fordQian_of_theta_power {F : Polynomial ℤ}
    (h : ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ p ∈ primeThrough x, (rho F p : ℝ) * log p) - x| ≤ C * x ^ (1 - a)) :
    FordQian F := by
  obtain ⟨a,C,ha,_,hC,h⟩ := h
  refine fordQian_of_theta_exp ⟨a,C,ha,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with x he hx hl
  refine he.trans ?_
  rw [mul_assoc, rpow_def_of_pos hx]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  conv_rhs => lhs; rw [← exp_log hx]
  rw [← exp_add, exp_le_exp]
  have hs : √(log x) ≤ log x := sqrt_le_iff.mpr ⟨zero_le_one.trans hl, by nlinarith⟩
  linarith only [mul_le_mul_of_nonneg_left hs ha.le]

end PrimeFactors
