import PrimeFactors.Scales

/-!
# Recovering the unweighted prime-root sum

Subtract the weighted remainder divided by log x from the unweighted
remainder. On intervals of logarithmic length at most one, the change in
this corrected quantity is bounded by a constant times the decrease in
1/log x. This bound telescopes over consecutive intervals and yields a
single limiting constant with a quantitative error.
-/

noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

private def reverseSum (F : Polynomial ℤ) (x : ℝ) :=
  ∑ p ∈ primeThrough x, rootWeight F p

private def reverseWeighted (F : Polynomial ℤ) (x : ℝ) :=
  ∑ p ∈ primeThrough x, rootWeight F p * log p

private def correctedSum (F : Polynomial ℤ) (x : ℝ) :=
  reverseSum F x - log (log x) - (reverseWeighted F x - log x) / log x

private theorem reverse_band (F : Polynomial ℤ) {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (reverseWeighted F y - reverseWeighted F x) / log y ≤ reverseSum F y - reverseSum F x ∧
      reverseSum F y - reverseSum F x ≤ (reverseWeighted F y - reverseWeighted F x) / log x := by
  have hx0 := zero_lt_one.trans hx
  have hy0 := hx0.trans_le hxy
  have hs : primeThrough x ⊆ primeThrough y := by
    intro p hp
    obtain ⟨hpr,hp⟩ := (mem_primeThrough hx0.le).mp hp
    exact (mem_primeThrough hy0.le).mpr ⟨hpr,hp.trans hxy⟩
  have hw (p : ℕ) : 0 ≤ rootWeight F p := by unfold rootWeight; positivity
  unfold reverseWeighted reverseSum
  rw [div_le_iff₀ (log_pos (hx.trans_le hxy)), le_div_iff₀ (log_pos hx),
    ← sum_sdiff_eq_sub hs, ← sum_sdiff_eq_sub hs, sum_mul, sum_mul]
  constructor
  · refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw p)
    obtain ⟨hpr,hp⟩ := (mem_primeThrough hy0.le).mp (mem_sdiff.mp hp).1
    exact log_le_log (Nat.cast_pos.mpr hpr.pos) hp
  · refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (log_le_log hx0 ?_) (hw p)
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    have hpr := ((mem_primeThrough hy0.le).mp hp).1
    exact le_of_not_ge fun he => hp' ((mem_primeThrough hx0.le).mpr ⟨hpr,he⟩)

private theorem reverse_log_band {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ log b - log a ∧ log b - log a ≤ (b-a)/a := by
  constructor
  · have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    rw [sub_div, div_self hb.ne']
    linarith only [h]
  · rw [sub_div, div_self ha.ne', ← log_div hb.ne' ha.ne']
    exact log_le_sub_one_of_pos (div_pos hb ha)

private theorem reverse_step {F : Polynomial ℤ} {x y A : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (hspan : log y - log x ≤ 1)
    (hex : |reverseWeighted F x - log x| ≤ A) (hey : |reverseWeighted F y - log y| ≤ A) :
    |correctedSum F y - correctedSum F x| ≤ (1+A)/log x - (1+A)/log y := by
  obtain ⟨hl,hu⟩ := reverse_band F hx hxy
  obtain ⟨h₁,h₂⟩ := reverse_log_band (log_pos hx) (log_pos (hx.trans_le hxy))
  have hgap : 0 ≤ 1/log x - 1/log y :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (log_pos hx) (log_le_log (zero_lt_one.trans hx) hxy))
  have hup : reverseWeighted F y - log x ≤ 1+A := by linarith only [hspan,(abs_le.mp hey).2]
  have hlo : log y - reverseWeighted F x ≤ 1+A := by linarith only [hspan,(abs_le.mp hex).1]
  have h₃ := mul_le_mul_of_nonneg_right hup hgap
  have h₄ := mul_le_mul_of_nonneg_right hlo hgap
  rw [abs_sub_le_iff]
  unfold correctedSum
  simp only [div_eq_mul_inv] at hl hu h₁ h₂ h₃ h₄ ⊢
  constructor
  · linarith only [hu,h₁,h₃]
  · linarith only [hl,h₂,h₄]

private theorem reverse_telescope {F : Polynomial ℤ} {T A : ℝ} (hT : 1 < T)
    (hw : ∀ x, T ≤ x → |reverseWeighted F x - log x| ≤ A) {x y : ℝ} (hx : T ≤ x)
    (hxy : x ≤ y) :
    |correctedSum F y - correctedSum F x| ≤ (1+A)/log x - (1+A)/log y := by
  suffices ∀ n : ℕ, ∀ u : ℝ, T ≤ u → u ≤ y → log y - log u ≤ n →
      |correctedSum F y - correctedSum F u| ≤ (1+A)/log u - (1+A)/log y from
    this ⌈log y - log x⌉₊ x hx hxy (Nat.le_ceil _)
  intro n
  induction n with
  | zero =>
    intro u hu huy hspan
    exact reverse_step (hT.trans_le hu) huy (by simpa using hspan.trans (by norm_num : ((0:ℕ):ℝ) ≤ 1))
      (hw u hu) (hw y (hu.trans huy))
  | succ n ih =>
    intro u hu huy hspan
    have hu' := hT.trans_le hu
    rcases le_or_gt (log y - log u) 1 with h | h
    · exact reverse_step hu' huy h (hw u hu) (hw y (hu.trans huy))
    let v := exp (log u + 1)
    have hv : log v = log u + 1 := log_exp _
    have hu0 := zero_lt_one.trans hu'
    have huv : u ≤ v := (log_le_log_iff hu0 (exp_pos _)).mp (by rw [hv]; linarith)
    have hvy : v ≤ y := (log_le_log_iff (exp_pos _) (hu0.trans_le huy)).mp (by rw [hv]; linarith)
    have ht := hu.trans huv
    have hleft := reverse_step hu' huv (by rw [hv]; linarith) (hw u hu) (hw v ht)
    rw [Nat.cast_succ] at hspan
    have hright := ih v ht hvy (by linarith only [hv,hspan])
    exact (abs_sub_le _ (correctedSum F v) _).trans
      ((add_le_add hright hleft).trans_eq (by ring))

/-- The intervals with centres f x and radii r x have a common point. -/
private theorem reverse_common_point (T : ℝ) (f r : ℝ → ℝ)
    (hr : ∀ x, T ≤ x → 0 ≤ r x)
    (hf : ∀ x y, T ≤ x → x ≤ y → |f y - f x| ≤ r x - r y) :
    ∃ b : ℝ, ∀ x, T ≤ x → |f x - b| ≤ r x := by
  let S := (fun x => f x - r x) '' Set.Ici T
  have hne : S.Nonempty := ⟨_,T,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hu (y : ℝ) (hy : T ≤ y) : ∀ z ∈ S, z ≤ f y + r y := by
    rintro _ ⟨x,hx,rfl⟩
    change T ≤ x at hx
    rcases le_total x y with h | h
    · linarith only [(abs_sub_le_iff.mp (hf x y hx h)).2, hr y hy]
    · linarith only [(abs_sub_le_iff.mp (hf y x hy h)).1, hr x hx]
  have hb : BddAbove S := ⟨_,hu T le_rfl⟩
  refine ⟨sSup S,?_⟩
  intro x hx
  have hl := le_csSup hb (show f x - r x ∈ S from ⟨x,hx,rfl⟩)
  have hh := csSup_le hne (hu x hx)
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hl,hh]

theorem prime_root_remainder {F : Polynomial ℤ}
    (hw : ∃ A : ℝ, 0 < A ∧ ∀ᶠ y : ℝ in atTop,
      |(∑ l ∈ primeThrough y, rootWeight F l * Real.log l) - Real.log y| ≤ A) :
    ∃ b D : ℝ, 0 < D ∧ ∀ᶠ y : ℝ in atTop,
      |(∑ l ∈ primeThrough y, rootWeight F l) - log (log y) - b| ≤ D / log y := by
  obtain ⟨A,hA,hw⟩ := hw
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (1:ℝ)).and hw)
  have hT' := (hT T le_rfl).1
  have he (x) (hx : T ≤ x) : |reverseWeighted F x - log x| ≤ A := (hT x hx).2
  obtain ⟨b,hb⟩ := reverse_common_point T (correctedSum F) (fun x => (1+A)/log x)
    (fun x hx => div_nonneg (by positivity) (log_pos (hT'.trans_le hx)).le)
    (fun _ _ hx hxy => reverse_telescope hT' he hx hxy)
  refine ⟨b,(1+A)+A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with y hy
  have hpos := log_pos (hT'.trans_le hy)
  have hcor := hb y hy
  have herr : |(reverseWeighted F y - log y)/log y| ≤ A / log y := by
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (he y hy) hpos.le
  rw [add_div]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hcor herr))
  unfold correctedSum reverseSum
  congr 1
  ring

theorem root_estimate_of_weighted {F : Polynomial ℤ}
    (hw : ∃ A : ℝ, 0 < A ∧ ∀ᶠ y : ℝ in atTop,
      |(∑ l ∈ primeThrough y, rootWeight F l * Real.log l) - Real.log y| ≤ A) :
    PrimeRootEstimate F := by
  obtain ⟨b,D,_,h⟩ := prime_root_remainder hw
  refine ⟨b,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have ht := (tendsto_const_nhds (x := D)).div_atTop tendsto_log_atTop
  filter_upwards [h,ht.eventually_lt_const hε] with y hy he
  rw [Real.dist_eq]
  exact hy.trans_lt he

end PrimeFactors
