import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Archimedean

/-! # Finite covers of Lipschitz images of faces of a box -/

namespace PrimeFactors

/-- A face with one fixed coordinate needs at most a constant times
`r ^ (n - 1)` points for a cover with radius proportional to `1 / r`. -/
theorem face_cover {ι E : Type} [Fintype ι] [PseudoMetricSpace E]
    {f : (ι → ℝ) → E} {L : NNReal}
    (hf : LipschitzOnWith L f (Set.Icc (fun _ => (-4:ℝ)) (fun _ => (4:ℝ)))) (i : ι) (a : ℝ) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ r : ℝ, 1 ≤ r → ∃ t : Finset E,
      (t.card : ℝ) ≤ C * r ^ (Fintype.card ι - 1) ∧
      ∀ x : ι → ℝ, x ∈ Set.Icc (fun _ => (-4:ℝ)) (fun _ => (4:ℝ)) → x i = a →
        ∃ y ∈ t, dist (f x) y ≤ M / r := by
  classical
  refine ⟨9 ^ (Fintype.card ι - 1), (L:ℝ) + 1, by positivity, by positivity, ?_⟩
  intro r hr
  have hr₀ := zero_lt_one.trans_le hr
  let J := {j : ι // j ≠ i}
  let N := ⌊8*r⌋₊ + 1
  let point (u : J → Fin N) (j : ι) : ℝ :=
    if h : j ≠ i then ((u ⟨j,h⟩).val : ℝ) / r - 4 else a
  refine ⟨Finset.univ.image (fun u => f (point u)), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    have hJ : Fintype.card J = Fintype.card ι - 1 := by
      exact (Fintype.card_subtype_compl (fun j => j = i)).trans (by rw [Fintype.card_subtype_eq])
    have hN : (N : ℝ) ≤ 9 * r := by
      unfold N
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [Nat.floor_le (show 0 ≤ 8*r by positivity),hr]
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hJ, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hN _
  intro x hx hi
  have hlo (j : ι) : -4 ≤ x j := hx.1 j
  have hhi (j : ι) : x j ≤ 4 := hx.2 j
  let u (j : J) : Fin N :=
    ⟨⌊(x j + 4) * r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by linarith only [hhi j]) hr₀.le))⟩
  have hp (j : ι) : -4 ≤ point u j ∧ point u j ≤ x j ∧ x j - point u j ≤ 1 / r := by
    by_cases hj : j = i
    · subst j
      simp only [point, ne_eq, not_true_eq_false, ↓reduceDIte, ← hi, le_refl, sub_self,
        true_and]
      exact ⟨hlo i, by positivity⟩
    simp only [point, dif_pos hj, u]
    have hn : 0 ≤ (x j + 4) * r := mul_nonneg (by linarith only [hlo j]) hr₀.le
    have hu := (div_le_iff₀ hr₀).mpr (Nat.floor_le hn)
    have hl := (lt_div_iff₀ hr₀).mpr (Nat.lt_floor_add_one ((x j + 4) * r))
    rw [add_div] at hl
    have h₀ : 0 ≤ (⌊(x j + 4) * r⌋₊ : ℝ) / r := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  have hbox : point u ∈ Set.Icc (fun _ => (-4:ℝ)) (fun _ => (4:ℝ)) :=
    ⟨fun j => (hp j).1, fun j => (hp j).2.1.trans (hhi j)⟩
  have hd : dist x (point u) ≤ 1 / r := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro j
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hp j).2.1)]
    exact (hp j).2.2
  refine ⟨f (point u), Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, ?_⟩
  refine (hf.dist_le_mul x hx _ hbox).trans
    ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans ?_)
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by linarith) hr₀.le

end PrimeFactors
