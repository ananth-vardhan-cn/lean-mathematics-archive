import BarrierDensity
import BarrierPath
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped BigOperators Topology ENNReal

namespace ExponentialBarrier
noncomputable section

private def Ppdf (n : ℕ) : (Fin n → ℝ) → ℝ≥0∞ := productPDF (fun _ => 1)
private def Qpdf (n : ℕ) : (Fin n → ℝ) → ℝ≥0∞ := productPDF (fun i => 1/slope n i.val)

private theorem original_int {n : ℕ} (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    original n s = ∫⁻ x, s.indicator (Ppdf n) x := by
  rw [lintegral_indicator hs, original, product_density _ (fun _ => zero_lt_one)]
  exact withDensity_apply _ hs

private theorem tilted_int {n : ℕ} (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    tilted n s = ∫⁻ x, s.indicator (Qpdf n) x := by
  rw [lintegral_indicator hs, tilted, product_density _ (fun i => one_div_pos.mpr (slope_pos n i.val))]
  exact withDensity_apply _ hs

private theorem density_ratio {n : ℕ} (x : Fin n → ℝ) :
    Ppdf n x = ee (-action n - weighted x) * Qpdf n x := by
  by_cases hx : ∀ i, 0 ≤ x i
  · rw [Ppdf, Qpdf, productPDF_nonnegative (fun _ => zero_lt_one) hx,
      productPDF_nonnegative (fun i => one_div_pos.mpr (slope_pos n i.val)) hx, ← ee_add]
    congr 1
    simp only [action, weighted, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Real.log_one, zero_sub, one_mul, cost, weight, one_div, Real.log_inv, neg_sub]
    field_simp [ne_of_gt (slope_pos n i.val)]
    ring
  · simp [Ppdf, Qpdf, productPDF_negative hx]

private theorem shifted_original_pdf {n : ℕ} (hn : 0 < n) (u : ℝ) (hu : 0 ≤ u)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Ppdf n (x + firstShift u) = ee (-u) * Ppdf n x := by
  have hs (i : Fin n) : 0 ≤ x i + firstShift (n:=n) u i := by
    apply add_nonneg (hx i)
    unfold firstShift
    split_ifs <;> simp_all
  rw [Ppdf, productPDF_nonnegative (x := (x + firstShift u : Fin n → ℝ)) (fun _ => zero_lt_one) hs,
    productPDF_nonnegative (fun _ => zero_lt_one) hx, ← ee_add]
  congr 1
  have hh : (∑ i : Fin n, firstShift u i) = u := by
    have := partialSum_firstShift hn u n le_rfl
    simpa [partialSum, fun i : Fin n => i.isLt, Nat.ne_of_gt hn] using this
  simp only [Real.log_one, zero_sub, one_mul, Pi.add_apply, neg_add, sum_add_distrib, sum_neg_distrib, hh]
  ring

theorem probability_upper (n : ℕ) : original n (barrier n) ≤ ee (-action n) := by
  rw [original_int _ (measurable_barrier n)]
  have htop := tilted_int (Set.univ : Set (Fin n → ℝ)) MeasurableSet.univ
  simp only [measure_univ, Set.indicator_univ] at htop
  calc
    _ ≤ ∫⁻ x, ee (-action n) * Qpdf n x := by
      apply lintegral_mono
      intro x
      by_cases h : x ∈ barrier n
      · rw [Set.indicator_of_mem h, density_ratio]
        exact mul_le_mul_right' (ee_mono (by linarith [weighted_barrier h])) _
      · simp [Set.indicator_of_notMem h]
    _ = _ := by rw [lintegral_const_mul' _ _ (show ee _ ≠ ⊤ from ENNReal.ofReal_ne_top), ← htop, mul_one]

theorem probability_lower {n : ℕ} (hn : 0 < n) (u : ℝ) (hu : 0 ≤ u) :
    ee (-action n - 2*u) * tilted n (tube n u) ≤ original n (barrier n) := by
  rw [tilted_int _ (measurable_tube _ _), original_int _ (measurable_barrier _),
    ← lintegral_const_mul' _ _ (show ee _ ≠ ⊤ from ENNReal.ofReal_ne_top),
    ← lintegral_add_right_eq_self ((barrier n).indicator (Ppdf n)) (firstShift u)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases h : x ∈ tube n u
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (shift_tube_subset hn h)]
    by_cases hx : ∀ i, 0 ≤ x i
    · rw [shifted_original_pdf hn u hu hx, density_ratio, ← mul_assoc, ← ee_add]
      exact mul_le_mul_right' (ee_mono (by linarith [weighted_tube_le hn u hu h])) _
    · simp [Qpdf, productPDF_negative hx]
  · simp [Set.indicator_of_notMem h]

end
end ExponentialBarrier
