import BarrierBasic
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped BigOperators Topology ENNReal

namespace ExponentialBarrier
noncomputable section

private theorem lintegral_independent_prod {n : ℕ}
    (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
    calc
      _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ j : Fin n, f j.succ (x.2 j)
          ∂(μ 0).prod (Measure.pi (fun j => μ j.succ)) := by
        rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
        rfl
      _ = _ := by
        rw [lintegral_prod_mul (g := fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j)) (hf 0).aemeasurable
          (by apply Measurable.aemeasurable; exact Finset.measurable_prod _ (fun j _ =>
            (hf j.succ).comp (measurable_pi_apply j)))]
        rw [ih (fun j => μ j.succ) (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

def productPDF {n : ℕ} (r : Fin n → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, exponentialPDF (r i) (x i)

theorem product_density {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    Measure.pi (fun i => expMeasure (r i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (productPDF r) := by
  letI (i : Fin n) : IsProbabilityMeasure (expMeasure (r i)) :=
    isProbabilityMeasure_expMeasure (hr i)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ∏ i, exponentialPDF (r i) (x i)
    ∂(Measure.pi fun _ => (volume : Measure ℝ)).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi, lintegral_independent_prod]
  · congr 1
    funext i
    exact (withDensity_apply _ (hs i)).symm
  · intro i
    exact (measurable_exponentialPDFReal (r i)).ennreal_ofReal

def ee (v : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp v)

theorem ee_add (v w : ℝ) : ee (v+w) = ee v * ee w := by
  rw [ee, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

theorem ee_mono {v w : ℝ} (h : v ≤ w) : ee v ≤ ee w :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

theorem productPDF_nonnegative {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    productPDF r x = ee (∑ i, (Real.log (r i) - r i * x i)) := by
  simp only [productPDF, ee, Real.exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  apply prod_congr rfl
  intro i _
  rw [exponentialPDF_of_nonneg (hx i), sub_eq_add_neg, Real.exp_add, Real.exp_log (hr i)]

theorem productPDF_negative {n : ℕ} {r : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : ¬ ∀ i, 0 ≤ x i) : productPDF r x = 0 := by
  push_neg at hx
  obtain ⟨i, hi⟩ := hx
  exact prod_eq_zero (mem_univ i) (exponentialPDF_of_neg hi)

end
end ExponentialBarrier
