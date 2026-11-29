import BarrierAsymptotic
import BarrierAction
import BarrierConcentration
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped BigOperators Topology ENNReal

namespace ExponentialBarrier
noncomputable section

theorem canonical_log_rate :
    Tendsto (fun n : ℕ => Real.log ((original n) (barrier n)).toReal / n) atTop
      (𝓝 (-(1/2:ℝ) + Real.log (3/2) - Real.log 3/4)) := by
  obtain ⟨u, hu, hlim, hhalf⟩ := concentration
  convert log_limit_of_concentration action_limit hu hlim hhalf using 2 <;> ring

/-- The exact logarithmic asymptotic of the probability that the partial sums of an
independent exponential(1) sequence stay above the square-root barrier at every time. -/
theorem running_minimum_rate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hd : ∀ j, Measure.map (X j) P = expMeasure 1) :
    Tendsto (fun n : ℕ => Real.log
      (P {ω | ∀ k : ℕ, k ≤ n → (k:ℝ) + Real.sqrt ((n:ℝ)*k) ≤ ∑ j ∈ range k, X j ω}).toReal / n)
      atTop (𝓝 (-(1/2:ℝ) + Real.log (3/2) - Real.log 3/4)) := by
  simpa only [iid_barrier_probability P X hm hi hd] using canonical_log_rate

/-- The normalized inequality used in the question, with times starting at one. -/
theorem normalized_running_minimum_rate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hd : ∀ j, Measure.map (X j) P = expMeasure 1) :
    Tendsto (fun n : ℕ => Real.log
      (P {ω | ∀ k : ℕ, 0 < k → k ≤ n →
        Real.sqrt n ≤ ((∑ j ∈ range k, X j ω) - k) / Real.sqrt k}).toReal / n)
      atTop (𝓝 (-(1/2:ℝ) + Real.log (3/2) - Real.log 3/4)) := by
  have eqSet (n : ℕ) :
      {ω | ∀ k : ℕ, 0 < k → k ≤ n →
        Real.sqrt n ≤ ((∑ j ∈ range k, X j ω) - k) / Real.sqrt k} =
      {ω | ∀ k : ℕ, k ≤ n → (k:ℝ) + Real.sqrt ((n:ℝ)*k) ≤ ∑ j ∈ range k, X j ω} := by
    ext ω
    constructor
    · intro h k hk
      by_cases h0 : k = 0
      · simp [h0]
      · have := (le_div_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)))).mp
          (h k (Nat.pos_of_ne_zero h0) hk)
        rw [Real.sqrt_mul (Nat.cast_nonneg n)]
        linarith
    · intro h k h0 hk
      apply (le_div_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr h0))).mpr
      have ht := h k hk
      rw [Real.sqrt_mul (Nat.cast_nonneg n)] at ht
      linarith
  simp_rw [eqSet]
  exact running_minimum_rate P X hm hi hd

#print axioms normalized_running_minimum_rate
end
end ExponentialBarrier
