import BarrierSandwich
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped BigOperators Topology ENNReal

namespace ExponentialBarrier
noncomputable section

theorem log_limit_of_concentration
    {c : ℝ} (hc : Tendsto (fun n : ℕ => action n / n) atTop (𝓝 c))
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hU : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, (1/2 : ℝ) ≤ ((tilted n) (tube n (u n))).toReal) :
    Tendsto (fun n : ℕ => Real.log ((original n) (barrier n)).toReal / n) atTop (𝓝 (-c)) := by
  have cut : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have both : ∀ᶠ n : ℕ in atTop,
      Real.log (1/2 : ℝ) / n - action n / n - 2*(u n / n) ≤
        Real.log ((original n) (barrier n)).toReal / n ∧
      Real.log ((original n) (barrier n)).toReal / n ≤ -(action n / n) := by
    filter_upwards [cut, ht] with n hn hhalf
    let p : ℝ := ((original n) (barrier n)).toReal
    have l := ENNReal.toReal_mono (measure_ne_top _ _) (probability_lower hn (u n) (hu n))
    rw [ENNReal.toReal_mul] at l
    simp only [ee, ENNReal.toReal_ofReal (Real.exp_pos _).le] at l
    have ll : Real.exp (-action n - 2*u n) * (1/2:ℝ) ≤ p :=
      (mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le).trans l
    have hp : 0 < p := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by norm_num)) ll
    have r := ENNReal.toReal_mono (show ee (-action n) ≠ ⊤ from ENNReal.ofReal_ne_top)
      (probability_upper n)
    simp only [ee, ENNReal.toReal_ofReal (Real.exp_pos _).le] at r
    have lr := Real.log_le_log (mul_pos (Real.exp_pos _) (show (0:ℝ)<1/2 by norm_num)) ll
    rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at lr
    have ur := Real.log_le_log hp r
    rw [Real.log_exp] at ur
    have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    constructor
    · calc
        _ = (-(action n) - 2*u n + Real.log (1/2 : ℝ)) / n := by ring
        _ ≤ _ := div_le_div_of_nonneg_right lr hnr.le
    · simpa [neg_div] using div_le_div_of_nonneg_right ur hnr.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ hc.neg (both.mono fun _ h => h.1)
    (both.mono fun _ h => h.2)
  simpa only [zero_sub, mul_zero, sub_zero] using
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.log (1/2 : ℝ))).sub hc).sub
      (hU.const_mul (2 : ℝ))

/-- A measurable independent sequence with exponential(1) marginals has the canonical finite
product probability for the barrier event. Indices of the increments start at zero. -/
theorem iid_barrier_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X P) (hd : ∀ j, Measure.map (X j) P = expMeasure 1) (n : ℕ) :
    P {ω | ∀ k : ℕ, k ≤ n → (k:ℝ) + Real.sqrt ((n:ℝ)*k) ≤ ∑ j ∈ range k, X j ω} =
      original n (barrier n) := by
  let f (ω : Ω) (i : Fin n) := X i.val ω
  have hi' : iIndepFun (fun i : Fin n => X i.val) P := iIndepFun.precomp Fin.val_injective hi
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hm i.val).aemeasurable)).mp hi'
  simp_rw [hd] at hmap
  change Measure.map f P = original n at hmap
  rw [← hmap, Measure.map_apply (measurable_pi_lambda _ (fun i => hm i.val)) (measurable_barrier _)]
  congr 1
  ext ω
  change (∀ k : ℕ, k ≤ n → _) ↔ (∀ k : ℕ, k ≤ n → _)
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [partialSum_range hk (fun j => X j ω)]

end
end ExponentialBarrier
