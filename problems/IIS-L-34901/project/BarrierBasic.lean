import Mathlib

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Topology ENNReal

namespace ExponentialBarrier
noncomputable section

def slope (n j : ℕ) : ℝ :=
  1 + Real.sqrt n * (Real.sqrt (j+1 : ℕ) - Real.sqrt j)

theorem one_le_slope (n j : ℕ) : 1 ≤ slope n j := by
  have h : Real.sqrt (j : ℝ) ≤ Real.sqrt (j+1 : ℕ) := Real.sqrt_le_sqrt (by norm_num)
  exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h))

theorem slope_pos (n j : ℕ) : 0 < slope n j := lt_of_lt_of_le zero_lt_one (one_le_slope n j)

def cost (v : ℝ) : ℝ := v - 1 - Real.log v

def action (n : ℕ) : ℝ := ∑ i : Fin n, cost (slope n i.val)

def partialSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then x i else 0

def tilted (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => expMeasure (1 / slope n i.val))

def original (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => expMeasure 1)

def tube (n : ℕ) (u : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ k : ℕ, k ≤ n → |partialSum (fun i => x i - slope n i.val) k| ≤ u}

def barrier (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ k : ℕ, k ≤ n → (k : ℝ) + Real.sqrt ((n:ℝ)*k) ≤ partialSum x k}

instance (n : ℕ) : IsProbabilityMeasure (tilted n) := by
  letI (j : Fin n) : IsProbabilityMeasure (expMeasure (1 / slope n j.val)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr (slope_pos _ _))
  unfold tilted
  infer_instance

instance (n : ℕ) : IsProbabilityMeasure (original n) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold original
  infer_instance

end
end ExponentialBarrier
