import BarrierBasic
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped BigOperators Topology ENNReal

namespace ExponentialBarrier
noncomputable section

def weight (n j : ℕ) : ℝ := 1 - 1 / slope n j

def weighted {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, weight n i.val * (x i - slope n i.val)

lemma slope_antitone (n : ℕ) : Antitone (slope n) := by
  have rate (j : ℕ) : Real.sqrt (j+1 : ℕ) - Real.sqrt j =
      1 / (Real.sqrt (j+1 : ℕ) + Real.sqrt j) := by
    have hpos : 0 < Real.sqrt (j+1 : ℕ) := Real.sqrt_pos_of_pos (by positivity)
    have ha := Real.sq_sqrt (show (0:ℝ) ≤ (j+1 : ℕ) by positivity)
    have hb := Real.sq_sqrt (show (0:ℝ) ≤ j by positivity)
    apply (eq_div_iff (ne_of_gt (add_pos_of_pos_of_nonneg hpos (Real.sqrt_nonneg _)))).2
    push_cast at ha ⊢
    nlinarith
  intro i j hij
  simp only [slope, rate]
  gcongr

lemma weight_nonneg (n j : ℕ) : 0 ≤ weight n j := by
  unfold weight
  exact sub_nonneg.mpr ((div_le_one (slope_pos n j)).mpr (one_le_slope n j))

lemma weight_le_one (n j : ℕ) : weight n j ≤ 1 := by
  unfold weight
  exact sub_le_self _ (one_div_nonneg.mpr (slope_pos n j).le)

lemma weight_antitone (n : ℕ) : Antitone (weight n) := by
  intro i j hij
  unfold weight
  exact sub_le_sub_left (one_div_le_one_div_of_le (slope_pos n j) (slope_antitone n hij)) _

lemma partialSum_range {n k : ℕ} (h : k ≤ n) (f : ℕ → ℝ) :
    partialSum (n:=n) (fun i => f i.val) k = ∑ j ∈ range k, f j := by
  unfold partialSum
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0)]
  symm
  apply sum_subset_zero_on_sdiff (range_mono h)
  · intro i hi
    simp only [mem_sdiff, Finset.mem_range, not_lt] at hi
    simp [not_lt.mpr hi.2]
  · intro i hi
    simp [Finset.mem_range.mp hi]

lemma partialSum_slope (n k : ℕ) (h : k ≤ n) :
    partialSum (n:=n) (fun i => slope n i.val) k = (k:ℝ) + Real.sqrt ((n:ℝ)*k) := by
  rw [partialSum_range h]
  simp only [slope, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    ← mul_sum, sum_range_sub (fun j : ℕ => Real.sqrt (j:ℝ)) k, Nat.cast_zero, Real.sqrt_zero, sub_zero,
    Real.sqrt_mul (Nat.cast_nonneg n)]

lemma partialSum_sub {n : ℕ} (f g : Fin n → ℝ) (k : ℕ) :
    partialSum (fun i => f i - g i) k = partialSum f k - partialSum g k := by
  simp only [partialSum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

lemma partialSum_add {n : ℕ} (f g : Fin n → ℝ) (k : ℕ) :
    partialSum (fun i => f i + g i) k = partialSum f k + partialSum g k := by
  simp only [partialSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

private def extend {n : ℕ} (f : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then f ⟨j,h⟩ else 0

private lemma partial_range_nonneg {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ k, k ≤ n → 0 ≤ partialSum d k) :
    0 ≤ ∑ i, weight n i.val * d i := by
  let g := extend d
  have he (i : Fin n) : g i.val = d i := by simp [g, extend, i.isLt]
  have hp (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, g i := by
    rw [← partialSum_range hk g]
    simpa only [he] using hd k hk
  simp_rw [← he, Fin.sum_univ_eq_sum_range (fun j => weight n j * g j)]
  have hab := Finset.sum_range_by_parts (weight n) g n
  simp only [smul_eq_mul] at hab
  rw [hab]
  apply sub_nonneg.mpr
  apply le_trans _ (mul_nonneg (weight_nonneg _ _) (hp n le_rfl))
  apply sum_nonpos
  intro j hj
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact sub_nonpos.mpr (weight_antitone n (Nat.le_succ _))
  · exact hp _ (by have := Finset.mem_range.mp hj; omega)

lemma weighted_barrier {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ barrier n) : 0 ≤ weighted x := by
  apply partial_range_nonneg
  intro k hk
  rw [partialSum_sub, partialSum_slope n k hk]
  exact sub_nonneg.mpr (hx k hk)

def firstShift {n : ℕ} (u : ℝ) : Fin n → ℝ := fun i => if i.val = 0 then u else 0

lemma partialSum_firstShift {n : ℕ} (hn : 0 < n) (u : ℝ) (k : ℕ) (hk : k ≤ n) :
    partialSum (firstShift (n:=n) u) k = if k = 0 then 0 else u := by
  change partialSum (fun i : Fin n => if i.val = 0 then u else 0) k = _
  rw [partialSum_range hk (fun j => if j = 0 then u else 0)]
  simp [Finset.sum_ite_eq', Nat.pos_iff_ne_zero]

lemma weighted_tube_le {n : ℕ} (hn : 0 < n) (u : ℝ) (hu : 0 ≤ u)
    {x : Fin n → ℝ} (hx : x ∈ tube n u) : weighted x ≤ u := by
  let off : Fin n → ℝ := fun i => x i - slope n i.val
  have h := partial_range_nonneg (fun i => firstShift u i - off i) (by
    intro k hk
    rw [partialSum_sub, partialSum_firstShift hn u k hk]
    by_cases h : k = 0
    · simp [h, partialSum]
    · simpa [h, off] using (sub_nonneg.mpr ((abs_le.mp (hx k hk)).2)))
  simp only [mul_sub, sum_sub_distrib] at h
  have hs : (∑ i : Fin n, weight n i.val * firstShift u i) = weight n 0 * u := by
    simp only [firstShift, mul_ite, mul_zero]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = 0 then weight n j * u else 0)]
    simp [Finset.sum_ite_eq', hn]
  rw [hs] at h
  exact (sub_nonneg.mp h).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr (weight_le_one n 0)) hu])

lemma shift_tube_subset {n : ℕ} (hn : 0 < n) {u : ℝ}
    {x : Fin n → ℝ} (hx : x ∈ tube n u) : x + firstShift u ∈ barrier n := by
  intro k hk
  change _ ≤ partialSum (fun i => x i + firstShift u i) k
  rw [partialSum_add, partialSum_firstShift hn u k hk]
  by_cases h : k = 0
  · simp [h, partialSum]
  · have hh := (abs_le.mp (hx k hk)).1
    rw [partialSum_sub, partialSum_slope n k hk] at hh
    rw [if_neg h]
    linarith

lemma measurable_tube (n : ℕ) (u : ℝ) : MeasurableSet (tube n u) := by
  simp only [tube, Set.setOf_forall]
  refine MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ => ?_))
  apply measurableSet_le _ measurable_const
  unfold partialSum
  apply Measurable.abs
  apply Finset.measurable_sum
  intro i _
  split_ifs
  · exact (measurable_pi_apply i).sub measurable_const
  · exact measurable_const

lemma measurable_barrier (n : ℕ) : MeasurableSet (barrier n) := by
  simp only [barrier, Set.setOf_forall]
  refine MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ => ?_))
  apply measurableSet_le measurable_const
  unfold partialSum
  apply Finset.measurable_sum
  intro i _
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

end
end ExponentialBarrier
