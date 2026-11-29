import BarrierBasic
open MeasureTheory ProbabilityTheory Finset Filter Real Set
open scoped ENNReal Topology BigOperators
namespace ExponentialBarrier
noncomputable section

def tiltParam (n : ℕ) : ℝ := 1/(4*((n:ℝ)^(3/4:ℝ)))
def tubeWidth (n : ℕ) : ℝ := 4*((n:ℝ)^(3/4:ℝ))*(1+log (8*n))

theorem width_nonneg (n : ℕ) : 0 ≤ tubeWidth n := by
  cases n with
  | zero => norm_num [tubeWidth]
  | succ n =>
    unfold tubeWidth
    have hb : 1 ≤ 8*((n+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hl := Real.log_nonneg hb
    positivity

private theorem slope_le (n j : ℕ) : slope n j ≤ 1 + sqrt n := by
  have hj : 0 ≤ (j:ℝ) := by positivity
  have a := Real.sqrt_nonneg (j:ℝ)
  have b := Real.sq_sqrt hj
  have h : sqrt (j+1:ℕ) ≤ sqrt j + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · push_cast
      nlinarith
  unfold slope
  exact add_le_add_left (by simpa using mul_le_mul_of_nonneg_left (show sqrt (j+1:ℕ) - sqrt j ≤ 1 by linarith) (Real.sqrt_nonneg n)) _

private theorem slope_total (n : ℕ) : ∑ i : Fin n, slope n i.val = 2*n := by
  have tel (k : ℕ) : ∑ j ∈ range k, (sqrt (j+1 : ℕ)-sqrt j) = sqrt k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  rw [Fin.sum_univ_eq_sum_range]
  simp only [slope, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum,tel]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤n by positivity)]

theorem parameter_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < tiltParam n ∧ (∀ i : Fin n, tiltParam n * slope n i.val ≤ 1/2) ∧
      2*(tiltParam n)^2 * (∑ i : Fin n, (slope n i.val)^2) ≤ 1 := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by positivity
  have hm (j : ℕ) : slope n j ≤ 2*(n:ℝ)^(1/2:ℝ) := by
    have hs := slope_le n j
    rw [Real.sqrt_eq_rpow] at hs
    have hp : 1 ≤ (n:ℝ)^(1/2:ℝ) := Real.one_le_rpow h1 (by norm_num)
    linarith
  have hprod : ((n:ℝ)^(3/4:ℝ))^2 = (n:ℝ) * (n:ℝ)^(1/2:ℝ) := by
    calc
      _ = (n:ℝ)^((3/4:ℝ)*2) := (Real.rpow_mul_natCast h0.le _ 2).symm
      _ = (n:ℝ)^(1+(1/2:ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add h0,Real.rpow_one]
  constructor
  · unfold tiltParam; positivity
  constructor
  · intro i
    have hab := Real.rpow_le_rpow_of_exponent_le h1 (show (1/2:ℝ)≤3/4 by norm_num)
    have hi := hm i.val
    unfold tiltParam
    rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith
  · have hs : (∑ i : Fin n, (slope n i.val)^2) ≤ 2*(n:ℝ)^(1/2:ℝ) * (2*n) := by
      rw [← slope_total,Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hm i.val) (slope_pos _ _).le
    unfold tiltParam
    rw [show 2*(1/(4*(n:ℝ)^(3/4:ℝ)))^2*(∑ i : Fin n, slope n i.val ^ 2) = 2*(∑ i : Fin n, slope n i.val ^ 2)/(4*(n:ℝ)^(3/4:ℝ))^2 by ring, div_le_iff₀ (by positivity)]
    rw [mul_pow,hprod]
    nlinarith [mul_pos h0 (Real.rpow_pos_of_pos h0 (1/2:ℝ))]

theorem width_limit : Tendsto (fun n : ℕ => tubeWidth n / n) atTop (𝓝 0) := by
  have hbase := (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hi := tendsto_inv_atTop_zero.comp hbase
  have hl := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ((hi.const_mul (1+log 8)).add hl).const_mul 4
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : 0 < (n:ℝ) := by positivity
  have hs : (n:ℝ)^(3/4:ℝ) * (n:ℝ)^(1/4:ℝ) = n := by rw [←Real.rpow_add h0]; norm_num
  change 4*((1+log 8)*((n:ℝ)^(1/4:ℝ))⁻¹ + log n/(n:ℝ)^(1/4:ℝ)) = _
  rw [tubeWidth,Real.log_mul (by norm_num) h0.ne']
  field_simp
  rw [mul_comm] at hs
  rw [hs]
  ring

end
end ExponentialBarrier
