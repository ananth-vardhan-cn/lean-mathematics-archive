import BarrierBasic
open MeasureTheory ProbabilityTheory Finset Filter Real Set
open scoped ENNReal Topology BigOperators
namespace ExponentialBarrier
noncomputable section

theorem centered_exp_moment (m t : ℝ) (hm : 0 < m) (ht : t*m < 1) :
    (∫ x : ℝ, exp (t*(x-m)) ∂expMeasure (1/m)) = exp (-(t*m))/(1-t*m) := by
  have hneg : t-1/m < 0 := by
    apply sub_neg.mpr
    exact (lt_div_iff₀ hm).mpr ht
  change (∫ x : ℝ, exp (t*(x-m)) ∂volume.withDensity (exponentialPDF (1/m))) = _
  have meas : Measurable (exponentialPDF (1/m)) := (measurable_exponentialPDFReal _).ennreal_ofReal
  have hfin : ∀ᵐ x : ℝ ∂volume, exponentialPDF (1/m) x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul meas hfin]
  have he : (fun x : ℝ => (exponentialPDF (1/m) x).toReal • exp (t*(x-m))) =
      (Ici (0:ℝ)).indicator (fun x : ℝ => ((1/m)*exp (-(t*m))) * exp ((t-1/m)*x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Ici (0:ℝ) from hx),exponentialPDF_of_nonneg hx,ENNReal.toReal_ofReal (by positivity)]
      simp only [smul_eq_mul]
      rw [mul_assoc,mul_assoc,←exp_add,←exp_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx),exponentialPDF_of_neg (lt_of_not_ge hx)]
      simp
  rw [he,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_exp_mul_Ioi hneg]
  simp only [mul_zero,exp_zero]
  field_simp [ne_of_lt hneg, sub_ne_zero.mpr (ne_of_gt ht), ne_of_gt hm,
    show t*m-1≠0 by linarith,show m*t-1≠0 by nlinarith,show 1-m*t≠0 by nlinarith]
  <;> ring

theorem centered_exp_upper (z : ℝ) (hz : z ≤ 1/2) :
    exp (-z)/(1-z) ≤ exp (2*z^2) := by
  have hpos : 0 < 1-z := by linarith
  rw [←Real.exp_log hpos,←Real.exp_sub,Real.exp_le_exp]
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  have hz' : -z - Real.log (1-z) ≤ z^2/(1-z) := by
    calc
      _ ≤ -z - (1-(1-z)⁻¹) := by linarith
      _ = z^2/(1-z) := by field_simp;ring
  exact hz'.trans ((div_le_iff₀ hpos).mpr (by nlinarith [mul_nonneg (sq_nonneg z) (show 0≤1-2*z by linarith)]))

end
end ExponentialBarrier

namespace ExponentialBarrier
open MeasureTheory ProbabilityTheory Finset Filter Real Set
open scoped ENNReal Topology BigOperators
noncomputable section

def fluctuation (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  partialSum (fun i => x i - slope n i.val) k

theorem prefix_mgf_control (n k : ℕ) (t : ℝ)
    (ht : ∀ i : Fin n, t * slope n i.val ≤ 1/2) :
    Integrable (fun x => exp (t * fluctuation n k x)) (tilted n) ∧
    mgf (fluctuation n k) (tilted n) t ≤ exp (2*t^2 * ∑ i : Fin n, (slope n i.val)^2) := by
  let w (i : Fin n) := if i.val < k then t else 0
  let M (i : Fin n) := exp (-(w i * slope n i.val))/(1-w i*slope n i.val)
  have hw (i : Fin n) : w i*slope n i.val ≤ 1/2 := by
    by_cases hi : i.val<k
    · simpa only [w,hi,if_true] using ht i
    · simp [w,hi]
  have hp (i : Fin n) : 0 < M i := div_pos (exp_pos _) (by have := hw i; linarith)
  have he (x : Fin n → ℝ) : exp (t * fluctuation n k x) =
      ∏ i : Fin n, exp (w i * (x i - slope n i.val)) := by
    rw [←Real.exp_sum]
    congr 1
    unfold fluctuation partialSum
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.val<k <;> simp [w,hi]
  letI (j : Fin n) : IsProbabilityMeasure (expMeasure (1 / slope n j.val)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr (slope_pos _ _))
  have hval : mgf (fluctuation n k) (tilted n) t = ∏ i, M i := by
    unfold mgf
    simp_rw [he]
    unfold tilted
    rw [integral_fintype_prod_eq_prod (fun (i : Fin n) (x : ℝ) => exp (w i*(x-slope n i.val)))]
    apply prod_congr rfl
    intro i _
    exact centered_exp_moment _ _ (slope_pos _ _) (by have := hw i;linarith)
  constructor
  · by_contra h
    have hh : mgf (fluctuation n k) (tilted n) t = 0 := integral_undef h
    rw [hval] at hh
    exact (Finset.prod_pos (fun i _ => hp i)).ne' hh
  · rw [hval, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod (fun i _ => (hp i).le)
    intro i _
    refine (centered_exp_upper _ (hw i)).trans (Real.exp_le_exp.mpr ?_)
    by_cases hi : i.val<k
    · simp [w,hi]; ring_nf; rfl
    · simp only [w,hi,if_false,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      positivity

end
end ExponentialBarrier
