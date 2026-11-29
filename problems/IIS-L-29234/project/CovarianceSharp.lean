import CovarianceBasic

open Matrix Real Filter Set
open scoped MatrixOrder BigOperators InnerProductSpace Topology

namespace SimplexCovariance
noncomputable section
namespace Binary

def p (x : ℝ) : E 2 := !₂[1/2+x,1/2-x]
def level (x : ℝ) := Real.sqrt (1/2-2*x^2)
def rankOne : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1,-1] ![1,-1]

theorem p_mem {x : ℝ} (hl : -(1/2) ≤ x) (hr : x ≤ 1/2) : p x ∈ simplex 2 := by
  constructor
  · intro i
    fin_cases i <;> simp [p] <;> linarith
  · simp [p, Fin.sum_univ_two]
    ring

theorem objective_p {x : ℝ} (hx : 0 ≤ 1/2 - 2*x^2) : objective (p x) = level x := by
  have hsq := Real.sq_sqrt hx
  simp [sq] at hsq
  have hpsd : rankOne.PosSemidef := by
    simpa [rankOne] using (Matrix.posSemidef_vecMulVec_self_star (![1,-1] : Fin 2 → ℝ))
  let R := (level x / 2) • rankOne
  have hR : 0 ≤ R := (hpsd.smul (by unfold level; positivity : 0 ≤ level x/2)).nonneg
  have heq : covariance (p x) = R^2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R,level,rankOne, p,covariance, sq, Matrix.mul_apply, Fin.sum_univ_two,Matrix.vecMulVec] <;>
      nlinarith
  rw [objective, heq, CFC.sqrt_sq R hR]
  simp [R,rankOne,Matrix.trace,Matrix.vecMulVec, Fin.sum_univ_two]

theorem midpoint (x : ℝ) : (1/2:ℝ) • p x + (1/2:ℝ) • p (-x) = p 0 := by
  ext i
  fin_cases i <;> simp [p] <;> ring

theorem norm_sq (x : ℝ) : ‖p x - p (-x)‖ ^ 2 = 8*x^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [p,sq_abs,Real.norm_eq_abs]
  ring

theorem local_bound {c : ℝ} (hc : StrongConcaveOn (simplex 2) c objective)
    {x : ℝ} (hx : 0<x) (hsmall : x<1/2) : c ≤ 2/(level 0 + level x) := by
  have hx' : 0 ≤ 1/2-2*x^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2 - x) (by linarith : 0 ≤ 1/2 + x)]
  have h := hc.2 (p_mem (by linarith : -(1/2:ℝ) ≤ x) hsmall.le)
    (p_mem (by linarith : -(1/2:ℝ) ≤ -x) (by linarith)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  dsimp only at h
  rw [midpoint, norm_sq, objective_p hx', objective_p (x := -x) (by simpa using hx'), objective_p (x:=0) (by norm_num)] at h
  have hlevel : level (-x) = level x := by simp [level]
  rw [hlevel] at h
  simp only [smul_eq_mul] at h
  have h0 : 0 < level 0 := by norm_num [level]
  have hx0 : 0 ≤ level x := Real.sqrt_nonneg _
  have h0sq : level 0 ^ 2 = 1/2 := by norm_num [level, Real.sq_sqrt]
  have hxsq : level x ^ 2 = 1/2 - 2*x^2 := Real.sq_sqrt hx'
  apply (le_div_iff₀ (by linarith : 0 < level 0 + level x)).mpr
  have h' : c*x^2 ≤ level 0 - level x := by linarith
  have hh := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ level 0 + level x)
  apply (mul_le_mul_iff_of_pos_right (show 0 < x^2 by positivity)).mp
  nlinarith [hh]

end Binary
open Binary

theorem sharp_two {c:ℝ} (hc : StrongConcaveOn (simplex 2) c objective) : c ≤ Real.sqrt 2 := by
  have h0 : 0 < level 0 := by norm_num [level]
  have hco : Continuous (fun x : ℝ => level x) := by unfold level; fun_prop
  have hf : ContinuousAt (fun x : ℝ => 2 / (level 0 + level x)) 0 :=
    continuousAt_const.div (continuousAt_const.add hco.continuousAt) (by linarith)
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, c ≤ 2 / (level 0 + level x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with x hx hx'
    exact local_bound hc hx hx'
  have hb := ge_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hsq : level 0 ^ 2 = 1/2 := by norm_num [level,Real.sq_sqrt]
  have hg : 2 / (level 0 + level 0) = Real.sqrt 2 := by
    have he : level 0 = Real.sqrt 2 / 2 := by
      apply (sq_eq_sq₀ h0.le (by positivity)).mp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    apply (div_eq_iff (by linarith : level 0+level 0 ≠ 0)).mpr
    rw [he]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  exact hb.trans_eq hg

#print axioms sharp_two
end
end SimplexCovariance
