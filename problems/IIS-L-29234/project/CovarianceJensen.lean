import CovarianceVariance
import CovarianceSpectrum

open Matrix Finset Real
open scoped MatrixOrder BigOperators InnerProductSpace

namespace SimplexCovariance
noncomputable section

private lemma sqrt_gain {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hb : v+t ≤ 1/2) :
    Real.sqrt v + Real.sqrt 2 / 2 * t ≤ Real.sqrt (v+t) := by
  have hw : 0 ≤ v+t := add_nonneg hv ht
  have hroot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs (q : ℝ) (hq : 0 ≤ q) (hqb : q ≤ 1/2) : Real.sqrt q ≤ Real.sqrt 2 / 2 := by
    have hr := Real.sq_sqrt hq
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg q, sq_nonneg (Real.sqrt q - Real.sqrt 2 / 2)]
  have hdiff : 0 ≤ Real.sqrt (v+t) - Real.sqrt v := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have h : t ≤ (Real.sqrt (v+t) - Real.sqrt v) * Real.sqrt 2 := calc
    t = (Real.sqrt (v+t) - Real.sqrt v) * (Real.sqrt (v+t) + Real.sqrt v) := by
      nlinarith [Real.sq_sqrt hv, Real.sq_sqrt hw]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hs (v+t) hw hb, hs v hv (by linarith)]) hdiff
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.sqrt 2/2 by positivity)
  have he : Real.sqrt 2 / 2 * ((Real.sqrt (v+t) - Real.sqrt v) * Real.sqrt 2) =
      Real.sqrt (v+t) - Real.sqrt v := by
    calc _ = (Real.sqrt 2^2/2) * (Real.sqrt (v+t)-Real.sqrt v) := by ring
         _ = _ := by rw [hroot]; ring
  rw [he] at hh
  linarith

private lemma direction_bound {n : ℕ} {p q : E n} (hp : p ∈ simplex n) (hq : q ∈ simplex n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (u : E n) (hu : ‖u‖=1) :
    a * Real.sqrt (quad (covariance p) u) + b * Real.sqrt (quad (covariance q) u)
      + a*b*(Real.sqrt 2/2) * ⟪u,p-q⟫_ℝ^2 ≤ Real.sqrt (quad (covariance (a • p + b • q)) u) := by
  simp only [quad_cov, variance_mix p q hab]
  have h1 := variance_nonneg hp u
  have h2 := variance_nonneg hq u
  have hm := (Real.strictConcaveOn_sqrt.concaveOn.2 h1 h2 ha hb hab)
  simp only [smul_eq_mul] at hm
  have bound := variance_unit_le (convex_simplex n hp hq ha hb hab) hu
  rw [variance_mix p q hab] at bound
  have hgain := sqrt_gain (add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2))
    (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) bound
  linarith [show Real.sqrt 2/2*(a*b*⟪u,p-q⟫_ℝ^2)=a*b*(Real.sqrt 2/2)*⟪u,p-q⟫_ℝ^2 by ring]

theorem strong_concavity (n : ℕ) : StrongConcaveOn (simplex n) (Real.sqrt 2) objective := by
  refine ⟨convex_simplex n, ?_⟩
  intro p hp q hq a b ha hb hab
  have hz := convex_simplex n hp hq ha hb hab
  obtain ⟨B, hs⟩ := exists_trace_sqrt_eq (covariance_psd hz)
  have h1 := trace_sqrt_le (covariance_psd hp) B
  have h2 := trace_sqrt_le (covariance_psd hq) B
  have hv := sum_le_sum (s:=univ) (fun i _ => direction_bound hp hq ha hb hab (B i) (B.orthonormal.norm_eq_one i))
  simp only [sum_add_distrib, ← mul_sum] at hv
  have hpq : ∑ i, ⟪B i,p-q⟫_ℝ^2 = ‖p-q‖^2 := by
    simpa only [real_inner_comm (p-q), ← pow_two, real_inner_self_eq_norm_sq] using B.sum_inner_mul_inner (p-q) (p-q)
  rw [hpq] at hv
  unfold objective
  rw [hs]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
    show a*b*(Real.sqrt 2/2)*‖p-q‖^2=a*b*(Real.sqrt 2/2*‖p-q‖^2) by ring]

#print axioms strong_concavity
end
end SimplexCovariance
