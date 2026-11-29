import CovarianceBasic
open Matrix Finset Real
open scoped MatrixOrder BigOperators InnerProductSpace

namespace SimplexCovariance
noncomputable section

def mean {n : ℕ} (p : E n) (f : Fin n → ℝ) : ℝ := ∑ i, p i * f i

def variance {n : ℕ} (p : E n) (f : Fin n → ℝ) : ℝ :=
  mean p (fun i => f i ^ 2) - (mean p f)^2

lemma convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change ∑ i, (a*x i+b*y i) = 1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.2, hy.2]
    linarith

lemma quad_cov {n : ℕ} (p u : E n) : quad (covariance p) u = variance p u := by
  unfold quad covariance variance mean
  rw [sub_mulVec, vecMulVec_mulVec, dotProduct_sub]
  congr 1
  · unfold dotProduct
    apply sum_congr rfl
    intro i _
    simp [mulVec_diagonal, pow_two, mul_left_comm]
  · unfold dotProduct
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [pow_two, mul_sum]
    apply sum_congr rfl
    intro i _
    ring

lemma mean_pos {n : ℕ} {p : E n} (hp : p ∈ simplex n) {f : Fin n → ℝ}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ mean p f :=
  sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (h i))

lemma mean_center {n : ℕ} {p : E n} (hp : p ∈ simplex n) (f : Fin n → ℝ) (c : ℝ) :
    mean p (fun i => (f i-c)^2) = variance p f + (mean p f-c)^2 := by
  unfold variance mean
  calc
    _ = ∑ i, (p i * f i ^ 2 - (2*c)*(p i*f i) + c^2*p i) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp.2]; ring

lemma variance_nonneg {n : ℕ} {p : E n} (hp : p ∈ simplex n) (f : Fin n → ℝ) :
    0 ≤ variance p f := by
  have h := mean_pos hp (fun i => sq_nonneg (f i - mean p f))
  rwa [mean_center hp, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h

lemma covariance_psd {n : ℕ} {p : E n} (hp : p ∈ simplex n) : (covariance p).PosSemidef := by
  constructor
  · ext i j
    by_cases h : i = j
    · subst j; simp [covariance, conjTranspose_apply, vecMulVec]
    · simp [covariance, conjTranspose_apply, vecMulVec, h, Ne.symm h, mul_comm]
  · intro x
    have h := variance_nonneg hp x
    have hh := quad_cov p (WithLp.toLp 2 x)
    change quad (covariance p) (WithLp.toLp 2 x) = variance p x at hh
    rw [← hh] at h
    simpa [quad] using h

private lemma coord_gap {n : ℕ} (u : E n) (hu : ‖u‖ = 1) (i j : Fin n) :
    (u i - u j)^2 ≤ 2 := by
  by_cases h : i = j
  · subst j; norm_num
  have sub : ({i,j} : Finset (Fin n)) ⊆ univ := subset_univ _
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun k => (u k)^2) sub (fun k _ _ => sq_nonneg _)
  have hnorm : ∑ k, u k ^ 2 = 1 := by
    have hh := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at hh
    simpa only [Real.norm_eq_abs, sq_abs] using hh.symm
  rw [sum_pair h, hnorm] at hs
  nlinarith [sq_nonneg (u i+u j)]

lemma variance_unit_le {n : ℕ} {p : E n} (hp : p ∈ simplex n) {u : E n} (hu : ‖u‖ = 1) :
    variance p u ≤ 1/2 := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    letI := h
    have hh := hp.2
    simp at hh
  | inr h =>
    letI := h
    obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j => u j) univ_nonempty
    obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => u j) univ_nonempty
    let c := (u i + u j)/2
    have localBound (k : Fin n) : (u k - c)^2 ≤ (u j - u i)^2 / 4 := by
      dsimp [c]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hi k (mem_univ _))) (sub_nonneg.mpr (hj k (mem_univ _)))]
    have hb : mean p (fun k => (u k-c)^2) ≤ (u j-u i)^2/4 := by
      calc
        _ ≤ ∑ k, p k * ((u j-u i)^2/4) := sum_le_sum (fun k _ =>
          mul_le_mul_of_nonneg_left (localBound k) (hp.1 k))
        _ = _ := by rw [← sum_mul, hp.2, one_mul]
    rw [mean_center hp] at hb
    nlinarith [sq_nonneg (mean p u - c), coord_gap u hu j i]

lemma mean_mix {n : ℕ} (p q : E n) (a b : ℝ) (f : Fin n → ℝ) :
    mean (a • p + b • q) f = a * mean p f + b * mean q f := by
  unfold mean
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, mul_sum]

lemma variance_mix {n : ℕ} (p q : E n) {a b : ℝ} (hab : a+b=1) (u : E n) :
    variance (a • p + b • q) u =
      a * variance p u + b * variance q u + a*b * ⟪u,p-q⟫_ℝ^2 := by
  have he : ⟪u,p-q⟫_ℝ = mean p u - mean q u := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      mean, sub_mul, sum_sub_distrib]
  unfold variance
  simp only [mean_mix, he]
  have hb : b = 1-a := by linarith
  rw [hb]
  ring

end
end SimplexCovariance
