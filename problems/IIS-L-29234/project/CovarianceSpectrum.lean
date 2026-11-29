import CovarianceBasic

open Matrix Finset Real
open scoped MatrixOrder BigOperators InnerProductSpace

namespace SimplexCovariance
noncomputable section

private lemma quad_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : E n) :
    quad A u = ⟪u, A.toEuclideanLin u⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply,
    star_trivial, dotProduct_comm]
  rfl

private lemma trace_sum_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (E n)) : A.trace = ∑ i, quad A (b i) := by
  calc
    A.trace = LinearMap.trace ℝ (E n) A.toEuclideanLin := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
    _ = (LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin).trace :=
      LinearMap.trace_eq_matrix_trace ℝ b.toBasis _
    _ = _ := by
      simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
        OrthonormalBasis.repr_apply_apply, quad_eq_inner]

private lemma quad_sqrt_norm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (u : E n) :
    Real.sqrt (quad A u) = ‖(CFC.sqrt A).toEuclideanLin u‖ := by
  let S := CFC.sqrt A
  have hS : S.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hs : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hmu : (S*S).toEuclideanLin u = S.toEuclideanLin (S.toEuclideanLin u) := by
    apply WithLp.ofLp_injective
    simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec]
  change Real.sqrt (quad A u) = ‖S.toEuclideanLin u‖
  rw [quad_eq_inner, ← hs, hmu, ← Matrix.isHermitian_iff_isSymmetric.mp hS,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem trace_sqrt_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    (CFC.sqrt A).trace ≤ ∑ i, Real.sqrt (quad A (b i)) := by
  rw [trace_sum_quad _ b]
  apply Finset.sum_le_sum
  intro i _
  rw [quad_eq_inner, quad_sqrt_norm hA]
  simpa [b.orthonormal.1 i] using real_inner_le_norm (b i) ((CFC.sqrt A).toEuclideanLin (b i))

theorem exists_trace_sqrt_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (E n), (CFC.sqrt A).trace = ∑ i, Real.sqrt (quad A (b i)) := by
  let S := CFC.sqrt A
  have hs : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  let b := hs.isHermitian.eigenvectorBasis
  refine ⟨b, ?_⟩
  rw [hs.isHermitian.trace_eq_sum_eigenvalues]
  apply Finset.sum_congr rfl
  intro i _
  rw [quad_sqrt_norm hA]
  have he : S.toEuclideanLin (b i) = hs.isHermitian.eigenvalues i • b i := by
    apply WithLp.ofLp_injective
    exact hs.isHermitian.mulVec_eigenvectorBasis i
  change _ = ‖S.toEuclideanLin (b i)‖
  rw [he, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, abs_of_nonneg (hs.eigenvalues_nonneg i)]
  rfl

end
end SimplexCovariance
