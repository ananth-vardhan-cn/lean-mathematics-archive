import CovarianceJensen
import CovarianceSharp

namespace SimplexCovariance

theorem sharp_uniform_modulus (c : ℝ) :
    (∀ n : ℕ, StrongConcaveOn (simplex n) c objective) ↔ c ≤ Real.sqrt 2 := by
  constructor
  · intro h
    exact sharp_two (h 2)
  · intro h n
    exact (strong_concavity n).mono h

theorem not_two_strongly_concave : ¬ StrongConcaveOn (simplex 2) (2 : ℝ) objective := by
  intro h
  have hh := sharp_two h
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

#print axioms sharp_uniform_modulus
#print axioms not_two_strongly_concave
end SimplexCovariance
