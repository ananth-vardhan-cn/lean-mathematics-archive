import Mathlib

open Matrix Finset Real
open scoped MatrixOrder BigOperators InnerProductSpace

namespace SimplexCovariance
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def simplex (n : ℕ) : Set (E n) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

def covariance {n : ℕ} (p : E n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => p i) - Matrix.vecMulVec (fun i => p i) (fun i => p i)

def objective {n : ℕ} (p : E n) : ℝ := (CFC.sqrt (covariance p)).trace

def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : E n) : ℝ :=
  dotProduct (fun i => u i) (A.mulVec (fun i => u i))

end
end SimplexCovariance
