import PalMaximum

namespace BinaryPalindromes
open PowerSeries

def achievable (n : ℕ) : Set ℕ := {k | ∃ w : Word, w.length = n ∧ count w = k}

theorem source_maximum (n : ℕ) : IsGreatest (achievable n) (M n) := by
  constructor
  · exact ⟨alternating n false,alternating_length _ _,alternating_attains _ _⟩
  · rintro k ⟨w,hw,rfl⟩
    exact hw ▸ universal_bound w

/-- Both conjectures about the number defined by the binary extremal problem. -/
theorem source_conjectures (a : ℕ → ℕ) (ha : ∀ n, IsGreatest (achievable n) (a n)) :
    (PowerSeries.mk (fun n => (a n : ℚ)) = (X+X^2+X^3+X^4)*((1-X)*(1-X^2-X^4))⁻¹) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) ≠ X*(1+X+X^3+X^6-X^7+X^8)*((1-X)*(1-X^2-X^4))⁻¹) ∧
    (∀ n, 9 < n → (a n : ℤ) = a (n-1) + (a (n-2) : ℤ) - a (n-3) + a (n-4) - a (n-5)) := by
  have he : a = M := funext (fun n => (ha n).unique (source_maximum n))
  subst a
  exact ⟨M_generating_series,M_not_Barker_series,fun _ hn => M_Barker_recurrence hn⟩

#print axioms source_maximum
#print axioms source_conjectures
end BinaryPalindromes
