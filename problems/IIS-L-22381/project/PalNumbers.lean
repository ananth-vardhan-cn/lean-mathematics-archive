import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Fib.Basic

/-! # The extremal palindrome numbers and their ordinary generating series -/

namespace BinaryPalindromes

def M : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | n+4 => 4 + M (n+2) + M n

theorem M_step (n : ℕ) : M (n+4) = 4 + M (n+2) + M n := by rw [M]

theorem M_convex (n : ℕ) : 2*M (n+1) ≤ M (n+2) + M n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
    have h0 := ih k (by omega)
    have h2 := ih (k+2) (by omega)
    have r0 := M_step k
    have r1 := M_step (k+1)
    have r2 := M_step (k+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h2 r1 r2 ⊢
    omega

/-- Even-indexed second differences vanish. -/
theorem M_even (k : ℕ) : 2*M (2*k+1) = M (2*k+2) + M (2*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> decide
    obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    have h0 := ih j (by omega)
    have h1 := ih (j+1) (by omega)
    have r0 := M_step (2*j)
    have r1 := M_step (2*j+1)
    have r2 := M_step (2*j+2)
    simp only [Nat.mul_add, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] at h1 r1 r2 ⊢
    omega

theorem M_mono : Monotone M := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => decide
  | succ i ih =>
    have h := M_convex i
    change M (i+1) ≤ M (i+2)
    omega

/-- The fifth-order recurrence, valid already at n=5, written without truncation. -/
theorem M_recurrence (k : ℕ) :
    M (k+5) + M (k+2) + M k = M (k+4) + M (k+3) + M (k+1) := by
  have := M_step k
  have r := M_step (k+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at r
  omega

/-- The recurrence with Barker's stated indexing and ordinary signed subtraction. -/
theorem M_Barker_recurrence {n : ℕ} (hn : 9<n) :
    (M n : ℤ) = M (n-1) + (M (n-2) : ℤ) - M (n-3) + M (n-4) - M (n-5) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+5 := ⟨n-5,by omega⟩
  have h := M_recurrence k
  simp at *
  omega

/-- Closed forms indexed by the parity of the length. -/
theorem M_fibonacci (k : ℕ) :
    M (2*k) + 4 = 2 * Nat.fib (k+3) ∧ M (2*k+1) + 4 = Nat.fib (k+5) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> decide
    obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    obtain ⟨he,ho⟩ := ih j (by omega)
    obtain ⟨he',ho'⟩ := ih (j+1) (by omega)
    have e := M_step (2*j)
    have o := M_step (2*j+1)
    have fe := Nat.fib_add_two (n:=j+3)
    have fo := Nat.fib_add_two (n:=j+5)
    simp only [Nat.mul_add,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] at he' ho' o fe fo ⊢
    omega

/-- The complementary second differences are positive Fibonacci numbers. -/
theorem M_odd_second_difference (k : ℕ) :
    M (2*k+3) + M (2*k+1) = 2*M (2*k+2) + Nat.fib (k+1) := by
  obtain ⟨_,ho⟩ := M_fibonacci k
  obtain ⟨he,ho'⟩ := M_fibonacci (k+1)
  have h1 := Nat.fib_add_two (n:=k+1)
  have h2 := Nat.fib_add_two (n:=k+2)
  have h3 := Nat.fib_add_two (n:=k+3)
  have h4 := Nat.fib_add_two (n:=k+4)
  simp only [Nat.mul_add,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] at he ho' h1 h2 h3 h4
  omega

open PowerSeries
noncomputable def Mseries : PowerSeries ℚ := PowerSeries.mk fun n => (M n : ℚ)

private theorem coeff_first_shift (f : PowerSeries ℚ) (j : ℕ) :
    coeff j (f * X) = if 1≤j then coeff (j-1) f else 0 := by
  simpa using coeff_mul_X_pow' f 1 j

private theorem coeff_X' (n : ℕ) : coeff n (X : PowerSeries ℚ) = if n=1 then 1 else 0 := by
  simpa using (coeff_X_pow (R := ℚ) n 1)

theorem M_series_product :
    Mseries * ((1-X)*(1-X^2-X^4)) = X+X^2+X^3+X^4 := by
  have hexp : Mseries * ((1-X)*(1-X^2-X^4)) =
      Mseries - Mseries*X - Mseries*X^2 + Mseries*X^3 - Mseries*X^4 + Mseries*X^5 := by ring
  rw [hexp]
  ext n
  simp only [map_add,map_sub,coeff_first_shift,coeff_mul_X_pow',Mseries,coeff_mk,
    coeff_X',coeff_X_pow]
  by_cases hn : n < 5
  · interval_cases n <;> norm_num [M]
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+5 := ⟨n-5,by omega⟩
    simp only [if_pos (by omega : 1≤k+5),if_pos (by omega : 2≤k+5),
      if_pos (by omega : 3≤k+5),if_pos (by omega : 4≤k+5),if_pos (by omega : 5≤k+5),
      if_neg (by omega : k+5≠1),if_neg (by omega : k+5≠2),if_neg (by omega : k+5≠3),
      if_neg (by omega : k+5≠4)]
    have h : (M (k+5) : ℚ) + M (k+2) + M k = M (k+4) + (M (k+3) : ℚ) + M (k+1) := by
      exact_mod_cast M_recurrence k
    simp at *
    linarith

/-- Corrected generating function, as an equality in the ring of formal power series. -/
theorem M_generating_series :
    Mseries = (X+X^2+X^3+X^4) * ((1-X)*(1-X^2-X^4))⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq (by simp : constantCoeff ((1-X)*(1-X^2-X^4) : PowerSeries ℚ) ≠ 0)).mpr
  exact M_series_product

/-- Barker's proposed numerator disagrees in degree three. -/
theorem M_not_Barker_series :
    Mseries ≠ X*(1+X+X^3+X^6-X^7+X^8)*((1-X)*(1-X^2-X^4))⁻¹ := by
  intro h
  have bad := (eq_mul_inv_iff_mul_eq (by simp :
    constantCoeff ((1-X)*(1-X^2-X^4) : PowerSeries ℚ) ≠ 0)).mp h
  rw [M_series_product] at bad
  have e : (X*(1+X+X^3+X^6-X^7+X^8) : PowerSeries ℚ) =
      X+X^2+X^4+X^7-X^8+X^9 := by ring
  rw [e] at bad
  have := congrArg (coeff 3) bad
  norm_num [coeff_X',coeff_X_pow] at this

#print axioms M_generating_series
#print axioms M_not_Barker_series
end BinaryPalindromes
