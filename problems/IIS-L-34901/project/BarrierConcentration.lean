import BarrierMGF
import BarrierScale
open MeasureTheory ProbabilityTheory Finset Filter Real Set
open scoped ENNReal Topology BigOperators
namespace ExponentialBarrier
noncomputable section

private theorem tail_bound (n k : ℕ) (hn : 1 ≤ n) :
    (tilted n).real ({x | tubeWidth n ≤ fluctuation n k x} ∪
      {x | fluctuation n k x ≤ -tubeWidth n}) ≤ 2/(8*n) := by
  obtain ⟨ht,hs,hbudget⟩ := parameter_bounds hn
  let t := tiltParam n
  let u := tubeWidth n
  have h0 : 0 < (n:ℝ) := by positivity
  have H := prefix_mgf_control n k t hs
  have G := prefix_mgf_control n k (-t) (fun i => by
    have H := mul_nonneg ht.le (slope_pos n i.val).le
    dsimp [t];rw [neg_mul];linarith)
  have hmgf : mgf (fluctuation n k) (tilted n) t ≤ exp 1 :=
    H.2.trans (exp_le_exp.mpr hbudget)
  have hmgf' : mgf (fluctuation n k) (tilted n) (-t) ≤ exp 1 :=
    G.2.trans (exp_le_exp.mpr (by simpa [t] using hbudget))
  have htu : t*u = 1+log (8*n) := by
    dsimp [t,u,tiltParam,tubeWidth]
    field_simp
  have hc : exp (-t*u) * exp 1 = 1/(8*n) := by
    rw [← exp_add,neg_mul,htu]
    rw [show -(1+log (8*n))+1= -log (8*n) by ring,exp_neg,exp_log (by positivity),one_div]
  have A := measure_ge_le_exp_mul_mgf (X:=fluctuation n k) (μ:=tilted n) u ht.le H.1
  have B := measure_le_le_exp_mul_mgf (X:=fluctuation n k) (μ:=tilted n) (-u)
    (neg_nonpos.mpr ht.le) G.1
  have HA := A.trans ((mul_le_mul_of_nonneg_left hmgf (exp_pos _).le).trans_eq hc)
  have HB : (tilted n).real {x | fluctuation n k x ≤ -u} ≤ 1/(8*n) := by
    refine B.trans ((mul_le_mul_of_nonneg_left hmgf' (exp_pos _).le).trans_eq ?_)
    simpa only [neg_neg,mul_neg,neg_mul] using hc
  apply (measureReal_union_le _ _).trans
  change (tilted n).real {x | u ≤ fluctuation n k x} + (tilted n).real {x | fluctuation n k x ≤ -u} ≤ _
  calc
    _ ≤ 1/(8*(n:ℝ)) + 1/(8*n) := add_le_add HA HB
    _ = _ := by ring

theorem tube_half (n : ℕ) (hn : 1 ≤ n) : (1/2:ℝ) ≤ ((tilted n) (tube n (tubeWidth n))).toReal := by
  let A (i : Fin (n+1)) : Set (Fin n → ℝ) :=
    {x | tubeWidth n ≤ fluctuation n i.val x} ∪ {x | fluctuation n i.val x ≤ -tubeWidth n}
  have cover : (Set.univ : Set (Fin n → ℝ)) ⊆ (tube n (tubeWidth n)) ∪ ⋃ i, A i := by
    intro x _
    by_cases hx : x ∈ tube n (tubeWidth n)
    · exact Or.inl hx
    · right
      change ¬ (∀ k:ℕ, k≤n → |fluctuation n k x|≤tubeWidth n) at hx
      push_neg at hx
      obtain ⟨k,hk,hbad⟩ := hx
      refine Set.mem_iUnion.mpr ⟨⟨k,by omega⟩,?_⟩
      change tubeWidth n ≤ fluctuation n k x ∨ fluctuation n k x ≤ -tubeWidth n
      rcases lt_or_ge (fluctuation n k x) 0 with hl|hl
      · rw [abs_of_neg hl] at hbad;right;linarith
      · rw [abs_of_nonneg hl] at hbad;exact Or.inl hbad.le
  have hb : (tilted n).real (⋃ i, A i) ≤ (1/2:ℝ) := by
    refine (measureReal_iUnion_fintype_le A).trans ?_
    calc
      _ ≤ ∑ _i : Fin (n+1), (2:ℝ)/(8*n) := sum_le_sum (fun i _ => tail_bound n i.val hn)
      _ ≤ _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
        rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith
  have h := (measureReal_mono (μ:=tilted n) cover).trans (measureReal_union_le _ _)
  simp only [measureReal_univ_eq_one] at h
  change (1/2:ℝ) ≤ (tilted n).real (tube n (tubeWidth n))
  linarith

/-- The tilted process stays within a sublinear tube with probability at least one half. -/
theorem concentration : ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (1/2:ℝ) ≤ ((tilted n) (tube n (u n))).toReal) :=
  ⟨tubeWidth,width_nonneg,width_limit,(eventually_ge_atTop 1).mono fun n hn => tube_half n hn⟩

#print axioms concentration
end
end ExponentialBarrier
