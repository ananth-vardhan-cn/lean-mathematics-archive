import Mathlib.Tactic

namespace LatticeRectangle

/-- Horizontal range of the four vertices of the parallelogram spanned by
coordinate components a and b. Translation leaves this difference unchanged. -/
def span (a b : ℤ) : ℤ := max (max 0 a) (max b (a+b)) - min (min 0 a) (min b (a+b))

theorem span_eq (a b : ℤ) : span a b = (a.natAbs : ℤ) + b.natAbs := by
  unfold span
  rw [Int.natCast_natAbs,Int.natCast_natAbs]
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def,min_def]
  split_ifs <;> omega

/-- Two non-axis-aligned integer edge vectors with zero dot product, with the
bounding box dimensions computed from their four actual vertex coordinates. -/
def Spans (width height : ℕ) : Prop := ∃ u v r s : ℤ,
  u≠0 ∧ v≠0 ∧ r≠0 ∧ s≠0 ∧ u*r+v*s=0 ∧
  span u r = (width : ℤ) ∧ span v s = (height : ℤ)

/-- For each horizontal split a+c=width, the admissible vertical splits have
factors b and d of the known product ac. -/
theorem admissible_heights (n k : ℕ) : Spans n k ↔
    ∃ a c b d : ℕ, 0<a ∧ 0<c ∧ 0<b ∧ 0<d ∧ a+c=n ∧ b+d=k ∧ a*c=b*d := by
  constructor
  · rintro ⟨u,v,r,s,hu,hv,hr,hs,hp,hw,hh⟩
    have h : u*r = -(v*s) := by omega
    have h' := congrArg Int.natAbs h
    simp only [Int.natAbs_neg,Int.natAbs_mul] at h'
    rw [span_eq] at hw hh
    refine ⟨u.natAbs,r.natAbs,v.natAbs,s.natAbs,Int.natAbs_pos.mpr hu,
      Int.natAbs_pos.mpr hr,Int.natAbs_pos.mpr hv,Int.natAbs_pos.mpr hs,?_,?_,h'⟩
    · exact_mod_cast hw
    · exact_mod_cast hh
  · rintro ⟨a,c,b,d,ha,hc,hb,hd,hw,hh,h⟩
    refine ⟨a,-(b:ℤ),c,d,by exact_mod_cast ha.ne',by omega,by exact_mod_cast hc.ne',
      by exact_mod_cast hd.ne',?_,?_,?_⟩
    · have h' : (a:ℤ)*c=(b:ℤ)*d := by exact_mod_cast h
      linarith
    · simpa [span_eq] using congrArg (fun z : ℕ => (z : ℤ)) hw
    · simpa [span_eq] using congrArg (fun z : ℕ => (z : ℤ)) hh

/-- The objective whose minimum is A228286. -/
def Special (n k : ℕ) : Prop := ∃ x y z : ℕ,
  0<x ∧ 0<y ∧ 0<z ∧ x*y+z=n ∧ x+y*z=k

private theorem small_split (a c b d : ℕ) (hn : a+c=655) (hk : b+d≤103)
    (he : a*c=b*d) : min a c < 5 := by
  by_contra! h
  have ha : 5≤a := le_trans h (min_le_left _ _)
  have hc : 5≤c := le_trans h (min_le_right _ _)
  zify at hn hk he ha hc
  nlinarith [sq_nonneg ((b:ℤ)-(d:ℤ)), mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hk) (show (0:ℤ)≤103+(b:ℤ)+d by positivity)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_split : ∀ a : Fin 5, ∀ b : Fin 104,
    0<a.val → 0<b.val → ¬ (b.val ∣ a.val*(655-a.val) ∧
      b.val+(a.val*(655-a.val))/b.val ≤103) := by decide

theorem first_minimum : IsLeast {k | Spans 655 k} 104 := by
  constructor
  · apply (admissible_heights ..).2
    exact ⟨4,651,42,62,by decide,by decide,by decide,by decide,rfl,rfl,rfl⟩
  · intro k h
    by_contra! hl
    obtain ⟨a,c,b,d,ha,hc,hb,hd,hs,ht,hp⟩ := (admissible_heights ..).1 h
    have low := small_split a c b d hs (by omega) hp
    let a' := min a c
    have prod : a'*(655-a')=b*d := by
      rcases le_total a c with h|h
      · simp [a',min_eq_left h,show 655-a=c by omega,hp]
      · simp [a',min_eq_right h,show 655-c=a by omega,mul_comm c a,hp]
    apply finite_split ⟨a',low⟩ ⟨b,by omega⟩ (by exact lt_min ha hc) hb
    change b ∣ a'*(655-a') ∧ b+(a'*(655-a'))/b ≤ 103
    rw [prod,Nat.mul_div_cancel_left _ hb]
    exact ⟨dvd_mul_right ..,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_objective : ∀ x : Fin 115, ∀ y : Fin 115,
    0<x.val → 0<y.val → x.val*y.val<655 →
    114<x.val+y.val*(655-x.val*y.val) := by decide

theorem predicted_minimum : IsLeast {k | Special 655 k} 115 := by
  constructor
  · exact ⟨6,109,1,by decide,by decide,by decide,rfl,rfl⟩
  · intro k h
    by_contra! hl
    obtain ⟨x,y,z,hx,hy,hz,h1,h2⟩ := h
    have le' := Nat.le_mul_of_pos_right y hz
    have h := finite_objective ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy (show x*y<655 by omega)
    change 114<x+y*(655-x*y) at h
    rw [show 655-x*y=z by omega] at h
    omega

theorem source_conjecture_false : ¬ (∀ n : ℕ, 2≤n →
    ∃ m, IsLeast {k | Spans n k} m ∧ IsLeast {k | Special n k} m) := by
  intro h
  obtain ⟨m,hr,hs⟩ := h 655 (by decide)
  have hh := first_minimum.unique hr
  have hp := predicted_minimum.unique hs
  omega

#print axioms admissible_heights
#print axioms source_conjecture_false
end LatticeRectangle
