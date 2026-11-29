import LatticeRectangles

namespace LatticeRectangle

private def slopes : Array ℕ := #[
  0, 0, 1, 1, 1, 2, 1, 2, 2, 2, 3, 2, 2, 3, 2, 2, 3, 4, 2, 3, 3, 4, 3, 2, 2, 4, 5, 2, 3, 4,
  4, 5, 3, 4, 3, 3, 5, 6, 4, 2, 3, 5, 4, 6, 6, 4, 5, 5, 3, 6, 7, 5, 3, 4, 4, 6, 5, 7, 3, 3,
  3, 6, 5, 4, 7, 8, 5, 6, 6, 4, 4, 7, 5, 8, 6, 4, 5, 4, 7, 6, 6, 8, 9, 9, 3, 7, 5, 5, 3, 8,
  8, 9, 7, 4, 4, 4, 5, 8, 6, 7, 9, 10, 5, 6, 6, 8, 7, 7, 5, 9, 6, 10, 10, 8, 7, 6, 5, 4, 9, 9,
  7, 10, 11, 11, 3, 4, 5, 9, 7, 8, 8, 10, 10, 11, 7, 7, 9, 8, 8, 6, 6, 10, 7, 7, 11, 12, 5, 5, 7, 7,
  7, 10, 10, 8, 9, 11, 5, 12, 12, 6, 6, 10, 7, 9, 9, 4, 11, 11, 5, 12, 13, 10, 9, 9, 9, 6, 7, 11, 8, 8,
  8, 12, 9, 13, 7, 8, 8, 6, 11, 11, 9, 10, 10, 12, 8, 8, 13, 14, 7, 11, 9, 10, 10, 8, 7, 12, 12, 5, 9, 13,
  11, 14, 10, 7, 7, 4, 5, 12, 7, 7, 7, 11, 13, 6, 6, 14, 15, 9, 9, 12, 12, 10, 11, 8, 8, 13, 9, 9, 5, 14,
  14, 15, 10, 11, 9, 9, 7, 6, 13, 8, 8, 10, 10, 14, 11, 11, 15, 16, 8, 6, 7, 13, 9, 9, 9, 12, 11, 14, 14, 7,
  7, 15, 10, 16, 13, 13, 11, 12, 12, 12, 9, 14, 10, 6, 6, 6, 15, 13, 7, 16, 17, 10, 10, 10, 10, 14, 14, 8, 11, 11,
  13, 15, 12, 7, 7, 16, 16, 17, 9, 14, 11, 10, 10, 13, 12, 12, 15, 15, 9, 6, 11, 16, 10, 14, 17, 18, 13, 13, 13, 8,
  7, 15, 11, 10, 9, 9, 9, 16, 12, 13, 13, 17, 11, 18, 18, 8, 15, 15, 15, 12, 12, 14, 13, 16, 11, 6, 6, 6, 17, 17,
  7, 18, 19, 19, 11, 14, 13, 6, 6, 16, 9, 10, 10, 12, 12, 17, 15, 8, 13, 18, 14, 19, 10, 10, 10, 16, 11, 11, 9, 9,
  9, 15, 17, 14, 14, 14, 8, 18, 12, 11, 19, 20, 16, 10, 13, 13, 15, 14, 11, 17, 12, 10, 10, 10, 7, 18, 18, 16, 13, 19,
  11, 20, 14, 12, 9, 8, 17, 17, 7, 7, 13, 10, 10, 18, 16, 14, 15, 15, 19, 19, 19, 20, 21, 17, 13, 12, 12, 12, 12, 16,
  14, 18, 11, 11, 11, 11, 13, 19, 12, 12, 17, 20, 20, 21, 14, 16, 15, 15, 15, 18, 13, 10, 10, 8, 11, 11, 19, 17, 9, 9,
  9, 20, 13, 13, 21, 22, 11, 18, 18, 8, 8, 14, 14, 12, 17, 19, 15, 16, 16, 16, 7, 20, 20, 10, 10, 21, 14, 22, 13, 13,
  13, 17, 15, 16, 19, 19, 9, 12, 11, 14, 14, 20, 13, 18, 18, 18, 21, 15, 17, 22, 23, 10, 9, 19, 13, 13, 13, 8, 8, 8,
  11, 20, 15, 12, 12, 17, 16, 21, 14, 13, 9, 22, 19, 23, 12, 12, 15, 15, 15, 18, 13, 20, 17, 17, 11, 12, 12, 12, 21, 21,
  8, 19, 15, 22, 13, 14, 23, 24, 16, 17, 17, 20, 20, 10, 11, 11, 15, 15, 13, 21, 19, 10, 10, 16, 16, 22, 17, 17, 17, 23,
  13, 24, 15, 14, 14, 9, 11, 11, 11, 19, 21, 10, 13, 18, 17, 12, 15, 22, 14, 14, 11, 20, 23, 23, 7, 24, 25, 25, 19, 19,
  17, 21, 18, 8, 8, 8, 8, 12, 13, 22, 22, 20, 16, 16, 10, 23, 15, 19, 17, 24, 11, 25, 21, 21, 21
]

private def slope (n : ℕ) := slopes[n]?.getD 0
private def candidate (n : ℕ) :=
  let y := slope n
  let x := (n-1)/y
  x+y*(n-x*y)

private def validSplit (n k i j : ℕ) : Bool :=
  let a := i+1
  let b := j+1
  let p := a*(n-a)
  decide (p%b = 0 ∧ b+p/b < k)

private def checked (n : ℕ) : Bool :=
  let y := slope n
  let x := (n-1)/y
  let k := candidate n
  decide (0 < x ∧ 0 < y ∧ x*y<n) &&
    (List.range ((k*k)/(2*n))).all (fun i =>
      (List.range (k/2)).all (fun j => !(validSplit n k i j)))

private theorem check_implies (n : ℕ) (hn : 2≤n) (ok : checked n=true) :
    ∃ m, IsLeast {k | Spans n k} m ∧ IsLeast {k | Special n k} m := by
  let y := slope n
  let x := (n-1)/y
  let z := n-x*y
  let k := candidate n
  have hxk : k=x+y*z := rfl
  change (decide (0<x ∧ 0<y ∧ x*y<n) && _) = true at ok
  obtain ⟨pos,good⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hx,hy,hxy⟩ := of_decide_eq_true pos
  have hz : 0<z := by dsimp [z]; omega
  have hw : x*y+z=n := by dsimp [z];omega
  have maps : ∀ h, Special n h → Spans n h := by
    rintro h ⟨u,v,w,hu,hv,hw',he1,he2⟩
    exact (admissible_heights ..).2 ⟨u*v,w,u,v*w,Nat.mul_pos hu hv,hw',hu,
      Nat.mul_pos hv hw',he1,he2,by ring⟩
  have ws : Special n k := ⟨x,y,z,hx,hy,hz,hw,hxk.symm⟩
  have lower : ∀ h, Spans n h → k≤h := by
    intro h hr
    by_contra! hl
    obtain ⟨a,c,b,d,ha,hc,hb,hd,h1,h2,h3⟩ := (admissible_heights ..).1 hr
    let p := min a c
    let q := min b d
    have hp : 0<p := lt_min ha hc
    have hq : 0<q := lt_min hb hd
    have smaller (v w u : ℕ) (he : v+w=u) :
        min v w+(max v w)=u ∧ min v w*(max v w)=v*w ∧ min v w≤max v w := by
      rcases le_total v w with t|t
      · simp [min_eq_left t,max_eq_right t, he,t]
      · simp [min_eq_right t,max_eq_left t,add_comm w v,mul_comm w v, he,t]
    obtain ⟨ep,ep',leP⟩ := smaller a c n h1
    obtain ⟨eq,eq',leQ⟩ := smaller b d h h2
    change p+max a c=n at ep
    change q+max b d=h at eq
    change p*max a c=a*c at ep'
    change q*max b d=b*d at eq'
    change p≤max a c at leP
    change q≤max b d at leQ
    have prod : p*(n-p)=q*max b d := by rw [show n-p=max a c by omega,ep',h3,eq']
    have bnd : p ≤ k*k/(2*n) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<2*n)).2
      have step₁ : p*(2*n) ≤ 4*(p*(n-p)) := by
        have e := Nat.mul_le_mul_left p leP
        rw [←ep]; simp only [Nat.add_sub_cancel_left]; nlinarith
      have step₂ : 4*(q*max b d) ≤ h*h := by
        zify at eq ⊢
        nlinarith [sq_nonneg ((q:ℤ)-(max b d:ℕ)),congrArg (fun u : ℤ => u*u) eq]
      exact step₁.trans (prod ▸ step₂) |>.trans (Nat.mul_self_le_mul_self hl.le)
    have bdq : q≤k/2 := by omega
    have checkP := List.all_eq_true.mp good (p-1) (List.mem_range.mpr (show p-1 < k*k/(2*n) by omega))
    have checkQ := List.all_eq_true.mp checkP (q-1) (List.mem_range.mpr (show q-1<k/2 by omega))
    change (!(validSplit n k (p-1) (q-1)))=true at checkQ
    have yes : validSplit n k (p-1) (q-1) = true := by
      unfold validSplit
      simp only [show p-1+1=p by omega,show q-1+1=q by omega,prod,Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ hq,eq,hl,decide_true,and_self]
    simp [yes] at checkQ
  exact ⟨k,⟨maps _ ws,fun _ => lower _⟩,⟨ws,fun _ ww => lower _ (maps _ ww)⟩⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem check_2 : ∀ i : Fin 25, checked (2 + i.val) = true := by decide
private theorem check_27 : ∀ i : Fin 25, checked (27 + i.val) = true := by decide
private theorem check_52 : ∀ i : Fin 25, checked (52 + i.val) = true := by decide
private theorem check_77 : ∀ i : Fin 25, checked (77 + i.val) = true := by decide
private theorem check_102 : ∀ i : Fin 25, checked (102 + i.val) = true := by decide
private theorem check_127 : ∀ i : Fin 25, checked (127 + i.val) = true := by decide
private theorem check_152 : ∀ i : Fin 25, checked (152 + i.val) = true := by decide
private theorem check_177 : ∀ i : Fin 25, checked (177 + i.val) = true := by decide
private theorem check_202 : ∀ i : Fin 25, checked (202 + i.val) = true := by decide
private theorem check_227 : ∀ i : Fin 25, checked (227 + i.val) = true := by decide
private theorem check_252 : ∀ i : Fin 25, checked (252 + i.val) = true := by decide
private theorem check_277 : ∀ i : Fin 25, checked (277 + i.val) = true := by decide
private theorem check_302 : ∀ i : Fin 25, checked (302 + i.val) = true := by decide
private theorem check_327 : ∀ i : Fin 25, checked (327 + i.val) = true := by decide
private theorem check_352 : ∀ i : Fin 25, checked (352 + i.val) = true := by decide
private theorem check_377 : ∀ i : Fin 25, checked (377 + i.val) = true := by decide
private theorem check_402 : ∀ i : Fin 25, checked (402 + i.val) = true := by decide
private theorem check_427 : ∀ i : Fin 25, checked (427 + i.val) = true := by decide
private theorem check_452 : ∀ i : Fin 25, checked (452 + i.val) = true := by decide
private theorem check_477 : ∀ i : Fin 25, checked (477 + i.val) = true := by decide
private theorem check_502 : ∀ i : Fin 25, checked (502 + i.val) = true := by decide
private theorem check_527 : ∀ i : Fin 25, checked (527 + i.val) = true := by decide
private theorem check_552 : ∀ i : Fin 25, checked (552 + i.val) = true := by decide
private theorem check_577 : ∀ i : Fin 25, checked (577 + i.val) = true := by decide
private theorem check_602 : ∀ i : Fin 25, checked (602 + i.val) = true := by decide
private theorem check_627 : ∀ i : Fin 25, checked (627 + i.val) = true := by decide
private theorem check_652 : ∀ i : Fin 3, checked (652 + i.val) = true := by decide

/-- Every smaller admissible width obeys the proposed equation. -/
theorem before_first_failure (n : ℕ) (hlo : 2≤n) (hhi : n<655) :
    ∃ m, IsLeast {k | Spans n k} m ∧ IsLeast {k | Special n k} m := by
  apply check_implies n hlo
  by_cases h2 : n<27
  · have hh := check_2 ⟨n-2,by omega⟩
    simpa only [show 2+(n-2)=n by omega] using hh
  by_cases h27 : n<52
  · have hh := check_27 ⟨n-27,by omega⟩
    simpa only [show 27+(n-27)=n by omega] using hh
  by_cases h52 : n<77
  · have hh := check_52 ⟨n-52,by omega⟩
    simpa only [show 52+(n-52)=n by omega] using hh
  by_cases h77 : n<102
  · have hh := check_77 ⟨n-77,by omega⟩
    simpa only [show 77+(n-77)=n by omega] using hh
  by_cases h102 : n<127
  · have hh := check_102 ⟨n-102,by omega⟩
    simpa only [show 102+(n-102)=n by omega] using hh
  by_cases h127 : n<152
  · have hh := check_127 ⟨n-127,by omega⟩
    simpa only [show 127+(n-127)=n by omega] using hh
  by_cases h152 : n<177
  · have hh := check_152 ⟨n-152,by omega⟩
    simpa only [show 152+(n-152)=n by omega] using hh
  by_cases h177 : n<202
  · have hh := check_177 ⟨n-177,by omega⟩
    simpa only [show 177+(n-177)=n by omega] using hh
  by_cases h202 : n<227
  · have hh := check_202 ⟨n-202,by omega⟩
    simpa only [show 202+(n-202)=n by omega] using hh
  by_cases h227 : n<252
  · have hh := check_227 ⟨n-227,by omega⟩
    simpa only [show 227+(n-227)=n by omega] using hh
  by_cases h252 : n<277
  · have hh := check_252 ⟨n-252,by omega⟩
    simpa only [show 252+(n-252)=n by omega] using hh
  by_cases h277 : n<302
  · have hh := check_277 ⟨n-277,by omega⟩
    simpa only [show 277+(n-277)=n by omega] using hh
  by_cases h302 : n<327
  · have hh := check_302 ⟨n-302,by omega⟩
    simpa only [show 302+(n-302)=n by omega] using hh
  by_cases h327 : n<352
  · have hh := check_327 ⟨n-327,by omega⟩
    simpa only [show 327+(n-327)=n by omega] using hh
  by_cases h352 : n<377
  · have hh := check_352 ⟨n-352,by omega⟩
    simpa only [show 352+(n-352)=n by omega] using hh
  by_cases h377 : n<402
  · have hh := check_377 ⟨n-377,by omega⟩
    simpa only [show 377+(n-377)=n by omega] using hh
  by_cases h402 : n<427
  · have hh := check_402 ⟨n-402,by omega⟩
    simpa only [show 402+(n-402)=n by omega] using hh
  by_cases h427 : n<452
  · have hh := check_427 ⟨n-427,by omega⟩
    simpa only [show 427+(n-427)=n by omega] using hh
  by_cases h452 : n<477
  · have hh := check_452 ⟨n-452,by omega⟩
    simpa only [show 452+(n-452)=n by omega] using hh
  by_cases h477 : n<502
  · have hh := check_477 ⟨n-477,by omega⟩
    simpa only [show 477+(n-477)=n by omega] using hh
  by_cases h502 : n<527
  · have hh := check_502 ⟨n-502,by omega⟩
    simpa only [show 502+(n-502)=n by omega] using hh
  by_cases h527 : n<552
  · have hh := check_527 ⟨n-527,by omega⟩
    simpa only [show 527+(n-527)=n by omega] using hh
  by_cases h552 : n<577
  · have hh := check_552 ⟨n-552,by omega⟩
    simpa only [show 552+(n-552)=n by omega] using hh
  by_cases h577 : n<602
  · have hh := check_577 ⟨n-577,by omega⟩
    simpa only [show 577+(n-577)=n by omega] using hh
  by_cases h602 : n<627
  · have hh := check_602 ⟨n-602,by omega⟩
    simpa only [show 602+(n-602)=n by omega] using hh
  by_cases h627 : n<652
  · have hh := check_627 ⟨n-627,by omega⟩
    simpa only [show 627+(n-627)=n by omega] using hh
  by_cases h652 : n<655
  · have hh := check_652 ⟨n-652,by omega⟩
    simpa only [show 652+(n-652)=n by omega] using hh
  omega

#print axioms before_first_failure
end LatticeRectangle
