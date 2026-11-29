import PalWords
import PalNumbers

open List
namespace BinaryPalindromes

private lemma bool_ne (a : Bool) : (!a) ≠ a := by cases a <;> decide

private theorem same_upper (a b c : Bool) (u : Word) :
    count (shell a (shell b u c) a) ≤ 4 + count (shell b u c) + count u := by
  apply cover_card (a := a)
  · intro v hv; exact strip hv
  · intro v hv
    have hr : wrap (!a) v <+ shell b u c ++ [a] := discard_left (bool_ne a) hv
    have hleft : ((!a)::v)++[!a] <+ shell b u c := discard_right (bool_ne a) hr
    exact strip (a:=!a) (b:=!a) (c:=b) (d:=c) hleft

private theorem diff_upper (a b c : Bool) (u : Word) :
    count (shell a (shell b u c) (!a)) ≤ 4 + count (b::u) + count (u++[c]) := by
  apply cover_card (a := a)
  · intro v hv
    have hr : (a::v)++[a] <+ a::(shell b u c) :=
      discard_right (bool_ne a).symm (show (a::v)++[a] <+ (a::(shell b u c))++[!a] from hv)
    exact strip (a:=a) (b:=a) (c:=a) (d:=c) hr
  · intro v hv
    have hl : wrap (!a) v <+ (shell b u c)++[!a] := discard_left (bool_ne a) hv
    exact strip (a:=!a) (b:=!a) (c:=b) (d:=!a) hl

private theorem split4 {w : Word} (h : 4 ≤ w.length) : ∃ a b u c d, w = shell a (shell b u c) d := by
  cases w with
  | nil => simp at h
  | cons a w => cases w with
    | nil => simp at h
    | cons b w =>
      induction w using List.reverseRecOn with
      | nil => simp at h
      | append_singleton w d _ =>
        induction w using List.reverseRecOn with
        | nil => simp at h
        | append_singleton w c _ => exact ⟨a,b,w,c,d,by simp [shell,List.append_assoc]⟩

private theorem small_word {w : Word} (h : w.length < 4) : count w ≤ M w.length := by
  cases w with
  | nil => decide
  | cons a w => cases w with
    | nil => cases a <;> decide
    | cons b w => cases w with
      | nil => cases a <;> cases b <;> decide
      | cons c w => cases w with
        | nil => cases a <;> cases b <;> cases c <;> decide
        | cons d w => simp at h; omega

theorem universal_bound (w : Word) : count w ≤ M w.length := by
  suffices hh : ∀ n (w : Word), w.length = n → count w ≤ M n by exact hh _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw
    by_cases h4 : n < 4
    · exact hw ▸ small_word (hw ▸ h4)
    obtain ⟨a,b,u,c,d,rfl⟩ := split4 (w:=w) (by omega)
    have hn : n = u.length + 4 := by simp [shell] at hw; omega
    have hu := ih u.length (by omega) u rfl
    have hi := ih (u.length+2) (by omega) (shell b u c) (by simp [shell])
    have hj := ih (u.length+1) (by omega) (b::u) (by simp)
    have hk := ih (u.length+1) (by omega) (u++[c]) (by simp)
    rw [hn,M_step]
    by_cases had : d = a
    · subst d; have he := same_upper a b c u; omega
    · have hda : d = !a := by cases a <;> cases d <;> simp_all
      subst d; have he := diff_upper a b c u; have cv := M_convex u.length; omega

def alternating : ℕ → Bool → Word
  | 0,_ => []
  | n+1,a => a :: alternating n (!a)

@[simp] lemma alternating_length (n : ℕ) (a : Bool) : (alternating n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [alternating,ih]

private lemma alt_snoc (n : ℕ) (a : Bool) : alternating (n+1) a =
    alternating n a ++ [if n%2=0 then a else !a] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a :: alternating (n+1) (!a) = a :: (alternating n (!a) ++ [_])
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one n with he | he
    · simp [he,show (n+1)%2=1 by omega]
    · simp [he,show (n+1)%2=0 by omega]

private lemma even_lower (n : ℕ) (a : Bool) (hn : n%2=0) :
    4 + count (alternating (n+1) (!a)) + count (alternating (n+1) a) ≤ count (alternating (n+4) a) := by
  apply lower_card (a:=a)
  · rw [alt_snoc (n+3) a]
    apply List.sublist_append_of_sublist_left
    rw [alt_snoc (n+2) a, if_pos (by omega)]
    exact List.Sublist.refl _
  · change wrap (!a) (alternating (n+1) a) <+ a :: alternating (n+3) (!a)
    apply List.Sublist.cons
    rw [alt_snoc (n+2) (!a), if_pos (by omega)]
    simp [wrap,shell,alternating]

private lemma odd_lower (n : ℕ) (a : Bool) (hn : n%2=1) :
    4 + count (alternating (n+2) (!a)) + count (alternating n a) ≤ count (alternating (n+4) a) := by
  apply lower_card (a:=a)
  · rw [alt_snoc (n+3) a,if_pos (by omega)]
    exact List.Sublist.refl _
  · change wrap (!a) (alternating n a) <+ a :: alternating (n+3) (!a)
    apply List.Sublist.cons
    rw [alt_snoc (n+2) (!a)]
    apply List.sublist_append_of_sublist_left
    rw [alt_snoc (n+1) (!a),if_pos (by omega)]
    simp [wrap,shell,alternating]

theorem alternating_attains (n : ℕ) (a : Bool) : count (alternating n a) = M n := by
  apply le_antisymm (by simpa using universal_bound (alternating n a))
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hn : n<4
    · interval_cases n <;> cases a <;> decide
    obtain ⟨k,hk⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
    subst n
    rcases Nat.mod_two_eq_zero_or_one k with he | he
    · obtain ⟨j,hj⟩ : ∃ j, k=2*j := ⟨k/2,by omega⟩
      have hc : 2*M (k+1)=M (k+2)+M k := by rw [hj,M_even]
      have l := even_lower k a he
      have u₁ := ih (k+1) (by omega) (!a)
      have u₂ := ih (k+1) (by omega) a
      rw [M_step]; omega
    · have l := odd_lower k a he
      have u₁ := ih (k+2) (by omega) (!a)
      have u₂ := ih k (by omega) a
      rw [M_step]; omega

#print axioms alternating_attains
end BinaryPalindromes
