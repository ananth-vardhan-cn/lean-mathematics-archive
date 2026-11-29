import Mathlib

open List Finset
namespace BinaryPalindromes
abbrev Word := List Bool

def pals (w : Word) : Finset Word := w.sublists.toFinset.filter (fun v => v ≠ [] ∧ v.reverse = v)
def count (w : Word) := (pals w).card

@[simp] theorem mem_pals {w v : Word} : v ∈ pals w ↔ v <+ w ∧ v ≠ [] ∧ v.reverse = v := by
  simp [pals,List.mem_sublists]

def shell (a : Bool) (u : Word) (b : Bool) : Word := a :: (u ++ [b])
def wrap (a : Bool) (u : Word) : Word := shell a u a

def wrapEmb (a : Bool) : Word ↪ Word := ⟨wrap a,by
  intro u v h
  simpa [wrap,shell] using h⟩

private theorem pal_shape {v : Word} (hn : v ≠ []) (hr : v.reverse = v) :
    ∃ a, v = [a] ∨ ∃ u, v = wrap a u ∧ u.reverse = u := by
  cases v with
  | nil => contradiction
  | cons a t =>
    induction t using List.reverseRecOn with
    | nil => exact ⟨a,Or.inl rfl⟩
    | append_singleton t b _ =>
      have e : b = a ∧ t.reverse ++ [a] = t ++ [b] := by simpa using hr
      obtain ⟨rfl,ht⟩ := e
      exact ⟨b,Or.inr ⟨t,rfl,by simpa using ht⟩⟩

private def bucket (a : Bool) (v : Word) := insert [a] ((insert [] (pals v)).map (wrapEmb a))

private theorem bucket_mem {a : Bool} {v t : Word} : t ∈ bucket a v ↔
    t = [a] ∨ ∃ u, (u <+ v ∧ u.reverse = u) ∧ t = wrap a u := by
  simp only [bucket,Finset.mem_insert,Finset.mem_map,mem_pals]
  constructor
  · rintro (e | ⟨u,hu,rfl⟩)
    · exact .inl e
    · refine .inr ⟨u,?_,rfl⟩
      rcases hu with rfl | ⟨hs,_,hr⟩
      · simp
      · exact ⟨hs,hr⟩
  · rintro (e | ⟨u,⟨hu,hr⟩,rfl⟩)
    · exact .inl e
    · refine .inr ⟨u,?_,rfl⟩
      by_cases he : u = []
      · exact .inl he
      · exact .inr ⟨hu,he,hr⟩

private theorem bucket_card (a : Bool) (v : Word) : (bucket a v).card = 2+count v := by
  have hn : [a] ∉ (insert [] (pals v)).map (wrapEmb a) := by
    rintro h; obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h
    have := congrArg List.length hu
    simp [wrapEmb,wrap,shell] at this
  have hnil : [] ∉ pals v := by simp
  rw [bucket,card_insert_of_notMem hn,card_map,card_insert_of_notMem hnil,count]
  omega

private theorem disjoint_buckets (a : Bool) (v w : Word) : Disjoint (bucket a v) (bucket (!a) w) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  rcases bucket_mem.mp hu with e | ⟨p,_,e⟩ <;>
    rcases bucket_mem.mp hv with f | ⟨q,_,f⟩ <;>
    rw [e] at f <;> cases a <;> simp [shell,wrap] at f

theorem strip {a b c d : Bool} {u v : Word} (h : shell a u b <+ shell c v d) : u <+ v := by
  have h' : u ++ [b] <+ v ++ [d] := h.of_cons_cons
  have h'' : b :: u.reverse <+ d :: v.reverse := by simpa using h'.reverse
  simpa using h''.of_cons_cons.reverse

theorem discard_left {a b : Bool} {u v : Word} (hne : a ≠ b) (h : a::u <+ b::v) : a::u <+ v :=
  (List.cons_sublist_cons'.mp h).resolve_right (fun h' => hne h'.1)

theorem discard_right {a b : Bool} {u v : Word} (hne : a ≠ b) (h : u++[a] <+ v++[b]) : u++[a] <+ v := by
  have hrev : a :: u.reverse <+ b :: v.reverse := by simpa using h.reverse
  simpa using (discard_left hne hrev).reverse

private theorem cover_sub {a : Bool} {v w s : Word}
    (h₁ : ∀ u, wrap a u <+ s → u <+ v) (h₂ : ∀ u, wrap (!a) u <+ s → u <+ w) :
    pals s ⊆ bucket a v ∪ bucket (!a) w := by
  intro t ht
  obtain ⟨hts,hn,hr⟩ := mem_pals.mp ht
  obtain ⟨b,e | ⟨u,e,hu⟩⟩ := pal_shape hn hr
  · subst t
    by_cases hb : b=a
    · exact Finset.mem_union_left _ (bucket_mem.mpr (.inl (by rw [hb])))
    · have hba : b = !a := by cases b <;> cases a <;> simp_all
      exact Finset.mem_union_right _ (bucket_mem.mpr (.inl (by rw [hba])))
  · subst t
    by_cases hb : b=a
    · subst b
      exact Finset.mem_union_left _ (bucket_mem.mpr (.inr ⟨u,⟨h₁ _ hts,hu⟩,rfl⟩))
    · have hba : b = !a := by cases b <;> cases a <;> simp_all
      subst b
      exact Finset.mem_union_right _ (bucket_mem.mpr (.inr ⟨u,⟨h₂ _ hts,hu⟩,rfl⟩))

private theorem shell_sub {a b : Bool} {u v : Word} (h : u <+ v) : shell a u b <+ shell a v b :=
  (h.append_right [b]).cons₂ a

private theorem bucket_sub {a : Bool} {v w : Word} (hv : wrap a v <+ w) : bucket a v ⊆ pals w := by
  intro z hz
  rcases bucket_mem.mp hz with rfl | ⟨u,⟨hu,hr⟩,rfl⟩
  · exact mem_pals.mpr ⟨(List.singleton_sublist.mpr (by simp [wrap,shell])).trans hv,by simp,by simp⟩
  · exact mem_pals.mpr ⟨(shell_sub hu).trans hv,by simp [wrap,shell],by simp [wrap,shell,hr]⟩

theorem cover_card {a : Bool} {v w s : Word}
    (h₁ : ∀ u, wrap a u <+ s → u <+ v) (h₂ : ∀ u, wrap (!a) u <+ s → u <+ w) :
    count s ≤ 4 + count v + count w := by
  have hv := card_le_card (cover_sub h₁ h₂)
  rw [card_union_of_disjoint (disjoint_buckets _ _ _),bucket_card,bucket_card] at hv
  unfold count at *; omega

theorem lower_card {a : Bool} {v w s : Word} (h₁ : wrap a v <+ s) (h₂ : wrap (!a) w <+ s) :
    4 + count v + count w ≤ count s := by
  have hv := card_le_card (union_subset (bucket_sub h₁) (bucket_sub h₂))
  rw [card_union_of_disjoint (disjoint_buckets _ _ _),bucket_card,bucket_card] at hv
  unfold count at *; omega

end BinaryPalindromes
