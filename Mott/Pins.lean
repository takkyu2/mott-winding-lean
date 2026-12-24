module

public import Mott.Arcs

/-! # Invariance of the next-pin permutation under changing an unused branch -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {α : Type} {f g : Perm α} {P T E : Finset α} {i j x y a b : α}


theorem Live.mono (h : Live f E x) (he : E ⊆ P) : Live f P x := by
  obtain ⟨p,hp,hi⟩ := h
  exact ⟨p,he hp,hi⟩

theorem live_step (f : Perm α) (P : Finset α) (x : α) : Live f P (f x) ↔ Live f P x := by
  simp only [Live,Perm.sameCycle_apply_right]

/-- Changing a single switch exchanges the two successors. -/
structure FlipAt (f g : Perm α) (a b : α) : Prop where
  first : g a = f b
  second : g b = f a
  other : ∀ x, x ≠ a → x ≠ b → g x = f x

theorem FlipAt.symm (h : FlipAt f g a b) : FlipAt g f a b :=
  ⟨h.second.symm,h.first.symm,fun x hx hy => (h.other x hx hy).symm⟩

theorem FlipAt.swap (h : FlipAt f g a b) : FlipAt f g b a :=
  ⟨h.second,h.first,fun x hx hy => h.other x hy hx⟩

def Uses (f : Perm α) (P : Finset α) (i a b : α) := Arc f P i a ∨ Arc f P i b

def users (f : Perm α) (P : Finset α) (a b : α) :=
  P.filter fun i => Uses f P i a b

theorem mem_users : i ∈ users f P a b ↔ Uses f P i a b := by
  rw [users,mem_filter]
  exact and_iff_right_of_imp fun h => h.elim Arc.mem Arc.mem

/-- A visit to the switch is detected before knowing its value. -/
theorem Arc.prefix (h : Arc f P i x) (he : FlipAt f g a b) :
    Arc g P i x ∨ (Arc f P i a ∧ Arc g P i a) ∨ (Arc f P i b ∧ Arc g P i b) := by
  induction h with
  | start hi => exact .inl (.start hi)
  | @pass y hy hn ih =>
    rcases ih with hg|hit
    · by_cases ha : y = a
      · subst y; exact .inr (.inl ⟨hy,hg⟩)
      by_cases hb : y = b
      · subst y; exact .inr (.inr ⟨hy,hg⟩)
      rw [← he.other y ha hb] at hn ⊢
      exact .inl (hg.pass hn)
    exact .inr hit

theorem Uses.flip (h : Uses f P i a b) (he : FlipAt f g a b) : Uses g P i a b := by
  rcases h with h|h
  · rcases h.prefix he with h|h|h
    · exact .inl h
    · exact .inl h.2
    · exact .inr h.2
  · rcases h.prefix he with h|h|h
    · exact .inr h
    · exact .inl h.2
    · exact .inr h.2

theorem FlipAt.users_eq (he : FlipAt f g a b) (P : Finset α) :
    users f P a b = users g P a b := by
  ext i; rw [mem_users,mem_users]
  exact ⟨fun h => h.flip he,fun h => h.flip he.symm⟩

theorem users_card (f : Perm α) (P : Finset α) (a b : α) :
    (users f P a b).card ≤ 2 := by
  let U := fun x => P.filter fun i => Arc f P i x
  have h (x) : (U x).card ≤ 1 := card_le_one.mpr fun _ hi _ hj =>
    (mem_filter.mp hi).2.unique (mem_filter.mp hj).2
  have hs : users f P a b ⊆ U a ∪ U b := by
    intro i hi
    rcases mem_users.mp hi with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨he.mem,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he.mem,he⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (h _) (h _)))

theorem FlipAt.arc_fixed (he : FlipAt f g a b) (ha : Arc f P i a)
    (hb : Arc f P j b) (hn : i ≠ j) : Arc g P i a := by
  rcases ha.prefix he with h|h|h
  · exact h
  · exact h.2
  exact (hn (h.1.unique hb)).elim

theorem FlipAt.sends_live (x : α) (he : FlipAt f g a b) (ha : Live g P a)
    (hb : Live g P b) : Live g P (f x) ∨ ¬Live g P x := by
  by_cases h' : Live g P x
  · left
    by_cases hxa : x = a
    · subst x; rw [← he.second,live_step]; exact hb
    by_cases hxb : x = b
    · subst x; rw [← he.first,live_step]; exact ha
    rw [← he.other x hxa hxb,live_step]; exact h'
  exact .inr h'

variable [Finite α]

theorem FlipAt.live_mono (he : FlipAt f g a b) (ha : Live g P a) (hb : Live g P b)
    (h : Live f P x) : Live g P x := by
  obtain ⟨j,hj⟩ := h.arc
  clear h
  induction hj with
  | start hi => exact ⟨_,hi,.rfl⟩
  | pass _ _ ih => exact (he.sends_live _ ha hb).resolve_right (not_not.mpr ih)

theorem FlipAt.live_iff (he : FlipAt f g a b) (ha : Arc f P i a)
    (hb : Arc f P j b) (hn : i ≠ j) (x : α) : Live f P x ↔ Live g P x :=
  ⟨he.live_mono (he.arc_fixed ha hb hn).live (he.swap.arc_fixed hb ha hn.symm).live,
   he.symm.live_mono ha.live hb.live⟩

/-- If a set of pins has no exit, each of its cycles avoids the other pins. -/
theorem avoids_iff [DecidableEq α] (hd : Disjoint T E) :
    (∀ i ∈ T, ¬ Live f E i) ↔ ∀ i ∈ T, nextPin f (T ∪ E) i ∈ T := by
  constructor
  · intro h i hi
    have hp := next_mem f (mem_union_left E hi)
    exact (mem_union.mp hp).resolve_right (fun hh => h i hi
      ⟨_,hh,(next_same _ _ _).symm⟩)
  intro h i hi hl
  obtain ⟨j,hj,hc⟩ := hl
  have he : ∃ p ∈ T, Arc f (T ∪ E) p j := by
    refine follow (A := fun x => ∃ p ∈ T, Arc f (T ∪ E) p x)
      ⟨i,hi,.start (mem_union_left _ hi)⟩ hc.symm ?_
    rintro x ⟨p,hp,ha⟩
    by_cases hx : f x ∈ T ∪ E
    · have har : Arrival f (T ∪ E) p (f x) := ⟨hx,by simpa using ha⟩
      have hh := h p hp
      rw [(next_arrival _ (mem_union_left E hp)).unique har] at hh
      exact ⟨_,hh,.start hx⟩
    exact ⟨_,hp,ha.pass hx⟩
  obtain ⟨p,hp,ha⟩ := he
  exact disjoint_left.mp hd (ha.stop (mem_union_right _ hj) ▸ hp) hj

theorem FlipAt.next_fixed (he : FlipAt f g a b) (h : i ∉ users f P a b) :
    nextPin f P i = nextPin g P i := by
  by_cases hi : i ∈ P
  · refine next_transfer hi fun x hx => (he.other x ?_ ?_).symm
    · rintro rfl; exact h (mem_users.mpr (.inl hx))
    · rintro rfl; exact h (mem_users.mpr (.inr hx))
  change nextAt f P i = nextAt g P i
  simp [nextAt,hi]

theorem FlipAt.next_eq (he : FlipAt f g a b) (h : (users f P a b).card ≤ 1) :
    nextPin f P = nextPin g P := by
  ext i
  by_cases hi : i ∈ users f P a b
  · obtain ⟨j,hj⟩ := (nextPin g P).surjective (nextPin f P i)
    by_cases hj' : j ∈ users f P a b
    · have hji := card_le_one.mp h j hj' i hi
      subst j; exact hj.symm
    have e := (nextPin f P).injective ((he.next_fixed hj').trans hj)
    exact (hj' (e.symm ▸ hi)).elim
  exact he.next_fixed hi

end Mott
