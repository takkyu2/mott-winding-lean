module

public import Mott.Round

/-! # The split-or-join rule, including the lengths of both possible short daughters -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {p t r : ℕ} {f g : Wiring p} {i j a b : Fin p}


def exchangeAt (f : Wiring p) (i j : Fin p) := f * swap i j

theorem exchange_flip (f : Wiring p) (i j : Fin p) : FlipAt f (exchangeAt f i j) i j :=
  ⟨by simp [exchangeAt],by simp [exchangeAt],
    fun _ ha hb => by rw [exchangeAt,Perm.mul_apply,swap_apply_of_ne_of_ne ha hb]⟩

theorem pin_pair (h : f.SameCycle i j) (hn : i ≠ j) :
    nextPin f {i,j} i = j := by
  have he : i ∉ shadow f (orbit f i).card ∅ := by simp [shadow]
  exact (orbit_short h le_rfl).pin hn he

theorem FlipAt.join (h : FlipAt f g i j) (hn : ¬f.SameCycle i j) :
    Short g (orbit f i).card j i := by
  obtain ⟨r,hr,he,hf⟩ := orbit_distance
    (show f.SameCycle (f i) i from Perm.sameCycle_apply_left.mpr .rfl)
  rw [orbit_eq (show f.SameCycle (f i) i from Perm.sameCycle_apply_left.mpr .rfl)] at hr
  have ht (a : ℕ) (ha : a ≤ r) : (g^(a+1)) j = (f^a) (f i) := by
    induction a with
    | zero => simpa using h.second
    | succ a ih =>
      have hn' : (f^a) (f i) ≠ j := by
        intro he
        exact hn (he ▸ (show f.SameCycle i ((f^a) (f i)) from
          Perm.sameCycle_pow_right.mpr (Perm.sameCycle_apply_right.mpr .rfl)))
      rw [pow_succ' g,Perm.mul_apply,ih (by omega),h.other _ (hf a ha) hn',
        pow_succ' f,Perm.mul_apply]
  exact ⟨r+1,hr,(ht _ le_rfl).trans he⟩

theorem FlipAt.moved_arc (h : FlipAt f g i j) (ha : Arc f {i,j} i a) :
    ∃ b, Arc g {i,j} j b ∧ g b = f a := by
  induction ha with
  | start _ => exact ⟨j,.start (by simp),h.second⟩
  | @pass x _ hn ih =>
    obtain ⟨u,hu,he⟩ := ih
    have hv : Arc g {i,j} j (f x) := by rw [← he] at hn ⊢; exact hu.pass hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨f x,hv,h.other _ hn.1 hn.2⟩

theorem FlipAt.split (h : FlipAt f g i j) (hne : i ≠ j) (hs : f.SameCycle i j) :
    ¬g.SameCycle i j := by
  intro he
  have hf := next_arrival f (mem_insert_self i {j})
  rw [pin_pair hs hne] at hf
  obtain ⟨b,hb,ht⟩ := h.moved_arc hf.2
  rw [apply_symm_apply] at ht
  have hg := next_arrival g (mem_insert_self j {i})
  rw [pin_pair he.symm hne.symm,pair_comm] at hg
  have h' : Arrival g {i,j} j j := ⟨by simp,by rw [show g.symm j = b from g.symm_apply_eq.mpr ht.symm]; exact hb⟩
  exact hne (hg.unique h')

theorem FlipAt.cases (h : FlipAt f g i j) (hne : i ≠ j) :
    (¬f.SameCycle i j ∧ g.SameCycle i j) ∨ (f.SameCycle i j ∧ ¬g.SameCycle i j) := by
  by_cases hf : f.SameCycle i j
  · exact .inr ⟨hf,h.split hne hf⟩
  exact .inl ⟨hf,(h.join hf).same.symm⟩

end Mott
