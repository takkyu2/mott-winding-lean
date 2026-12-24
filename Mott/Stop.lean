module

public import Mott.Back

/-! # Finite stopping rules on real trajectories -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

variable {α : Type} {g f : Perm α} {z u : α} {C S : ℕ}


theorem back_injective (g : Perm α) (k : ℕ) : Function.Injective (fun z => back g z k) :=
  (g.symm ^ k : Perm α).injective

def asks (g : Perm α) (z : α) (l : ℕ) (u : α) :=
  ∃ a, 0 < a ∧ a ≤ l ∧ back g z a = u

theorem same_back (h : ∀ u, asks g z n u → f u = g u) {a} (ha : a ≤ n) :
    back f z a = back g z a := by
  induction a with
  | zero => simp
  | succ a ih =>
    apply f.injective
    rw [apply_back,h _ ⟨_,Nat.succ_pos _,ha,rfl⟩,apply_back,ih (by omega)]

theorem same_asks (h : ∀ u, asks g z n u → f u = g u) :
    asks f z n u ↔ asks g z n u := by
  unfold asks
  exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun ha => by
    rw [same_back h ha]

/-- Check at multiples of the row length, including zero. -/
def Enough (g : Perm α) (N C : ℕ) (A : α → Prop) (z : α) (l : ℕ) :=
  l = C ∨ A (back g z (l*(N+1)))

theorem enough (g : Perm α) (N C : ℕ) (A : α → Prop) (z : α) :
    ∃ l, Enough g N C A z l := ⟨C,.inl rfl⟩

def stopAt (g : Perm α) (N C : ℕ) (A : α → Prop) (z : α) :=
  Nat.find (enough g N C A z)

variable {A : α → Prop}

theorem stop_ends : Enough g N C A z (stopAt g N C A z) :=
  Nat.find_spec (enough _ _ _ _ _)

theorem stop_le {i} (hi : Enough g N C A z i) : stopAt g N C A z ≤ i :=
  Nat.find_min' (enough _ _ _ _ _) hi

theorem stop_limit : stopAt g N C A z ≤ C := stop_le (.inl rfl)

theorem stop_success (h : ∃ l ≤ C, A (back g z (l*(N+1)))) :
    A (back g z (stopAt g N C A z * (N+1))) := by
  obtain ⟨l,hl,hw⟩ := h
  rcases (stop_ends (g := g) (N := N) (C := C) (A := A) (z := z)) with he|he
  · have hh := stop_le (C := C) (A := A) (z := z) (N := N) (g := g) (i := l) (.inr hw)
    rwa [le_antisymm hh (hl.trans_eq he.symm)]
  exact he

def fixedLine (g : Perm α) (N C : ℕ) (A : α → Prop) (z : α) :=
  asks g z (stopAt g N C A z * (N+1))

theorem same_stop (h : ∀ u, fixedLine g N C A z u → f u = g u) :
    stopAt f N C A z = stopAt g N C A z := by
  have hh (l) (hl : l ≤ stopAt g N C A z) : Enough f N C A z l ↔ Enough g N C A z l := by
    rw [Enough,Enough,same_back h (Nat.mul_le_mul_right _ hl)]
  have hf := stop_le ((hh _ le_rfl).mpr stop_ends)
  exact le_antisymm hf (stop_le ((hh _ hf).mp stop_ends))

theorem same_fixed (h : ∀ u, fixedLine g N C A z u → f u = g u) :
    fixedLine f N C A z u ↔ fixedLine g N C A z u := by
  rw [fixedLine,fixedLine,same_stop h]
  exact same_asks h

end Mott
