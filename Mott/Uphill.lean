module

public import Mott.Current

/-! # A single upstream trajectory at least as high as the incoming current -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

variable {α : Type} {g f : Perm α} {z u : α} {C S : ℕ}

variable [DecidableEq ι] {D : Switches ι α} {c y : Toss ι}

variable [Fintype ι]  {R : Survey α} {P : Finset α}

namespace Current
variable (I : Current R D P c) {v w : α}


def Legal (v w : α) : Prop :=
  D.Leads v w ∧ I.inflow w ≤ I.outflow v ∧
    (R.locked (D.run c) v → D.run c v = w) ∧
    (R.locked (D.run c) ((D.run c).symm w) → D.run c v = w)

theorem climb_exists (w : α) : ∃ v, I.Legal v w := by
  obtain ⟨v,rfl⟩ := (D.run c).surjective w
  rcases I.climb v with he|⟨z,hl,hz,he⟩
  · exact ⟨v,⟨c,rfl⟩,he.ge,fun _ => rfl,fun _ => rfl⟩
  by_cases h : R.locked (D.run c) v
  · exact ⟨v,⟨c,rfl⟩,(I.line h).le,fun _ => rfl,fun _ => rfl⟩
  exact ⟨z,hl,he.le,fun H => (hz H).elim,fun H => (h (by simpa using H)).elim⟩

def up (w : α) := (I.climb_exists w).choose
def path (z : α) (l : ℕ) := I.up^[l] z

@[simp] theorem path_zero (z : α) : I.path z 0 = z := rfl
theorem path_next (z : α) (l : ℕ) : I.path z (l+1) = I.up (I.path z l) :=
  Function.iterate_succ_apply' _ _ _
theorem path_add (z : α) (l r : ℕ) : I.path z (l+r) = I.path (I.path z l) r := by
  rw [path,path,path,Nat.add_comm,Function.iterate_add_apply]

theorem edge (z : α) (l : ℕ) : I.Legal (I.path z (l+1)) (I.path z l) := by
  rw [path_next]; exact (I.climb_exists _).choose_spec

theorem up_locked (l : ℕ) (h : R.locked (D.run c) (I.path z (l+1))) :
    D.run c (I.path z (l+1)) = I.path z l := (I.edge z l).2.2.1 h

theorem through_line (hz : z ∈ R.starts) (hl : n ≤ R.length (D.run c) z) :
    I.path z n = back (D.run c) z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (D.run c).symm (I.path z n) = back (D.run c) z (n+1) :=
      (D.run c).symm_apply_eq.mpr (by rw [ih (by omega),apply_back])
    have hh := (I.edge z n).2.2.2 (by rw [he]; exact R.locks hz (Nat.succ_pos _) hl)
    apply (D.run c).injective
    rw [hh,ih (by omega),apply_back]

theorem high_out (z : α) (h : ∀ l, 0 < l → l < n → I.path z l ∉ R.starts)
    (hn : 0 < n) : I.inflow z ≤ I.outflow (I.path z n) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    refine le_trans ?_ (I.edge z n).2.1
    by_cases hh : n = 0
    · subst n; exact le_rfl
    have hl := ih (fun l h₁ h₂ => h l h₁ (by omega)) (by omega)
    by_cases hp : I.path z n ∈ P
    · rw [I.pin hp,flag_zero (h n (by omega) (by omega))] at hl
      exact hl.trans (I.in_unit _).1
    rwa [I.relay hp]

end Current
end Mott
