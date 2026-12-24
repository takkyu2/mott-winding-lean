module

public import Mott.Uphill

/-! # After its own stopping point a high path misses every inspected line -/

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


def Fresh (z : α) (n : ℕ) := ∀ l, 0 < l → l ≤ n → I.path z l ∉ R.starts

theorem match_line (hz : z ∈ R.starts) (hw : w ∈ R.starts)
    (hf : I.Fresh z n) (hg : I.Fresh w m) (hl : m ≤ R.length (D.run c) w)
    (he : I.path z n = back (D.run c) w m) : z = w ∧ n = m := by
  induction m generalizing n with
  | zero =>
    rw [back_zero] at he
    rcases n.eq_zero_or_pos with rfl|hn
    · exact ⟨he,rfl⟩
    exact (hf n hn le_rfl (he.symm ▸ hw)).elim
  | succ m ih =>
    cases n with
    | zero =>
      rw [path_zero,← I.through_line hw hl] at he
      exact (hg _ (Nat.succ_pos _) le_rfl (he ▸ hz)).elim
    | succ n =>
      have hh := I.up_locked n (z := z) (by
        rw [he]; exact R.locks hw (Nat.succ_pos _) hl)
      rw [he,apply_back] at hh
      obtain ⟨hz',hn⟩ := ih (n := n) (fun l ha hb => hf l ha (by omega))
        (fun l ha hb => hg l ha (by omega)) (by omega) hh.symm
      exact ⟨hz',congrArg Nat.succ hn⟩

theorem free_after (hz : z ∈ R.starts) (hf : I.Fresh z n)
    (hg : ∀ w ∈ R.starts, I.Fresh w (R.length (D.run c) w))
    (hl : R.length (D.run c) z < n) : ¬R.locked (D.run c) (I.path z n) := by
  rintro ⟨w,hw,m,_,hm,he⟩
  obtain ⟨rfl,rfl⟩ := I.match_line hz hw hf (fun l ha hb => hg w hw l ha (hb.trans hm))
    hm he.symm
  exact hl.not_ge hm

end Current
end Mott
