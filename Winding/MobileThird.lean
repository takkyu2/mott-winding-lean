module

public import Winding.MobilePulse

/-! # Reindexing ordered triples at the root before freezing a daughter -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
theorem rooted_triples (f : Perm α) (p : α) (F : Trifun α) (H : Bifun α)
    (hz : ∀ A B C, p ∉ A → p ∉ B → F A B C = 0)
    (he : ∀ A B C, F B A C = F A B C)
    (hh : ∀ B ∈ (loops f).erase (loop f p), ∀ C,
      F (loop f p) B C = H (loop f p ∪ B) C)
    (ho : ∀ U, ¬Twin f U p → ∀ C, H U C = 0) :
    triAll f F = 2 * ∑ U, ∑ C ∈ outside f U, H U C := by
  let G := fun A B => ∑ C ∈ ((loops f).erase A).erase B, F A B C
  have hu : ∀ A B, p ∉ A → p ∉ B → G A B = 0 :=
    fun A B ha hb => sum_eq_zero fun C _ => hz A B C ha hb
  have hv : ∀ A B, G B A = G A B := by
    intro A B
    unfold G
    rw [erase_right_comm]
    exact sum_congr rfl fun C _ => he A B C
  change pairAll f G = _
  rw [pairs_symmetric f p G hu hv,sides]
  congr 1
  let K : Bifun α := fun U _ => ∑ C ∈ outside f U, H U C
  refine Eq.trans ?_ ((partner_index p f K).trans ?_)
  · refine sum_congr rfl fun B hB => ?_
    unfold G K
    rw [outer_union (listed f p) (mem_erase.mp hB).2]
    exact sum_congr rfl fun C _ => hh B hB C
  refine sum_congr rfl fun U _ => ?_
  split
  · rfl
  next hn => exact (sum_eq_zero fun C _ => ho U hn C).symm

theorem third_comm {κ : Type} (f : Perm α) (s : Finset κ) (F : κ → Trifun α) :
    ∑ k ∈ s, triAll f (F k) = triAll f (fun A B C => ∑ k ∈ s, F k A B C) := by
  unfold triAll
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_comm

end Mott.Wind.Mobile
