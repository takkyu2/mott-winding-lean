module

public import Mott.Readout

/-! # One period of the compressed clock is exactly one physical turn -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M Q b d : ℕ}


theorem dial_pos (π : Reel p n m) (a : Fin p) (t : Stamp n m) :
    (dial π ^ serial t) (sectionAt (0,0) a) = markPort π t a := by
  refine tick_induction (A := fun s => (dial π ^ serial s) (sectionAt (0,0) a) =
    markPort π s a) (by rw [serial_zero,pow_zero,mark_zero]; rfl) ?_ t
  intro s hs ih
  rw [serial_tick hs,pow_succ',Perm.mul_apply,ih,mark_step,ite_eq_right hs]; rfl

theorem dial_turn (π : Reel p n m) (a : Fin p) :
    (dial π ^ ((m+1)*(n+1))) (sectionAt (0,0) a) = sectionAt (0,0) (turn π a) := by
  have ht : tick n m (terminal n m) = (0,0) := by simp [terminal]
  have he : serial (terminal n m)+1 = (m+1)*(n+1) := by
    simp [serial_val,terminal]; ring
  rw [← he,pow_succ',Perm.mul_apply,dial_pos,mark_step,ite_eq_left rfl,ht,mark_zero]

theorem Stage.machine_turn [DecidableEq ι] (D : Stage ι (Stamp N M) p)
    (σ : Wiring p) (c : Toss ι) (a : Fin p) :
    ((D.machine σ).run c ^ ((M+1)*(N+1))) (sectionAt (0,0) a) =
      sectionAt (0,0) ((σ * turn (D.reel c)) a) := by
  rw [D.as_dial,dial_turn,seam_turn]

set_option synthInstance.maxSize 512

theorem Book.board_turn {K : ℕ} [NeZero K] [NeZero p] [DecidableEq τ]
    (B : Book τ L K n m p d) {π : Reel p n m} (α : Stamp N M ≃ τ)
    (hπ : B.chart.Follows π) (c : Toss B.Mark)
    (ha : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i)))) (a : Fin p) :
    ((B.switchboard α hπ).run c ^ ((M+1)*(N+1))) (sectionAt (0,0) a) =
      sectionAt (0,0) (turn (B.contacts.replace c π) a) := by
  rw [B.turn_layers hπ,← (B.panel hπ).arranged c B.cal.layer α ha]
  exact (B.boardStage α hπ).machine_turn _ _ _

end Mott
