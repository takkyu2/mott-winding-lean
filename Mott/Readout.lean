module

public import Mott.System

/-! # Chronological order for the calendar with guard layers -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M Q b d : ℕ}


def readout (h : (M+1)*(N+1) = Q*b) : Stamp N M ≃ (Fin Q × Fin b) :=
  (finProdFinEquiv.trans (finCongr h)).trans finProdFinEquiv.symm

theorem Blocks.respects (H : Blocks Q b d m) {u v : Fin Q × Fin b}
    (h : finProdFinEquiv u < finProdFinEquiv v) :
    H.calendar.layer u < H.calendar.layer v := by
  change u.2.val + b*u.1.val < v.2.val + b*v.1.val at h
  change (H.tickAt u).val < (H.tickAt v).val
  rcases lt_trichotomy u.1 v.1 with ht|ht|ht
  · have := H.tick_lt ht; omega
  · rw [ht] at h
    simp only [tickAt,ht]; omega
  have he := Nat.mul_le_mul_left b (show v.1.val+1 ≤ u.1.val from ht)
  rw [Nat.mul_succ] at he
  omega

theorem Blocks.ordered (H : Blocks Q b d m) (h : (M+1)*(N+1) = Q*b) :
    StrictMono (fun i => H.calendar.layer (readout h (finProdFinEquiv.symm i))) := by
  intro i j hij
  apply H.respects
  simp only [readout,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact hij

set_option synthInstance.maxSize 512

theorem Book.clock_section {K : ℕ} [NeZero K] [NeZero p]
    (B : Book (Fin Q × Fin b) L K n m p d) {π : Reel p n m} (hπ : B.chart.Follows π)
    (h : (M+1)*(N+1) = Q*b) (H : Blocks Q b d m) (hB : B.cal = H.calendar)
    (c : Toss B.Mark) :
    SectionOf ((B.switchboard (readout h) hπ).run c) (turn (B.contacts.replace c π))
      (sectionAt (0,0)) := by
  exact B.board_section _ hπ c (by rw [hB]; exact H.ordered h)

end Mott
