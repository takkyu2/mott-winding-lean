module

public import Mott.Readout

/-! # Reverse scans on a cyclic clock use each time at most once -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}


def rewind (t : Stamp N M) (l : ℕ) := ((tick N M).symm ^ l : Perm _) t

@[simp] theorem rewind_zero (t : Stamp N M) : rewind t 0 = t := by simp [rewind]

theorem rewind_add (t : Stamp N M) (a b : ℕ) :
    rewind t (a+b) = rewind (rewind t a) b := by
  rw [rewind,rewind,rewind,Nat.add_comm,pow_add,Perm.mul_apply]

@[simp] theorem tick_rewind (t : Stamp N M) (a : ℕ) :
    tick N M (rewind t (a+1)) = rewind t a := by
  rw [rewind_add]; simp [rewind]

theorem tick_serial (t : Stamp N M) :
    serial (tick N M t) = (serial t + 1) % ((M+1)*(N+1)) := by
  rcases eq_or_ne t (terminal N M) with h|h
  · subst t
    have he : serial (terminal N M)+1 = (M+1)*(N+1) := by
      simp [serial_val,terminal]; ring
    rw [he,Nat.mod_self]; simp [terminal]
  rw [← serial_tick h]; exact (Nat.mod_eq_of_lt (finProdFinEquiv (tick N M t)).isLt).symm

theorem rewind_mod (t : Stamp N M) (l : ℕ) :
    (serial (rewind t l)+l) % ((M+1)*(N+1)) = serial t := by
  induction l with
  | zero => rw [rewind_zero,add_zero]; exact Nat.mod_eq_of_lt (finProdFinEquiv t).isLt
  | succ l ih =>
    rw [show serial (rewind t (l+1)) + l.succ = serial (rewind t (l+1)) + 1 + l by omega,
      ← Nat.mod_add_mod,← tick_serial,tick_rewind,ih]

theorem rewind_injective (t : Stamp N M) {a b : ℕ} (ha : a < (M+1)*(N+1))
    (hb : b < (M+1)*(N+1)) (he : rewind t a = rewind t b) : a = b := by
  have hh := (rewind_mod t a).trans (rewind_mod t b).symm
  rw [he] at hh
  have hm : a ≡ b [MOD (M+1)*(N+1)] :=
    Nat.ModEq.add_left_cancel' (serial (rewind t b)) hh
  rw [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hm
  exact hm

def previous (t : Stamp N M) (hl : n ≤ (M+1)*(N+1)) : Fin n ↪ Stamp N M where
  toFun i := rewind t (i.val+1)
  inj' := by
    intro i j h
    rw [← (tick N M).injective.eq_iff,tick_rewind,tick_rewind] at h
    exact Fin.ext (rewind_injective _ (i.isLt.trans_le hl) (j.isLt.trans_le hl) h)

theorem rewind_rev (j : Fin (M+1)) (i : Fin (N+1)) :
    rewind (finRotate _ j,(0 : Fin (N+1))) (i.val+1) = (j,i.rev) := by
  induction i using Fin.induction with
  | zero => rw [Fin.rev_zero]; apply (tick N M).injective; simp
  | succ i ih =>
    apply (tick N M).injective
    rw [tick_rewind,Fin.rev_succ,tick_middle,← Fin.rev_castSucc,← ih]; rfl

theorem rewind_edge (j : Fin (M+1)) :
    rewind (finRotate _ j,(0 : Fin (N+1))) (N+1) = (j,0) := by
  simpa using rewind_rev j (Fin.last N)

open scoped Fin.NatCast

theorem rewind_cut (j : Fin (M+1)) (l : ℕ) :
    rewind (j,(0 : Fin (N+1))) (l*(N+1)) = (j-(l:Fin (M+1)),0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_mul,rewind_add,ih,Nat.cast_succ,← sub_sub]
    have h : ∀ a : Fin (M+1), rewind (a,(0 : Fin (N+1))) (N+1) = (a-1,0) := by
      intro a
      have hf : finRotate _ (a-1) = a := by rw [finRotate_apply]; exact sub_add_cancel a 1
      have he := rewind_edge (N := N) (a-1)
      rw [hf] at he; exact he
    exact h _

end Mott
