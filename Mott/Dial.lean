module

public import Mott.ReelTrace
public import Mott.Slice

/-! # Time ports and the permutation of one traversal -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {p n m : ℕ}


abbrev Stamp (n m : ℕ) := Fin (m+1) × Fin (n+1)
abbrev Port (p n m : ℕ) := Stamp n m × Fin p

def roll (i : Fin (n+1)) : Perm (Fin (m+1)) :=
  if i = Fin.last n then finRotate _ else Equiv.refl _

def tick (n m : ℕ) : Perm (Stamp n m) where
  toFun t := (roll t.2 t.1,finRotate _ t.2)
  invFun t := ((roll ((finRotate _).symm t.2)).symm t.1,(finRotate _).symm t.2)
  left_inv t := by simp
  right_inv t := by simp

theorem rotate_mid (i : Fin n) : finRotate (n+1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

@[simp] theorem tick_middle (j : Fin (m+1)) (i : Fin n) :
    tick n m (j,i.castSucc) = (j,i.succ) := by
  simp [tick,roll]

@[simp] theorem tick_edge (j : Fin (m+1)) :
    tick n m (j,Fin.last n) = (finRotate _ j,0) := by simp [tick,roll]

def dial (π : Reel p n m) : Perm (Port p n m) :=
  Equiv.prodShear (tick n m) fun t => π t.1 t.2

@[simp] theorem dial_apply (π : Reel p n m) (j : Fin (m+1)) (i : Fin (n+1)) (a : Fin p) :
    dial π ((j,i),a) = (tick n m (j,i),π j i a) := rfl

def lead (π : Fin n → Wiring p) (k : ℕ) := ((List.ofFn π).take k).reverse.prod

@[simp] theorem lead_zero (π : Fin n → Wiring p) : lead π 0 = 1 := by simp [lead]

@[simp] theorem lead_full (π : Fin n → Wiring p) : lead π n = cascade π := by
  rw [lead,List.take_of_length_le (by simp),cascade]

theorem lead_step (π : Fin n → Wiring p) (i : Fin n) :
    lead π (i.val + 1) = π i * lead π i.val := by
  rw [lead,List.take_succ_eq_append_getElem (by simp)]
  simp [lead]

theorem lead_succ (π : Fin (n+1) → Wiring p) (i : Fin n) :
    lead π i.succ.val = π i.castSucc * lead π i.castSucc.val := lead_step π i.castSucc

theorem lead_last (π : Fin (n+1) → Wiring p) :
    π (Fin.last n) * lead π (Fin.last n).val = cascade π := by
  rw [← lead_step,Fin.val_last,lead_full]

def offsetPerm (π : Reel p n m) (t : Stamp n m) : Wiring p :=
  lead (π t.1) t.2.val * lead (fun j => cascade (π j)) t.1.val

@[simp] theorem offsetPerm_zero (π : Reel p n m) : offsetPerm π (0,0) = 1 := by
  simp [offsetPerm]

def past (π : Reel p n m) (z : Port p n m) := (offsetPerm π z.1).symm z.2

def sectionAt (t : Stamp n m) : Fin p ↪ Port p n m :=
  ⟨fun i => (t,i),fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem past_zero (π : Reel p n m) (i : Fin p) :
    past π (sectionAt (0,0) i) = i := by
  change (offsetPerm π (0,0)).symm i = i
  rw [offsetPerm_zero]; rfl

theorem advance_dial (π : Reel p n m) (j : Fin (m+1)) (i : Fin (n+1)) :
    π j i * offsetPerm π (j,i) = offsetPerm π (tick n m (j,i)) *
      (if j = Fin.last m ∧ i = Fin.last n then turn π else 1) := by
  cases i using Fin.lastCases with
  | cast i =>
    simp only [tick_middle,offsetPerm,lead_succ,mul_assoc]
    simp
  | last =>
    rw [tick_edge]
    simp only [offsetPerm,Fin.val_zero,lead_zero,one_mul,and_true,← mul_assoc,lead_last]
    cases j using Fin.lastCases with
    | cast j => simp; exact (lead_succ (fun j => cascade (π j)) j).symm
    | last => simp [turn]; exact lead_last (fun j => cascade (π j))

end Mott
