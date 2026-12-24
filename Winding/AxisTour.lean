module

public import Winding.LegalPaths

/-! # A single label may wind an arbitrary integer number of times -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {r B β U t : ℝ} {x y : Named L} {v w : List (Hop L)}

def net (v : List (Hop L)) (j : Axis) (A : Finset (Particle L)) : ℤ :=
  (v.map fun e => if e.2 ∈ A then step e.1 j else 0).sum

theorem net_append (v w : List (Hop L)) (j : Axis) (A : Finset (Particle L)) :
    net (v ++ w) j A = net v j A + net w j A := by simp [net]

variable [NeZero L]
open scoped Fin.NatCast

def along (x : Named L) (a : Particle L) (i : Axis) (b : Bool) (n : ℕ) : Named L :=
  Function.update x a (Function.update (x a) i
    (if b then (x a i) + (n : Fin L) else (x a i) - (n : Fin L)))

def outgoingHop (x : Named L) (a : Particle L) (i : Axis) (b : Bool) : Hop L :=
  ((if b then x a else behind (x a) i,i,b),a)

theorem along_step (x : Named L) (a : Particle L) (i : Axis) (b : Bool) (n : ℕ) :
    updateLabel (along x a i b n) (outgoingHop (along x a i b n) a i b) =
      along x a i b (n+1) := by
  cases b <;>
    simp [updateLabel,along,outgoingHop,dst,ahead,behind,finRotate_apply,
      finRotate_symm_apply,sub_add_eq_sub_sub,add_assoc]

theorem walk (x : Named L) (a : Particle L) (i : Axis) (b : Bool) (n : ℕ) :
    ∃ v : List (Hop L), legal x v ∧ endpoint x v = along x a i b n ∧
      ∀ j A, net v j A = if a ∈ A ∧ i = j then (if b then (n:ℤ) else -(n:ℤ)) else 0 := by
  induction n with
  | zero =>
    refine ⟨[],trivial,?_,fun j A => ?_⟩
    · simp [endpoint,along]
    simp [net]
  | succ n ih =>
    obtain ⟨v,hv,he,h⟩ := ih
    let e := outgoingHop (along x a i b n) a i b
    refine ⟨v ++ [e],concatenate hv ?_,?_,fun j A => ?_⟩
    · rw [he,legal]
      exact ⟨by cases b <;> simp [e,outgoingHop,src],trivial⟩
    · rw [end_append,he]
      exact along_step x a i b n
    rw [net_append,h]
    cases b <;> by_cases ha : a ∈ A <;> by_cases hi : i = j <;>
      simp [net,e,outgoingHop,step,ha,hi]
    ring

theorem tours (x : Named L) (a : Particle L) (i : Axis) (k : ℤ) :
    ∃ v : List (Hop L), legal x v ∧ endpoint x v = x ∧
      ∀ j A, net v j A = if a ∈ A ∧ i = j then (L:ℤ)*k else 0 := by
  have hm (n : ℕ) : ((L*n:ℕ) : Fin L) = 0 := Fin.natCast_eq_zero.mpr (dvd_mul_right L n)
  cases k with
  | ofNat n =>
    obtain ⟨v,hv,he,h⟩ := walk x a i true (L*n)
    exact ⟨v,hv,by simpa [along,hm] using he,fun j A => by simpa using h j A⟩
  | negSucc n =>
    obtain ⟨v,hv,he,h⟩ := walk x a i false (L*(n+1))
    refine ⟨v,hv,by simpa [along,hm] using he,fun j A => ?_⟩
    rw [h,Int.negSucc_eq]
    simp; split <;> ring

end Mott.Wind.Time
