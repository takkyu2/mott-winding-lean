module

public import Winding.Turn

/-! # Real signed flips of finite subsets -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {i j : κ}

abbrev State (κ : Type) := Toss κ → ℝ
abbrev Operator (κ : Type) := Module.End ℝ (State κ)

def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sign_cancel (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

def phase (i : κ) (a : Toss κ) := ∏ j, if j < i then sign (a j) else 1

theorem phase_sq (i : κ) (a : Toss κ) : phase i a * phase i a = 1 := by
  rw [phase,← prod_mul_distrib]
  exact prod_eq_one fun j _ => by split <;> simp

theorem phase_turn (i j : κ) (a : Toss κ) :
    phase i (turn j a) = (if j < i then -1 else 1) * phase i a := by
  unfold phase
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase univ
    (fun k => if k < i then sign (a k) else 1) (mem_univ j)]
  have he (k : κ) (hk : k ∈ univ.erase j) : turn j a k = a k :=
    Function.update_of_ne (mem_erase.mp hk).1 _ _
  rw [prod_congr (s₂ := univ.erase j) (g := fun k => if k < i then sign (a k) else 1)
      rfl (fun k hk => by rw [he k hk])]
  by_cases hj : j < i <;> simp [turn,hj]

def left (i : κ) : Operator κ where
  toFun X a := phase i a * X (turn i a)
  map_add' X Y := by ext a; simp [mul_add]
  map_smul' r X := by ext a; simp [mul_left_comm]

def right (i : κ) : Operator κ where
  toFun X a := -sign (a i) * phase i a * X (turn i a)
  map_add' X Y := by ext a; simp [mul_add]
  map_smul' r X := by ext a; simp [mul_left_comm]

theorem left_at (i : κ) (X : State κ) (a : Toss κ) :
    left i X a = phase i a * X (turn i a) := rfl

theorem right_at (i : κ) (X : State κ) (a : Toss κ) :
    right i X a = -sign (a i) * phase i a * X (turn i a) := rfl

theorem left_left (i : κ) (X : State κ) : left i (left i X) = X := by
  ext a
  rw [left_at,left_at,turn_twice,phase_turn,ite_eq_right (lt_irrefl _),
    one_mul,← mul_assoc,phase_sq,one_mul]

theorem right_right (i : κ) (X : State κ) : right i (right i X) = -X := by
  ext a
  rw [right_at,right_at,turn_twice,phase_turn,ite_eq_right (lt_irrefl _),
    one_mul,show turn i a i = !a i by simp [turn],sign_not,Pi.neg_apply]
  linear_combination - phase i a ^ 2 * X a * sign_cancel (a i)
    - X a * phase_sq i a

end Mott.Wind.Fock
