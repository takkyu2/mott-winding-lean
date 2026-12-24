module

public import Winding.FockBlade

/-! # The real scalar product and the two adjoints -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {i j : κ}

def ip (X Y : State κ) := ∑ a, X a * Y a

theorem ip_swap (X Y : State κ) : ip X Y = ip Y X :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_add (X Y Z : State κ) : ip X (Y + Z) = ip X Y + ip X Z := by
  simp only [ip,Pi.add_apply,mul_add,sum_add_distrib]

theorem ip_smul (X Y : State κ) (c : ℝ) : ip X (c • Y) = c * ip X Y := by
  simp only [ip,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm c]

theorem ip_neg (X Y : State κ) : ip X (-Y) = -ip X Y := by
  simp [ip]

theorem ip_sum {β : Type} (X : State κ) (s : Finset β) (F : β → State κ) :
    ip X (∑ i ∈ s, F i) = ∑ i ∈ s, ip X (F i) := by
  simp only [ip,Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem ip_left (i : κ) (X Y : State κ) : ip (left i X) Y = ip X (left i Y) := by
  let e : Perm (Toss κ) := ⟨turn i,turn i,turn_twice i,turn_twice i⟩
  rw [ip,ip,← Equiv.sum_comp e (fun a => left i X a * Y a)]
  refine sum_congr rfl fun a _ => ?_
  change left i X (turn i a) * Y (turn i a) = _
  rw [left_at,left_at,turn_twice,phase_turn,ite_eq_right (lt_irrefl _)]
  ring

theorem ip_right (i : κ) (X Y : State κ) : ip (right i X) Y = -ip X (right i Y) := by
  let e : Perm (Toss κ) := ⟨turn i,turn i,turn_twice i,turn_twice i⟩
  rw [ip,ip,← Equiv.sum_comp e (fun a => right i X a * Y a),← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  change right i X (turn i a) * Y (turn i a) = _
  rw [right_at,right_at,turn_twice,phase_turn,ite_eq_right (lt_irrefl _),
    show turn i a i = !a i by simp [turn],sign_not]
  ring

theorem ip_blade (v : κ → ℝ) (X Y : State κ) : ip (blade v X) Y = -ip X (blade v Y) := by
  rw [ip_swap,blade_apply,blade_apply,ip_sum,ip_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_smul,ip_smul,ip_swap Y,ip_right,mul_neg]

end Mott.Wind.Fock
