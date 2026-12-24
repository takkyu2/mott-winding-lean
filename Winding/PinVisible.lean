module

public import Winding.PinAtGate

/-! # Splits visible at one fixed switch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)
open Probe
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)
variable {i : ι} {c : Toss ι}

def pins (i : ι) : Finset α := {D.left i, D.right i}

def separated (x : α) (B : Finset α) :=
  if x ∈ B then (∑ z ∈ B, q z) ^ 2 else 0

theorem cover_probability (hb : D.Built) (i : ι) :
    (fair ι).law.event (fun a => covered (D.run a) (pins D i)) =
      2 * chance D univ (D.left i) := by
  let F := fun a => flag (loop (D.run a) (D.left i) = univ)
  have h (a : Toss ι) :
      flag (covered (D.run a) (pins D i)) = F a + F (turn i a) :=
    mass_pair (turn_at D i a) (hb.separate _ _)
  rw [Weighted.event_flag,Weighted.eval_congr _ (fun a _ => h a),Weighted.eval_add,
    turn_avg,← two_mul]
  rfl

theorem hidden_mean (hb : D.Built) (i : ι) :
    (fair ι).law.eval (fun a => hidden q (D.run a) (pins D i)) =
      2 * (fair ι).law.eval (fun a => sameTerm q (D.run a) (D.left i) (D.right i)) := by
  let F := fun a => sameTerm q (D.run a) (D.left i) (D.right i)
  have h (a : Toss ι) : hidden q (D.run a) (pins D i) = F a + F (turn i a) :=
    missed_pair_charge q (turn_at D i a) (hb.separate _ _)
  rw [Weighted.eval_congr _ (fun a _ => h a),Weighted.eval_add,turn_avg,← two_mul]

theorem separate_mean (i : ι) :
    twins D univ (D.left i) (fun B => (∑ z ∈ B, q z) ^ 2) =
      (fair ι).law.eval (fun a => sameTerm q (D.run a) (D.left i) (D.right i)) +
      twins D univ (D.left i) (separated q (D.right i)) := by
  rw [twins,twins,← Weighted.eval_add]
  refine Weighted.eval_congr _ fun a _ => ?_
  by_cases ht : Twin (D.run a) univ (D.left i)
  · by_cases hn : (D.run a).SameCycle (D.left i) (D.right i) <;>
      simp [sameTerm,ht,hn,off,separated]
  simp [sameTerm,ht]

end Mott.Wind.Pinned
