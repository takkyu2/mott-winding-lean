module

public import Winding.PinJump

/-! # The two sectors of the marked charge identity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)
open Probe
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)

def reported (f : Perm α) (P : Finset α) :=
  if covered f P then (∑ x ∈ P, trail q f P x ^ 2) / 2 else 0

def hidden (f : Perm α) (P : Finset α) :=
  if missed f P ∈ loops f then (∑ x ∈ missed f P, q x) ^ 2 else 0

theorem hidden_zero (hc : covered f P) : hidden q f P = 0 := by
  have he : missed f P = ∅ := by ext x; simp [hc x]
  simp [hidden,he]

theorem arc_score (hb : D.Built) (hc : covered f P) :
    reported (signed D univ h) f P = (∑ i, h i ^ 2) +
      ∑ i, h i * contrast (signed D univ h) f P (D.left i) (D.right i) := by
  let r := signed D univ h
  let t := fun z => r z ^ 2 + 2 * r z * rest r f P (f z)
  have ht : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → t z = 0 := by
    intro z hl hr
    simp [t,r,signed_other D univ h hl hr]
  rw [reported,ite_eq_left hc,trail_square _ hc,← sum_inputs D hb _ ht,
    sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [t,r,contrast,signed_left D hb,signed_right D hb,gates_all,
    mem_univ,ite_true]
  ring

theorem missed_score (f : Perm α) (P : Finset α) :
    hidden (signed D univ h) f P =
      ∑ i, h i * lost (signed D univ h) f P (D.left i) (D.right i) := by
  by_cases hm : missed f P ∈ loops f
  · simp only [hidden,lost,ite_eq_left hm]
    rw [sq]
    conv_lhs => lhs; rw [signed_sum D univ h,flow,gates_all]
    rw [sum_mul]
    unfold signAt
    exact sum_congr rfl fun _ _ => by ring
  simp [hidden,lost,hm]

theorem two_sectors (hb : D.Built) (f : Perm α) (P : Finset α) :
    reported (signed D univ h) f P + hidden (signed D univ h) f P =
      (∑ i, h i ^ 2) * flag (covered f P) +
      ∑ i, h i * balance (signed D univ h) f P (D.left i) (D.right i) := by
  by_cases hc : covered f P
  · rw [arc_score D h hb hc,hidden_zero _ hc,add_zero,flag_one hc,mul_one]
    simp only [balance,ite_eq_left hc]
  simp only [reported,balance,ite_eq_right hc,flag_zero hc,mul_zero,zero_add,missed_score D h]

end Mott.Wind.Pinned
