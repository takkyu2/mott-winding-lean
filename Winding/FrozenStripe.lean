module

public import Winding.FrozenCircuit

/-! # An isometry on every fibre of the free switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K F : Finset ι} {x y : Toss ι}
open Probe
variable {α : Type} [Fintype α] (D : Switches ι α) (q : α → ℝ)
  {T : Finset α} {p : α} {a : Toss ι} {d L : ℝ}

def single (T : Finset α) (p : α) (a : Toss ι) := flag (loop (D.run a) p = T)

def daughter (T : Finset α) (p : α) (a : Toss ι) :=
  if Twin (D.run a) T p then netCharge q (off D T p a) else 0

def power (T : Finset α) (p : α) (a : Toss ι) := daughter D q T p a ^ 2

def stripe (T : Finset α) (p : α) (J : Finset ι) (b : ι → ℝ) (a : Toss ι) :=
  if Twin (D.run a) T p then ∑ j ∈ J, signAt D (off D T p a) j * b j else 0

def live (T : Finset α) (p : α) (J : Finset ι) (a : Toss ι) :=
  ∃ b : Toss J, loop ((circuit D J a).run b) p = T

theorem single_avg (T : Finset α) (p : α) (J : Finset ι) (a : Toss ι) :
    (fair ι).avg J (single D T p) a = chance (circuit D J a) T p := by
  rw [resample]
  rfl

theorem live_iff :
    live D T p J a ↔ 0 < (fair ι).avg J (single D T p) a := by
  rw [single_avg]
  constructor
  · rintro ⟨b,hb⟩
    exact chance_pos _ hb
  intro he
  by_contra hn
  have hz (b : Toss J) : loop ((circuit D J a).run b) p ≠ T := fun h => hn ⟨_,h⟩
  rw [chance,Weighted.event_flag] at he
  simp only [flag_zero (hz _),Weighted.eval_const,zero_mul,lt_self_iff_false] at he

omit [Fintype α] in
theorem cut_flow (ha : J ⊆ gates D T) (a : Toss ι) (b : ι → ℝ) (B : Finset α) :
    flow (circuit D J a) T (fun j => b j.val) B = ∑ j ∈ J, signAt D B j * b j := by
  rw [flow,circuit_gates D ha]
  exact Finset.sum_attach J (fun j => signAt D B j * b j)

theorem stripe_avg (hb : D.Built) (ha : J ⊆ gates D T)
    (p : α) (a : Toss ι) (b : ι → ℝ) :
    (fair ι).avg J (fun c => stripe D T p J b c ^ 2) a =
      (fair ι).avg J (single D T p) a * ∑ j ∈ J, b j ^ 2 := by
  let E := circuit D J a
  let k := fun j : J => b j.val
  rw [single_avg,resample]
  have hh :
      (fair J).law.eval (fun v => stripe D T p J b (pad J a v) ^ 2) =
        twins E T p (fun B => flow E T k B ^ 2) := by
    refine Weighted.eval_congr _ fun v _ => ?_
    by_cases ht : Twin (D.run (pad J a v)) T p
    · simp only [stripe,E,k,cut_flow D ha,ite_eq_left ht]
      exact (ite_eq_left (show Twin ((circuit D J a).run v) T p from ht)).symm
    simp [stripe,ht,E,circuit]
  rw [hh]
  by_cases hl : live D T p J a
  · obtain ⟨v,hv⟩ := hl
    rw [isometry E (circuit_built D hb _ _) hv k,circuit_gates D ha]
    exact congrArg (_ * ·) (Finset.sum_attach J (fun j => b j ^ 2))
  have h0 : chance E T p = 0 := by
    have he := mt (live_iff D).mpr hl
    rw [single_avg] at he
    exact le_antisymm (le_of_not_gt he) (Weighted.event_nonneg _ _)
  rw [h0,zero_mul]
  have hz : twins E T p (fun _ => 0) = 0 := by simp [twins,Weighted.eval_const]
  refine Eq.trans ?_ hz
  exact twins_congr E fun _ ht => by
    rw [off,impossible_zero E k ht hl]; norm_num

end Mott.Wind.Freeze
