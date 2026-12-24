module

public import Winding.PinSectors

/-! # Isometry at an arbitrary set of pins, with the unobserved charge retained -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)
open Probe
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)

theorem balance_mean (hb : D.Built) (i : ι) (P : Finset α) :
    (fair ι).law.eval (fun a => balance q (D.run a) P (D.left i) (D.right i)) = 0 := by
  let F := fun a => balance q (D.run a) P (D.left i) (D.right i)
  have he (a : Toss ι) : F a + F (turn i a) = 0 :=
    balance_flip q (turn_at D i a) (hb.separate _ _) P
  have hz : (fair ι).law.eval (fun a => F a + F (turn i a)) = 0 := by
    simp only [he,Weighted.eval_const,zero_mul]
  rw [Weighted.eval_add,turn_avg] at hz
  exact (show (fair ι).law.eval F = 0 by linarith only [hz])

theorem marked_isometry (hb : D.Built) (P : Finset α) :
    (fair ι).law.eval (fun a => reported (signed D univ h) (D.run a) P) +
      (fair ι).law.eval (fun a => hidden (signed D univ h) (D.run a) P) =
      (∑ i, h i ^ 2) * (fair ι).law.event (fun a => covered (D.run a) P) := by
  rw [← Weighted.eval_add]
  simp_rw [two_sectors D h hb]
  rw [Weighted.eval_add,Weighted.eval_mul,← Weighted.event_flag,
    Weighted.eval_sum _ univ (fun i a => h i * balance (signed D univ h) (D.run a) P
      (D.left i) (D.right i))]
  simp only [Weighted.eval_mul,balance_mean _ D hb,mul_zero,sum_const_zero,add_zero]

theorem arc_inequality (hb : D.Built) (P : Finset α) :
    (fair ι).law.eval (fun a => reported (signed D univ h) (D.run a) P) ≤
      (∑ i, h i ^ 2) * (fair ι).law.event (fun a => covered (D.run a) P) := by
  rw [← marked_isometry D h hb P]
  exact le_add_of_nonneg_right (Weighted.eval_nonneg _ fun _ _ => by
    unfold hidden
    split <;> positivity)

theorem trail_sum (hc : covered f P) (hx : x ∈ P) :
    trail q f P x = ∑ z ∈ univ.filter (Arc f P x), q z := by
  let v := fun z => if Arc f P x z then rest q f P z else 0
  have hh (z : α) : (if Arc f P x z then q z else 0) =
      v z - v (f z) + if x = z then trail q f P x else 0 := by
    have hp : v (f z) = if Arc f P x z then rest q f P (f z) else 0 := by
      by_cases hi : f z ∈ P
      · simp [v,rest_pin q hi]
      have he : Arc f P x (f z) ↔ Arc f P x z :=
        ⟨fun h => h.back hi,fun h => h.pass hi⟩
      simp only [v,he]
    rw [hp]
    by_cases he : x = z
    · subst z
      simp only [v,ite_eq_left (Arc.start hx),rest_pin q hx,ite_true,trail]
      ring
    rw [ite_eq_right he,add_zero]
    unfold v
    split
    next ha =>
      have hn : z ∉ P := fun hz => he (ha.stop hz)
      rw [rest_off q hc hn,trail,add_sub_cancel_right]
    rw [sub_zero]
  rw [sum_filter,sum_congr rfl (fun z _ => hh z),sum_add_distrib,sum_sub_distrib,
    Equiv.sum_comp f v,sub_self,zero_add,sum_ite_eq,ite_eq_left (mem_univ _)]

end Mott.Wind.Pinned
