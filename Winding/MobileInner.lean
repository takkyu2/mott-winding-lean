module

public import Winding.MobileParts

/-! # Interlacement and the ordered three-cycle contribution under two adapted flips -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a : Toss ι} {p : α}
  (D : Switches ι α) (n : Bifun α)
  (R : Toss ι → Finset α → ι → ℝ)
  (G : Toss ι → Finset α → Finset (Finset α) → ℝ)
  (m : Bifun α) (F : Finset α → ℝ)

omit [Fintype α] [Fintype ι] in
theorem two_flip (h : Stable R) (a : Toss ι) (T : Finset α) (i j : ι) :
    R (Probe.turn i a) T i * R (Probe.turn i a) T j = R a T i * R a T j := by
  rw [own_flip R h]
  by_cases hz : R a T i = 0
  · rw [hz,zero_mul,zero_mul]
  rw [h _ _ _ hz _ Subset.rfl]

omit [Fintype α] [Fintype ι] in
theorem both_flip (h : Stable R) (a : Toss ι) (T : Finset α) (i j : ι) :
    R (Probe.turn i (Probe.turn j a)) T i * R (Probe.turn i (Probe.turn j a)) T j =
      R a T i * R a T j := by
  rw [two_flip R h,mul_comm,mul_comm (R a T i),two_flip R h]

theorem inner_cancel (hb : D.Built) (h : Stable R) (hij : i ≠ j)
    (hi : i ∈ gates D T) (hj : j ∈ gates D T) :
    (fair ι).law.eval (fun a => R a T i * R a T j * crossed D n T i j a) = 0 := by
  have ht (a : Toss ι) : Probe.turn i (Probe.turn j (Probe.turn i (Probe.turn j a))) = a := by
    rw [turn_comm i j a,turn_twice,turn_twice]
  let Y := fun a => R a T i * R a T j * crossed D n T i j a
  have he (a : Toss ι) : Y a + Y (Probe.turn i (Probe.turn j a)) = 0 := by
    dsimp only [Y]
    rw [both_flip R h,← mul_add]
    refine mul_eq_zero_of_right _ ?_
    simp only [crossed,ht]
    by_cases ha : T ∈ loops (D.run a) ∧ T ∈ loops (D.run (Probe.turn i (Probe.turn j a)))
    · rw [ite_eq_left ha,ite_eq_left (And.symm ha)]
      exact interlaced D n hb hij hi hj ha.1 ha.2
    rw [ite_eq_right ha,ite_eq_right (mt And.symm ha),add_zero]
  have hz : (fair ι).law.eval (fun a => Y a + Y (Probe.turn i (Probe.turn j a))) = 0 := by
    simp only [he,Weighted.eval_const,zero_mul]
  rw [Weighted.eval_add,turns_avg] at hz
  exact (show (fair ι).law.eval Y = 0 by linarith only [hz])

theorem inner_tri (hb : D.Built) (hn : Skew n) (h : Stable R)
    (hi : i ∈ gates D T) (hj : j ∈ gates D T) :
    (fair ι).law.eval (fun a => R a T i * R a T j * innerPair D n T i j a) =
      (fair ι).law.eval (fun a => R a T i * R a T j * triSum (D.run a) T (centreTerm D n i j)) := by
  simp_rw [join_tri D n hb hn hi hj]
  by_cases hij : i = j
  · subst j
    exact Weighted.eval_congr _ fun a _ => by simp [innerPair,joinedPair]
  let Y := fun a => R a T i * R a T j * joinedPair D n T i j a
  have he (a : Toss ι) : R a T i * R a T j * innerPair D n T i j a =
      R a T i * R a T j * crossed D n T i j a + Y (Probe.turn i (Probe.turn j a)) := by
    have ht : Probe.turn i (Probe.turn j (Probe.turn i (Probe.turn j a))) = a := by
      rw [turn_comm i j a,turn_twice,turn_twice]
    dsimp only [Y]
    rw [both_flip R h,← mul_add]
    simp only [innerPair,crossed,joinedPair,ht,hij,ne_eq,not_false_eq_true,true_and]
    by_cases ha : T ∈ loops (D.run a) <;>
      by_cases hk : T ∈ loops (D.run (Probe.turn i (Probe.turn j a))) <;> simp [ha,hk]
  simp_rw [he]
  rw [Weighted.eval_add,inner_cancel D n R hb h hij hi hj,zero_add,turns_avg]

end Mott.Wind.Mobile
