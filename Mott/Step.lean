module

public import Mott.Level

/-! # Moving towards level zero with a controlled loss -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Weighted
variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y : Ω → ℝ} {b v a : ℝ}


def band (Q : Ω → ℤ) (X Y : Ω → ℝ) (a : ℝ) (k : ℤ) (r : ℝ) (u : Ω) :=
  Q u = k ∧ |X u - a| ≤ r ∧ |Y u - a| ≤ r

def penalty (b : ℝ) := 4 * b * spread b

theorem spread_pos (hb : 1 ≤ b) : 0 < spread b := by
  unfold spread; have : 0 < b := by linarith
  positivity

theorem penalty_pos (hb : 1 ≤ b) : 0 < penalty b := by
  unfold penalty
  exact mul_pos (by linarith) (spread_pos hb)

theorem Step.next {u z : Ω} (h : Step Q X Y b u z) {k : ℤ} {r : ℝ}
    (ha : band Q X Y a k r u) : band Q X Y a (k+1) (r+b) z := by
  refine ⟨h.1.symm.trans (by rw [ha.1]),?_,?_⟩
  · rw [abs_sub_comm]
    exact (abs_sub_le _ (X u) _).trans (add_le_add (by rw [abs_sub_comm]; exact ha.2.1) h.2.1)
  · rw [abs_sub_comm]
    exact (abs_sub_le _ (Y u) _).trans (add_le_add (by rw [abs_sub_comm]; exact ha.2.2) h.2.2)

theorem Step.prev {u z : Ω} (h : Step Q X Y b u z) {k : ℤ} {r : ℝ}
    (ha : band Q X Y a k r z) : band Q X Y a (k-1) (r+b) u := by
  refine ⟨by have := h.1; have := ha.1; omega,?_,?_⟩
  · rw [add_comm]; exact (abs_sub_le _ (X z) _).trans (add_le_add h.2.1 ha.2.1)
  · rw [add_comm]; exact (abs_sub_le _ (Y z) _).trans (add_le_add h.2.2 ha.2.2)

theorem margin (hb : 1 ≤ b) (hv : 0 < v) (ha : v^2 ≤ b*a) (hl : 2*b*spread b < v) :
    0 < a - spread b * v ∧
    a + spread b * v ≤ (a - spread b * v) * Real.exp (penalty b / v) := by
  have hp : 0 < b := by linarith
  have hs := spread_pos hb
  have hh : v^2 < 2 * b * (a - spread b * v) := by nlinarith [mul_lt_mul_of_pos_right hl hv]
  have hh' : 0 < a - spread b * v :=
    pos_of_mul_pos_right (lt_trans (sq_pos_of_pos hv) hh) (by positivity)
  refine ⟨hh', le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hh'.le)⟩
  rw [mul_add,mul_one,← mul_div_assoc]
  have he : 2 * spread b * v ≤ (a - spread b * v) * penalty b / v := by
    rw [le_div_iff₀ hv]
    unfold penalty
    nlinarith [mul_le_mul_of_nonneg_left hh.le hs.le]
  linarith

theorem band_compare {A B : Ω → Prop} {U W : Ω → ℝ}
    (hb : 1 ≤ b) (hv : 0 < v) (ha : v^2 ≤ b*a) (hl : 2*b*spread b < v)
    (hu : ∀ u ∈ P.dom, A u → |U u - a| ≤ spread b * v)
    (hw : ∀ u ∈ P.dom, B u → |W u - a| ≤ spread b * v)
    (hc : P.eval (fun u => U u * flag (A u)) ≤ P.eval (fun u => W u * flag (B u))) :
    P.event A ≤ Real.exp (penalty b / v) * P.event B := by
  obtain ⟨hp,he⟩ := margin hb hv ha hl
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (P.event_nonneg _))
  rw [event_flag,event_flag,← eval_mul,← eval_mul]
  refine le_trans ?_ (hc.trans ?_)
  · apply P.eval_mono
    intro u h
    by_cases h' : A u
    · rw [flag_one h',mul_one,mul_one]; linarith [(abs_le.mp (hu u h h')).1]
    rw [flag_zero h', mul_zero,mul_zero]
  · apply P.eval_mono
    intro u h
    by_cases h' : B u
    · rw [flag_one h',mul_one,mul_one]; linarith [(abs_le.mp (hw u h h')).2]
    rw [flag_zero h',mul_zero,mul_zero]

theorem Regular.forward (h : P.Regular Q X Y b v a) (hl : 2*b*spread b < v)
    (k : ℤ) {r : ℝ} (hr : r + b ≤ spread b * v) :
    P.event (band Q X Y a k r) ≤ Real.exp (penalty b / v) *
      P.event (band Q X Y a (k+1) (r+b)) := by
  refine band_compare (U := X) (W := Y) h.bound h.scale h.many hl
    (fun u _ he => he.2.1.trans (by linarith [h.bound])) (fun u _ he => he.2.2.trans hr) ?_
  exact h.compare _ _ fun u _ z _ hs => flag_mono hs.next

theorem Regular.backward (h : P.Regular Q X Y b v a) (hl : 2*b*spread b < v)
    (k : ℤ) {r : ℝ} (hr : r + b ≤ spread b * v) :
    P.event (band Q X Y a k r) ≤ Real.exp (penalty b / v) *
      P.event (band Q X Y a (k-1) (r+b)) := by
  refine band_compare (U := Y) (W := X) h.bound h.scale h.many hl
    (fun u _ he => he.2.2.trans (by linarith [h.bound])) (fun u _ he => he.2.1.trans hr) ?_
  exact h.toSlides.reverse _ _ fun u _ z _ hs => flag_mono hs.prev

theorem Regular.walk (h : P.Regular Q X Y b v a) (hl : 2*b*spread b < v)
    (k : ℤ) (r : ℝ) (hr : r + b * (k.natAbs : ℝ) ≤ spread b * v) :
    P.event (band Q X Y a k r) ≤ Real.exp ((penalty b / v) * k.natAbs) * P.level Q 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
    exact P.event_mono fun _ _ ha => ha.1
  have hb : 0 < b := by linarith [h.bound]
  have h1 : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast (show 1 ≤ k.natAbs by omega)
  have hr' : r + b ≤ spread b * v := by nlinarith
  let i := if k < 0 then k+1 else k-1
  have hi : i.natAbs + 1 = k.natAbs := by unfold i; split <;> omega
  have hh : P.event (band Q X Y a k r) ≤ Real.exp (penalty b / v) *
      P.event (band Q X Y a i (r+b)) := by
    unfold i; split
    · exact h.forward hl k hr'
    · exact h.backward hl k hr'
  have hi' : r+b + b * i.natAbs ≤ spread b * v := by
    rw [← hi,Nat.cast_add,Nat.cast_one] at hr; linarith
  refine hh.trans ((mul_le_mul_of_nonneg_left (h.walk hl i (r+b) hi')
    (Real.exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← Real.exp_add,← hi,Nat.cast_add,Nat.cast_one]
  ring_nf
termination_by k.natAbs
decreasing_by omega

end Mott.Weighted
