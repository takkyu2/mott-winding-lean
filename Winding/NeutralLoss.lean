module

public import Winding.EventSums

/-! # The part lost upon restricting the self term to exact cancellations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C K b q : ℝ}
variable {p : ℝ}

theorem loss_sum (hl : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis)
    (hq : HasSum (fun z : Sample L => if opposed i z then
      density r B z * withinCycle i z else 0) q) :
    HasSum (fun z : Sample L => if ¬neutral z then density r B z * withinCycle i z else 0)
      (I L r B i - q) := by
  have he (z : Sample L) : (if ¬neutral z then density r B z * withinCycle i z else 0) =
      density r B z * withinCycle i z -
        (if opposed i z then density r B z * withinCycle i z else 0) := by
    by_cases hn : neutral z
    · rw [ite_eq_right (not_not.mpr hn)]
      by_cases ho : opposed i z
      · rw [ite_eq_left ho,sub_self]
      rw [ite_eq_right ho,sub_zero]
      by_cases hz : density r B z = 0
      · rw [hz,zero_mul]
      rw [neutral_missing hl i z hz hn ho,mul_zero]
    rw [ite_eq_left hn,ite_eq_right (show ¬opposed i z from fun h => hn h.1),sub_zero]
  simp only [he]
  exact (within_sum hl hr hb i).sub hq

def remainder (s C : ℝ) := 3*C*baseCost s + 4

theorem remainder_pos (hs : 0 < s) (hC : 0 < C) : 0 < remainder s C := by
  have := baseCost_pos hs
  unfold remainder
  positivity

theorem loss_bound (hl : 3 ≤ L) (hr : 0 < r) (ht : 0 < s) (hu : 512*r ≤ 1)
    (i : Axis)
    (hp : HasSum (fun z : Sample L => if neutral z then 0 else density r (beta s r) z) p)
    (hp' : p ≤ 3*C*Real.exp (-(L:ℝ)))
    (hq : HasSum (fun z : Sample L => if opposed i z then
      density r (beta s r) z * withinCycle i z else 0) q) :
    0 ≤ I L r (beta s r) i - q ∧
      I L r (beta s r) i - q ≤ remainder s C * L^4 * Real.exp (-(L:ℝ)) := by
  have hb := (beta_pos ht hr).le
  have he := loss_sum (by omega : 0 < L) hr.le hb i hq
  refine ⟨hasSum_le ?_ hasSum_zero he,?_⟩
  · intro z
    split
    · exact mul_nonneg (mass_nonneg hr.le hb _) (within_nonneg _ _)
    exact le_rfl
  have h₁ := event_bound (P := fun z => ¬neutral z) hl hr ht hu i
    (p := p) (by simpa only [ite_not] using hp) he
  have hh := baseCost_pos ht
  have hm : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  refine h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left hp' (by positivity)) le_rfl).trans ?_)
  rw [remainder]
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hm (n := 4))
    (Real.exp_pos (-(L:ℝ))).le]

theorem event_has_witness {P : Sample L → Prop}
    (hp : HasSum (fun z : Sample L => if P z then density r B z else 0) p)
    (hh : 0 < p) : ∃ z : Sample L, 0 < density r B z ∧ P z := by
  by_contra! hn
  refine hh.not_ge (hasSum_le (fun z => ?_) hp hasSum_zero)
  split
  next h => exact le_of_not_gt fun hg => hn z hg h
  exact le_rfl

theorem probability_lower (ht : 0 < s) (hl : 1 ≤ (L:ℝ)) (ha : 0 < a)
    (hsmall : 4*Real.exp (-(L:ℝ)) ≤ a/4)
    (hlow : a/2 * L ≤ q)
    (hup : q ≤ baseCost s * (L:ℝ)^4 * p + 4*Real.exp (-(L:ℝ))) :
    (a / (4*baseCost s)) / (L:ℝ)^3 ≤ p := by
  have hb := baseCost_pos ht
  have hv := zero_lt_one.trans_le hl
  have hx : a * L ≤ 4 * baseCost s * (L:ℝ)^4 * p := by
    linarith only [hsmall,hlow,hup,mul_le_mul_of_nonneg_left hl ha.le]
  field_simp
  apply le_of_mul_le_mul_left _ hv
  linarith only [hx]

end Mott.Wind
