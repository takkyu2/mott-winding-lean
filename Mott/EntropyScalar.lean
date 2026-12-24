module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # The scalar part of the unused-switch correction -/

@[expose] public section
noncomputable section
open Real Set
namespace Mott

def surplus (a x : ℝ) := (x+a) * log x - (1+a)*(x-1)

theorem surplus_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (surplus a) (log x + a*(x⁻¹-1)) x := by
  have h := (((hasDerivAt_id' x).add_const a).mul (Real.hasDerivAt_log hx.ne')).sub
    (((hasDerivAt_id' x).sub_const 1).const_mul (1+a))
  convert h using 1
  · rfl
  field_simp
  ring

theorem surplus_nonneg {x a : ℝ} (hx : 0 < x) (ha : a ≤ 1) (ha' : a ≤ x) :
    0 ≤ surplus a x := by
  have he : surplus a 1 = 0 := by simp [surplus]
  rw [← he]
  rcases le_total x 1 with h|h
  · have hm : AntitoneOn (surplus a) (Icc x 1) := by
      have hh (y : ℝ) (hy : y ∈ Icc x 1) := surplus_deriv a (hx.trans_le hy.1)
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
        (fun y hy => (hh y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hh y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hy' : y ∈ Icc x 1 := interior_subset hy
      have hp := hx.trans_le hy'.1
      rw [(hh _ hy').deriv]
      have h1 : 0 ≤ y⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hp).mpr hy'.2)
      have h2 := mul_le_mul_of_nonneg_right (ha'.trans hy'.1) h1
      linarith [Real.log_le_sub_one_of_pos hp,mul_inv_cancel₀ hp.ne']
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have hm : MonotoneOn (surplus a) (Icc 1 x) := by
      have hh (y : ℝ) (hy : y ∈ Icc 1 x) := surplus_deriv a (zero_lt_one.trans_le hy.1)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
        (fun y hy => (hh y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hh y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hy' : y ∈ Icc 1 x := interior_subset hy
      have hp := zero_lt_one.trans_le hy'.1
      rw [(hh _ hy').deriv]
      have h1 : y⁻¹-1 ≤ 0 := sub_nonpos.mpr (inv_le_one_of_one_le₀ hy'.1)
      have h2 := mul_le_mul_of_nonpos_right ha h1
      have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at h3
      linarith
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem information_step {F G U : ℝ} (hf : 0 ≤ F) (hg : 0 ≤ G)
    (hu : 0 ≤ U) (huf : U ≤ 2*F) (hug : U ≤ 2*G) (hz : G = 0 → F = 0) :
    (2 + U/G) * (F-G) ≤ (2*F+U) * log (F/G) := by
  rcases hf.eq_or_lt with he|hp
  · subst F
    rw [show U = 0 by linarith]; simp [hg]
  have hp' := lt_of_le_of_ne hg (fun e => hp.ne (hz e.symm).symm)
  have h1 : U / (2*G) ≤ 1 := (div_le_one (by positivity)).mpr hug
  have h2 : U / (2*G) ≤ F/G := by
    rw [div_le_div_iff₀ (by positivity) hp']; nlinarith
  have h := surplus_nonneg (div_pos hp hp') h1 h2
  unfold surplus at h
  have hh := mul_nonneg (show 0 ≤ 2*G by positivity) h
  field_simp at hh ⊢
  linarith

end Mott
