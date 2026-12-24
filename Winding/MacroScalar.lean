module

public import Winding.MacroRemainder

/-! # Exponential precision in the ordered cross term and an exact event with linear mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec MeasureTheory
variable {L : ℕ} {U t β s δ b a p K : ℝ} {i : Axis} {μ : Measure (Timed L)}
  {z : Timed L} {x : Spec.Path L} {A B : Finset (Particle L)}

open scoped Topology
theorem residual_scale (K : ℝ) :
    ∀ᶠ L : ℕ in atTop,
      (L:ℝ)^3 * (K * (L:ℝ)^4 * Real.exp (-(L:ℝ))) ≤ Real.exp (-(L:ℝ)/2) := by
  have ht : Tendsto (fun L : ℕ => (1/2:ℝ) * L) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hf := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp ht).const_mul (K*2^7)
  rw [mul_zero] at hf
  filter_upwards [hf.eventually (gt_mem_nhds zero_lt_one)] with L h
  change K*2^7*((1/2*(L:ℝ))^7 * Real.exp (-(1/2*(L:ℝ)))) < 1 at h
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (Real.exp_pos _).le h.le)
  rw [show -(1/2*(L:ℝ)) = -(L:ℝ)/2 by ring,
    show Real.exp (-(L:ℝ)) = Real.exp (-(L:ℝ)/2)*Real.exp (-(L:ℝ)/2) by
      rw [← Real.exp_add]; congr 1; ring]
  ring

theorem residual_ratio {X Y a E l : ℝ} (hl : 1 ≤ l) (ha : 0 < a)
    (hx : a*l ≤ X) (h : |X+Y| ≤ E) (he : E ≤ a/2) :
    Y/l ≤ -(a/2) ∧ |Y/X+1| ≤ E/(a*l) := by
  have hp := zero_lt_one.trans_le hl
  have hX := (mul_pos ha hp).trans_le hx
  constructor
  · rw [div_le_iff₀ hp]
    linarith only [hx,he,(abs_le.mp h).2,mul_le_mul_of_nonneg_left hl ha.le]
  rw [show Y/X+1 = (X+Y)/X by rw [add_div,div_self hX.ne',add_comm],abs_div,abs_of_pos hX]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos ha hp) hx).trans
    (div_le_div_of_nonneg_right h (mul_pos ha hp).le)

theorem macro_joint_integral [IsFiniteMeasure μ] (hb : 0 < b)
    (hi : MeasureTheory.Integrable (fun z => macroSelf δ i z.1) μ)
    (hp : p ≤ μ.real (macroOpposed L δ b i)) :
    p*b^2*L ≤ ∫ z in macroOpposed L δ b i, macroSelf δ i z.1 ∂μ := by
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
    (macro_joint_measurable _ _ _ _) (fun _ hz => macro_at hb.le _ hz.1)

end Mott.Wind.Time
