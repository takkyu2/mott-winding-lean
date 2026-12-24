module

public import Winding.JointStatement
public import Winding.TagFixed

/-! # A common self-term constant p b² from the joint event, for both cancellation ratios -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec MeasureTheory
variable {L : ℕ} {U t β s δ b p C : ℝ} {i : Axis}

set_option maxHeartbeats 800000 in
theorem joint_axis (hl : 0 < L) (hu : 0 < U) (ht : 0 < t) (hβ : 0 < β)
    (hd : 0 < δ) (hb : 0 < b) (hp : 0 < p)
    (hprob : p ≤ (timedGibbs L U t β).real (macroOpposed L δ b i))
    (hres : (∫ z, pathResidual i z.1 ∂timedGibbs L U t β) ≤ Real.exp (-(L:ℝ)/2))
    (hpos : 0 < timedI L U t β i + timedJ L U t β i)
    (hsmall : timedI L U t β i + timedJ L U t β i ≤ C*Real.exp (-(L:ℝ)))
    (h₁ : C*Real.exp (-(L:ℝ)) < p*b^2/2)
    (h₂ : Real.exp (-(L:ℝ)/2) ≤ p*b^2/2) :
    JointAxis L U t β C δ b p i := by
  obtain ⟨_,_,_,_,_,hμ,_,_,_,_,hv⟩ := timed_law L hl U t β hu ht.le hβ
  let := hμ
  obtain ⟨_,_,hi,_,_,hs,hf,hf',he,_⟩ := hv i
  have hm := macro_integrable hl hu ht.le hβ δ i
  have hq := macro_joint_integral hb hm hprob
  have hq' := setIntegral_le_integral (s := macroOpposed L δ b i) hm
    (ae_of_all _ fun _ => macro_nonneg _ _ _)
  have hx : (∫ z, macroSelf δ i z.1 ∂timedGibbs L U t β) ≤ timedI L U t β i :=
    integral_mono hm hi fun _ => macro_le _ _ _
  have hX := hq.trans hq'
  have hℓ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have ha : 0 < p*b^2 := by positivity
  have hI := (le_div_iff₀ (Nat.cast_pos.mpr hl)).mpr (hX.trans hx)
  have herr := (residual_control hm (residual_integrable hi)).2
  obtain ⟨hy,hxy⟩ := residual_ratio hℓ ha hX (herr.trans hres) h₂
  obtain ⟨_,hj,_,hij⟩ := ratio_interval ha hℓ hI hpos.le hsmall h₁
  have hIp := (mul_pos ha (Nat.cast_pos.mpr hl)).trans_le (hX.trans hx)
  have hstrict := div_pos hpos hIp
  rw [add_div,div_self hIp.ne',add_comm] at hstrict
  refine ⟨macro_joint_measurable _ _ _ _, hprob,fun _ hz => witness_same hl hb hz,
    fun P hP => ?_, hq,hq',hx,hI,(opposed_pair hm b).2,herr,hres,hy,hxy,
    hs,hf,hf',he,hpos,hsmall,hj,hstrict,hij⟩
  exact ⟨Tags.prescribe hl hu ht.le hβ hd (Tags.empty_lower hl hu ht.le hβ hprob) hP,
    Tags.opposite hl hu ht.le hβ δ b i P⟩

end Mott.Wind.Time
