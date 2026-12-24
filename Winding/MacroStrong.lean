module

public import Winding.MacroScalar

/-! # Uniform same-cycle winding, all-axis neutrality and absolute cancellation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec MeasureTheory
variable {L : ℕ} {U t β s δ b a p K : ℝ} {i : Axis} {μ : Measure (Timed L)}
  {z : Timed L} {x : Spec.Path L} {A B : Finset (Particle L)}

theorem witness_same (hl : 0 < L) (hb : 0 < b) (hz : z ∈ macroOpposed L δ b i) :
    pathNeutral z.1 ∧ ∃ A ∈ cycles z.1.1, δ * (L:ℝ)^3 ≤ A.card ∧
      b * Real.sqrt L ≤ |pathTurns i z.1 A| ∧ hasCompensation i z.1 A := by
  obtain ⟨A,hA,ha,hw⟩ := hz.1
  have hp := (mul_pos hb (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl))).trans_le hw
  exact ⟨hz.2.1,A,hA,ha,hw,compensation hz.2.1 hA (abs_pos.mp hp)⟩

set_option maxHeartbeats 600000 in
theorem macro_cancellation : Spec.MacroCancellation := by
  obtain ⟨C,s₀,_,h₀,h⟩ := timed_cancellation
  obtain ⟨s₁,_,h'⟩ := ScaleChoice.macro_winding
  refine ⟨max s₀ s₁,h₀.trans (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨hs₀,hs₁⟩ := max_le_iff.mp hs
  obtain ⟨R,_,_,_,K,M,hR,_,_,_,_,hM,hv⟩ := h s hs₀
  obtain ⟨R',δ,b,p,N,hR',hd,hb,hp,_,hm⟩ := h' s hs₁
  let a := p/2*b^2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N',hN⟩ := eventually_atTop.mp
    ((residual_scale K).and ((exponential_small zero_lt_one (3*C) (half_pos hp)).and
      (exponential_small (by norm_num : (0:ℝ) < 1/2) 1 (half_pos ha))))
  refine ⟨min R R',δ,b,p/2,a,max M (max N N'),lt_min hR hR',hd,hb,half_pos hp,ha,
    hM.trans (le_max_left _ _),fun L hL U t β hu ht hβ he hr => ?_⟩
  obtain ⟨hL₀,hL₁⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hL₁
  obtain ⟨hr₀,hr₁⟩ := le_min_iff.mp hr
  obtain ⟨hμ,ho,_,_,hbad,hvol⟩ := hv L hL₀ U t β hu ht hβ he hr₀
  let := hμ
  refine ⟨hμ,ho,fun i => ?_⟩
  have hl : 0 < L := by omega
  have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨h₁,h₂,h₃⟩ := hN L hL₂
  rw [neg_mul,one_mul] at h₂
  rw [one_mul,show -(1/2:ℝ)*L = -(L:ℝ)/2 by ring] at h₃
  have hprob := macro_joint_prob hl hb ((hm L hL₁ U t β hu ht hβ he hr₁).2 i).2
    (hbad.trans h₂.le)
  have hi := macro_integrable hl hu ht.le hβ δ i
  have hj := (restrict_total hl hu ht.le hβ i Set.univ).1
  have hq := macro_joint_integral hb hi hprob
  have hq' := setIntegral_le_integral (s := macroOpposed L δ b i)
    hi (ae_of_all _ fun _ => macro_nonneg _ _ _)
  have hres := residual_integrable hj
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hloss,_⟩ := hvol i
  have hx := (residual_mean hj).trans
    ((mul_le_mul_of_nonneg_left hloss (by positivity : 0 ≤ (L:ℝ)^3)).trans h₁)
  obtain ⟨hy,hratio⟩ := residual_control hi hres
  exact ⟨macro_joint_measurable _ _ _ _,hprob,fun _ hz => witness_same hl hb hz,
    hi,hy,hres,hq,hq',(opposed_pair hi b).2,hx,hratio.trans hx,
    residual_ratio hl' ha (hq.trans hq') (hratio.trans hx) h₃.le⟩

end Mott.Wind.Time
