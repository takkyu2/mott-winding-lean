module

public import Winding.JointAxis

/-! # Uniformity in all physical realizations with simultaneous thresholds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec MeasureTheory

theorem joint_winding : Spec.JointWinding := by
  obtain ⟨C,s₀,hC,h₀,h⟩ := timed_cancellation
  obtain ⟨s₁,_,h'⟩ := macro_cancellation
  refine ⟨C,max s₀ s₁,hC,h₀.trans (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨hs₀,hs₁⟩ := max_le_iff.mp hs
  obtain ⟨R,_,_,_,_,M,hR,_,_,_,_,hM,hv⟩ := h s hs₀
  obtain ⟨R',δ,b,p,_,N,hR',hd,hb,hp,_,_,hm⟩ := h' s hs₁
  have ha : 0 < p*b^2/2 := by positivity
  obtain ⟨N',hN⟩ := eventually_atTop.mp ((Tags.large_enough hd 1).and
    ((exponential_small zero_lt_one C ha).and
      (exponential_small (by norm_num : (0:ℝ) < 1/2) 1 ha)))
  refine ⟨min R R',δ,b,p,max M (max N N'),lt_min hR hR',hd,hb,hp,
    hM.trans (le_max_left _ _),fun L hL U t β hu ht hβ he hr => ?_⟩
  obtain ⟨hL₀,hL'⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hL'
  obtain ⟨hr₀,hr₁⟩ := le_min_iff.mp hr
  obtain ⟨hμ,ho,_,_,hbad,hvol⟩ := hv L hL₀ U t β hu ht hβ he hr₀
  obtain ⟨_,_,hmacro⟩ := hm L hL₁ U t β hu ht hβ he hr₁
  obtain ⟨hk,h₁,h₂⟩ := hN L hL₂
  rw [Nat.cast_one] at hk
  rw [neg_mul,one_mul] at h₁
  rw [one_mul,show -(1/2:ℝ)*L = -(L:ℝ)/2 by ring] at h₂
  refine ⟨hμ,(physical_time hu ht he).2,ho,hk,hbad,fun i => ?_⟩
  obtain ⟨_,hpos,hsmall,_⟩ := hvol i
  obtain ⟨_,hprob,_,_,_,_,_,_,_,hres,_⟩ := hmacro i
  exact joint_axis (by omega) hu ht hβ hd hb hp hprob hres hpos hsmall h₁ h₂.le

end Mott.Wind.Time
