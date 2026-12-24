module

public import Winding.OnGiant

/-! # Uniform exact cancellation in the presence of a macroscopic particle cycle -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

theorem giant_cancellation : Spec.GiantCancellation := by
  obtain ⟨C,s₀,hC,h₀,h⟩ := timed_cancellation
  obtain ⟨s₁,_,h'⟩ := ScaleChoice.marked_lower
  refine ⟨C,max s₀ s₁,hC,h₀.trans (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨hs₀,hs₁⟩ := max_le_iff.mp hs
  have ht : 0 < s := by linarith only [h₀,hs₀]
  obtain ⟨R,_,d,_,K,M,hR,_,hd,_,hK,hM,hv⟩ := h s hs₀
  obtain ⟨R',a,g,hR',ha,hg,hm⟩ := h' s hs₁
  have hb := baseCost_pos ht
  let b := a / (4*baseCost s)
  have hb' : 0 < b := by unfold b; positivity
  have he := (exponential_small zero_lt_one C (half_pos ha)).and
    ((exponential_small zero_lt_one 4 (show 0 < a/4 by positivity)).and
      ((remainder_small ha K).and hm))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨min R (min R' (1/512)),a,min d (g/4),b,K,max M N,
    lt_min hR (lt_min hR' (by norm_num)),ha,lt_min hd (by positivity),hb',hK,
    hM.trans (le_max_left _ _),fun L hL U t β hu ht' hb₀ he' hr => ?_⟩
  obtain ⟨hL₀,hL₁⟩ := max_le_iff.mp hL
  obtain ⟨hr₀,hr₁⟩ := le_min_iff.mp hr
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr₁
  obtain ⟨hμ,ho,hp,hd',_,hvol⟩ := hv L hL₀ U t β hu ht' hb₀ he' hr₀
  let := hμ
  have hd₀ := min_le_left d (g/4)
  refine ⟨hμ,ho,hd₀.trans hp,(hd₀.trans hd').trans
    (measureReal_mono (giant_subset hd₀ L)),fun i => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hN L hL₁
  rw [neg_mul,one_mul] at h₁ h₂
  obtain ⟨_,_,htot,_,_,_,_,_,_,_,_,hloss,_⟩ := hvol i
  exact on_giant (hM.trans hL₀) hu ht' hb₀ he' ht (by linarith only [hr₂])
    ha (min_le_right d (g/4)) hC hK h₁ h₂.le h₃ i ((h₄ _ (div_pos ht' hu) hr₁).2 i)
    htot hloss

end Mott.Wind.Time
