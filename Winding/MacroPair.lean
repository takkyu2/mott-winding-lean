module

public import Winding.MacroLoss

/-! # Exact compensation for the macroscopic cycle contribution on a joint winding event -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter MeasureTheory
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec
variable {L : ℕ} {U t β s δ b a p K : ℝ} {i : Axis} {μ : Measure (Timed L)}

theorem macro_pair : Spec.MacroPair := by
  obtain ⟨C,s₀,_,h₀,h⟩ := timed_cancellation
  obtain ⟨s₁,_,h'⟩ := macroscopic_moment
  refine ⟨max s₀ s₁,lt_of_lt_of_le (by linarith only [h₀] : 0 < s₀) (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨hs₀,hs₁⟩ := max_le_iff.mp hs
  have ht : 0 < s := by linarith only [h₀,hs₀]
  obtain ⟨R,_,_,_,K,M,hR,_,_,_,_,hM,hv⟩ := h s hs₀
  obtain ⟨R',d,a,N,hR',hd,ha,_,hm⟩ := h' s hs₁
  have hb := baseCost_pos ht
  let b := Real.sqrt (a/4*d)
  have hb' : 0 < b := by unfold b; positivity
  have hk : b^2/d ≤ a/4 := by
    unfold b
    rw [Real.sq_sqrt (by positivity),mul_div_cancel_right₀ _ hd.ne']
  obtain ⟨N',hN⟩ := eventually_atTop.mp
    ((exponential_small zero_lt_one 4 (show 0 < a/4 by positivity)).and (remainder_small (half_pos ha) K))
  refine ⟨min R (min R' (1/512)),d,b,a/(4*baseCost s),a/2,max M (max N N'),
    lt_min hR (lt_min hR' (by norm_num)),hd,hb',by positivity,half_pos ha,
    hM.trans (le_max_left _ _),fun L hL U t β hu ht' hb₀ he hr => ?_⟩
  obtain ⟨hL₀,hL₁⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hL₁
  obtain ⟨hr₀,hr₁⟩ := le_min_iff.mp hr
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr₁
  obtain ⟨hμ,ho,_,_,_,hvol⟩ := hv L hL₀ U t β hu ht' hb₀ he hr₀
  let := hμ
  refine ⟨hμ,ho,fun i => ?_⟩
  have hl : 3 ≤ L := hM.trans hL₀
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨h₁,h₂⟩ := hN L hL₂
  rw [neg_mul,one_mul] at h₁
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hloss,_⟩ := hvol i
  obtain ⟨hi,hm'⟩ := (hm L hL₁ U t β hu ht' hb₀ he hr₁).2 i
  have hj := (restrict_total (by omega : 0 < L) hu ht'.le hb₀ i Set.univ).1
  have hq := opposed_gain (by omega : 0 < L) hd hi hj hm' hk
    (hloss.trans (h₂.trans (by linarith only [mul_le_mul_of_nonneg_left hp ha.le])))
  refine ⟨(macro_measurable _ _ _ _).inter (preimage_timed _),?_,hq,opposed_pair hi _⟩
  have he' := timed_bound hl hu ht' hb₀ he ht (by linarith only [hr₂])
    (fun p => (∃ A ∈ cycles p.1, d*(L:ℝ)^3 ≤ A.card ∧ b*Real.sqrt L ≤ |pathTurns i p A|) ∧
      pathOpposed i p) i
  exact probability_lower ht hp ha h₁.le hq
    ((integral_mono hi.integrableOn hj.integrableOn (fun _ => macro_le _ _ _)).trans he')

end Mott.Wind.Time
