module

public import Winding.NeutralLoss
public import Winding.Quantitative

/-! # The self term persists on histories with all three total windings exactly zero -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C K b q : ℝ}

theorem remainder_small (ha : 0 < a) (K : ℝ) :
    ∀ᶠ L : ℕ in atTop, K * (L:ℝ)^4 * Real.exp (-(L:ℝ)) ≤ a/2 := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_pos ha))] with L hl
  rw [mul_assoc]
  exact hl.le

theorem exact_cancellation : Spec.CancellationEvent := by
  obtain ⟨C,s₀,hC,h₀,h⟩ := quantitative
  refine ⟨C,s₀,hC,h₀,fun s hs => ?_⟩
  have ht : 0 < s := by linarith
  obtain ⟨R,a,d,M,hR,ha,hd,hM,hv,_⟩ := h s hs
  have hb := baseCost_pos ht
  have he := (remainder_small ha (remainder s C)).and
    (exponential_small zero_lt_one 4 (show 0 < a/4 by positivity))
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  let ρ := min R (1/512)
  have hρ : 0 < ρ := lt_min hR (by norm_num)
  have hb' : 0 < a / (4 * baseCost s) := by positivity
  refine ⟨ρ,a,d,_,_,max M k,hρ,ha,hd,hb',remainder_pos ht hC,
    hM.trans (le_max_left _ _),fun L hl r hr hu => ?_⟩
  obtain ⟨hl,hk'⟩ := max_le_iff.mp hl
  obtain ⟨hu,hc⟩ := le_min_iff.mp hu
  have hc' : 512*r ≤ 1 := by linarith only [hc]
  have hL := hM.trans hl
  have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hB := (beta_pos ht hr).le
  have hv' := hv L hl r hr hu
  obtain ⟨p₀,hp₀,hp₀'⟩ := nonneutral_sum (L := L) (C := C) hr.le hB
    (fun i => (hv'.2.2.2 i).2.2.1)
  refine ⟨hv',⟨p₀,hp₀,hp₀'⟩,fun i => ?_⟩
  obtain ⟨p,q,hp,hq⟩ := event_sums (by omega : 0 < L) hr.le hB (opposed i) i
  obtain ⟨h₁,h₂⟩ := loss_bound hL hr ht hc' i hp₀ hp₀' hq
  obtain ⟨hv₁,hv₂⟩ := hk L hk'
  rw [neg_mul,one_mul] at hv₂
  have hlow : a/2 * L ≤ q := by
    linarith only [h₂,hv₁,(hv'.2.2.2 i).1,mul_le_mul_of_nonneg_left hl' ha.le]
  have hupper := event_bound (P := opposed i) hL hr ht hc' i hp hq
  have hp' := probability_lower ht hl' ha hv₂.le hlow hupper
  refine ⟨p,q,hp,hq,hp',hlow,h₁,h₂,event_has_witness (P := opposed i) hp ?_⟩
  exact lt_of_lt_of_le (div_pos hb' (pow_pos (zero_lt_one.trans_le hl') _)) hp'

end Mott.Wind
