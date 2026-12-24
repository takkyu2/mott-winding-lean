module

public import Winding.Quantitative

/-! # The physical t, U and inverse temperature, held fixed through the volume limit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C : ℝ}

theorem response_sum (hL : 3 ≤ L) (hU : 0 < U) (hr : 0 ≤ r) (hb : 0 < β) (i : Axis) :
    I L r (β*U) i + J L r (β*U) i = β*L*helicity L U r β i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,hw,_⟩ := finite_volume (L := L) (by omega) hU hr hb i
  exact he.trans hw

theorem physical_parameters : Spec.Physical := by
  obtain ⟨C,s₀,hC,h₀,hw⟩ := quantitative
  have hs₀ : 0 < s₀ := by linarith
  refine ⟨s₀,hs₀,fun s hs => ?_⟩
  obtain ⟨R,a,d,L₀,hR,ha,hd,hL₀,hb,hq,ho⟩ := hw s hs
  refine ⟨R,a,C,d,hR,ha,hC,hd,fun U t hU ht hR' => ?_⟩
  let r := t/U
  let β := s*U/(2*t^2)
  have hr : 0 < r := div_pos ht hU
  have hs' := hs₀.trans_le hs
  have ht' : 0 < β := by unfold β; positivity
  have he : β*U = beta s r := by unfold β beta r; field_simp
  refine ⟨ht',by field_simp,ho r hr hR' U hU,?_,fun i => ?_⟩
  · filter_upwards [eventually_ge_atTop L₀] with L hl
    have hL := hL₀.trans hl
    have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hm := hb L hl r hr hR'
    refine ⟨?_,fun i => ?_⟩
    · change d ≤ giantMass L r (β*U) d
      rw [he]; exact hm.2.2.1
    obtain ⟨hi,h₁,h₂,h₃,_⟩ := hm.2.2.2 i
    have hw' := response_sum hL hU hr.le ht' i
    rw [← he] at hi h₁ h₂ h₃
    refine ⟨(le_div_iff₀ hp).mpr hi,h₃,hw',?_,hw'.symm.trans_le h₂⟩
    exact nonneg_of_mul_nonneg_right (hw' ▸ h₁) (mul_pos ht' hp)
  change Tendsto (fun L : ℕ => J L r (β*U) i / I L r (β*U) i) atTop (𝓝 (-1))
  rw [he,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hq ε hε] with L h
  rw [Real.dist_eq,sub_neg_eq_add]
  exact h r hr hR' i

end Mott.Wind
