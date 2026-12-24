module

public import Winding.LimitStatement
public import Winding.Parameters

/-! # Lower and upper thermodynamic limits without a finite-limit hypothesis -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace Mott.Wind

theorem physical_limits : Spec.PhysicalLimits := by
  obtain ⟨s₀,h₀,h⟩ := physical_parameters
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨R,a,C,d,hR,ha,hC,hd,hh⟩ := h s hs
  refine ⟨R,a,C,d,hR,ha,hC,hd,fun U t hu ht hr => ?_⟩
  obtain ⟨hb,he,ho,hv,htend⟩ := hh U t hu ht hr
  refine ⟨hb,he,ho,?_,fun i => ?_⟩
  · filter_upwards [hv,eventually_gt_atTop 0] with L hL hl
    have hℓ : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
    refine ⟨hL.1,fun i => ?_⟩
    obtain ⟨hi,hj,hw,hn,hc⟩ := hL.2 i
    refine ⟨hi,hj,?_,mul_nonneg hb.le hn,(le_div_iff₀ hℓ).mpr ?_⟩
    · rw [hw,div_eq_iff hℓ.ne']
      ring
    rwa [mul_right_comm]
  have ha' : (0:EReal) < a := by
    rw [← EReal.coe_zero,EReal.coe_lt_coe_iff]
    exact ha
  have hn' : (↑(-(a/2)):EReal) < 0 := by
    rw [← EReal.coe_zero,EReal.coe_lt_coe_iff]
    exact neg_lt_zero.mpr (half_pos ha)
  refine ⟨ha'.trans_le (le_liminf_of_le (by isBoundedDefault) ?_),
    lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) hn',?_,htend i⟩
  · exact hv.mono fun L hL => EReal.coe_le_coe_iff.mpr (hL.2 i).1
  · exact hv.mono fun L hL => EReal.coe_le_coe_iff.mpr (hL.2 i).2.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hv,exponential_small zero_lt_one C hε] with L hL hx
  obtain ⟨_,_,hw,hn,hc⟩ := hL.2 i
  rw [Real.dist_eq,sub_zero,hw,abs_of_nonneg (mul_nonneg (mul_nonneg hb.le
    (Nat.cast_nonneg _)) hn)]
  rw [neg_mul,one_mul] at hx
  exact hc.trans_lt hx

end Mott.Wind
