module

public import Winding.NeutralWitness

/-! # Full support at positive hopping and strict finite-volume helicity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

theorem full_support : Spec.FullSupport := by
  intro L hl U t β hu ht hb
  have hr := div_pos ht hu
  have hB := mul_pos hb hu
  refine ⟨support_fibers hl hu ht hb,fun i => ?_,fun h => neutral_examples h hr hB⟩
  obtain ⟨hi,hw⟩ := strict_moments hl hr hB i
  refine ⟨hi,hw,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,hd,_⟩ := finite_volume hl hu hr.le hb i
  have hp := hw.trans_eq (he.trans hd)
  exact pos_of_mul_pos_right hp (mul_nonneg hb.le (Nat.cast_nonneg L))

end Mott.Wind.Time
