module

public import Winding.TagSign
public import Winding.TagExtend
public import Winding.MacroStrong

/-! # Uniform positive probabilities for prescribed labels and prescribed orientation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Tags
set_option synthInstance.maxSize 512

open Spec Time MeasureTheory
variable {L : ℕ} {U t β s δ b a p : ℝ} {i : Axis}
  {τ : Wiring (L^3)} {g : Perm (Site L)} {d : Perm (Edge L)}
  {x : Named L} {v : List (Hop L)} {z : Timed L} {q : Spec.Path L}
  {A P : Finset (Particle L)}

theorem large_enough (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, (k:ℝ) ≤ δ * (L:ℝ)^3 / 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)*2/δ)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with L h hL
  have ha : (1:ℝ) ≤ L := by exact_mod_cast hL
  have he := (div_lt_iff₀ hδ).mp (hn.trans_le (Nat.cast_le.mpr h))
  have hc : (L:ℝ) ≤ (L:ℝ)^3 := le_self_pow₀ ha (by decide)
  linarith only [he,mul_le_mul_of_nonneg_left hc hδ.le]

theorem tagged_winding : Spec.TaggedWinding := by
  obtain ⟨s₀,h₀,h⟩ := macro_cancellation
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨R,δ,b,p,a,M,hR,hδ,hb,hp,_,hM,hv⟩ := h s hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (large_enough hδ 1)
  refine ⟨R,δ,b,p/2,max M N,hR,hδ,hb,half_pos hp,hM.trans (le_max_left _ _),
    fun L hL U t β hu ht hβ he hr => ?_⟩
  obtain ⟨hm,hn⟩ := max_le_iff.mp hL
  have hl : 0 < L := by omega
  obtain ⟨hμ,hc,hx⟩ := hv L hm U t β hu ht hβ he hr
  refine ⟨hμ,hc,by simpa only [Nat.cast_one] using hN L hn,fun i P =>
    ⟨measurable_tagged _ _ _ _ _, measurable_tagged _ _ _ _ _,
      opposite hl hu ht.le hβ δ b i P, signed_disjoint hl hb δ i,?_⟩⟩
  exact prescribe hl hu ht.le hβ hδ (empty_lower hl hu ht.le hβ (hx i).2.1)

end Mott.Wind.Tags
