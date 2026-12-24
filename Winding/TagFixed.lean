module

public import Winding.TagMain

/-! # Any fixed number of tags, with a nonempty choice at every sufficiently large volume -/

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

theorem label_set {k : ℕ} (h : k ≤ L^3) :
    ∃ P : Finset (Particle L), P.card = k := by
  have hi : Function.Injective (Fin.castLE h) := by
    intro x y he
    exact Fin.ext (congrArg (fun z : Particle L => z.val) he)
  exact ⟨univ.image (Fin.castLE h),by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]⟩

theorem fixed_tags : Spec.FixedTags := by
  obtain ⟨s₀,h₀,h⟩ := tagged_winding
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨R,δ,b,p,M,hR,hδ,hb,hp,hM,hv⟩ := h s hs
  refine ⟨R,δ,b,hR,hδ,hb,fun k hk => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (large_enough hδ k)
  refine ⟨p*(δ/2)^k,max M (max k N),by positivity,hM.trans (le_max_left _ _),fun L hL => ?_⟩
  obtain ⟨hm,hn⟩ := max_le_iff.mp hL
  obtain ⟨hk',hn⟩ := max_le_iff.mp hn
  have h₁ : 1 ≤ L := by omega
  refine ⟨label_set (hk'.trans (le_self_pow₀ h₁ (by decide))),fun U t β hu ht hβ he hr => ?_⟩
  obtain ⟨hμ,hc,_,h'⟩ := hv L hm U t β hu ht hβ he hr
  let := hμ
  refine ⟨hμ,hc,fun i P hP => ?_⟩
  obtain ⟨_,hme,heq,hd,hlower⟩ := h' i P
  have hne := hd (card_pos.mp (hP.symm ▸ hk))
  rw [hP] at hlower
  have hpos := hlower (hN L hn)
  exact ⟨hne,hpos,hpos.trans_eq heq,heq,by rw [measureReal_union hne hme,← heq,two_mul]⟩

end Mott.Wind.Tags
