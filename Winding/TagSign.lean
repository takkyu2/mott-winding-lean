module

public import Winding.TagLaw
public import Winding.MacroPairStatement

/-! # The two orientations and the unlabelled macroscopic event -/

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

theorem signed_cover (δ b : ℝ) (i : Axis) :
    macroOpposed L δ b i ⊆
      taggedEvent δ b i ∅ 1 ∪ taggedEvent δ b i ∅ (-1) := by
  rintro z ⟨⟨A,hA,hc,hw⟩,hn,_⟩
  rcases le_total 0 (pathTurns i z.1 A) with ha|ha
  · left
    exact ⟨hn,A,hA,empty_subset _,hc,by rwa [one_mul,← abs_of_nonneg ha]⟩
  right
  exact ⟨hn,A,hA,empty_subset _,hc,by rwa [neg_one_mul,← abs_of_nonpos ha]⟩

theorem signed_disjoint (hl : 0 < L) (hb : 0 < b) (δ : ℝ) (i : Axis) (hp : P.Nonempty) :
    Disjoint (taggedEvent δ b i P 1) (taggedEvent δ b i P (-1)) := by
  obtain ⟨j,hj⟩ := hp
  apply Set.disjoint_left.mpr
  rintro z ⟨_,A,hA,hPA,_,hw⟩ ⟨_,B,hB,hPB,_,hw'⟩
  have ha := (mem_filter.mp (show j ∈ univ.filter (fun j => orbit z.1.1 j = A)
    by rw [fiber hA]; exact hPA hj)).2
  have he := (mem_filter.mp (show j ∈ univ.filter (fun j => orbit z.1.1 j = B)
    by rw [fiber hB]; exact hPB hj)).2
  have hab : A = B := ha.symm.trans he
  rw [hab] at hw
  have ht := mul_pos hb (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl))
  linarith only [hw,hw',ht]

theorem empty_lower (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (h : p ≤ (timedGibbs L U t β).real (macroOpposed L δ b i)) :
    p/2 ≤ (timedGibbs L U t β).real (taggedEvent δ b i ∅ 1) := by
  let := timed_probability hl hu ht hb
  have he := (h.trans (measureReal_mono (signed_cover δ b i))).trans (measureReal_union_le _ _)
  rw [← opposite hl hu ht hb δ b i ∅] at he
  linarith only [he]

end Mott.Wind.Tags
