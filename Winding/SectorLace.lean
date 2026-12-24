module

public import Winding.SectorExtend

/-! # Enlarging a realizable support without changing a split test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Sector
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {x p : α} {A B T : Finset α}
  (D : Switches ι α) {a b c : Toss ι} (h : ι → ℝ) {K : ℝ}

theorem add_uniform (hb : D.Built) (hc : loop (D.run c) p = T) (ht : gates D T = univ)
    (hx : x ∉ T) (a : Toss ι) :
    let E := Pinned.lace D (swap p x)
    let S := T ∪ loop (D.run c) x
    (loop (E.run a) p = S ↔ loop (D.run a) p = T) ∧
    (Twin (E.run a) S p ↔ Twin (D.run a) T p) ∧
    off E S p a = off D T p a := by
  have hp : p ∈ T := hc ▸ own _ _
  have he : Apart (gates D T) c a := fun i hi => (hi (ht.symm ▸ mem_univ i)).elim
  have hs : sealed (D.run c) T := loop_closed (hc ▸ listed _ _)
  have ho : loop (D.run c) x ∈ outside (D.run c) T := (Pinned.mem_outer hs).mpr hx
  rw [outer_fixed D hb he] at ho
  have hg := identify (mem_filter.mp ho).1 (own (D.run c) x)
  have hh := add_cut ((mask_sealed D hb he).mp hs) hp hx
  dsimp only at hh
  rw [hg] at hh
  exact hh

theorem amplify (D : Switches ι α) {T : Finset α} (hb : D.Built) (hc : loop (D.run c) p = T) (ht : gates D T = univ) :
    ∃ E : Switches ι α, E.Built ∧ E.left = D.left ∧ E.right = D.right ∧
    loop (E.run c) p = univ ∧ chance E univ p = chance D T p ∧
      ∀ F, twins E univ p F = twins D T p F := by
  by_cases h : T = univ
  · rw [h] at hc ⊢
    exact ⟨D,hb,rfl,rfl,hc,rfl,fun _ => rfl⟩
  have hs : ∃ x, x ∉ T := by
    by_contra! hn
    exact h (eq_univ_iff_forall.mpr hn)
  obtain ⟨x,hx⟩ := hs
  let E := Pinned.lace D (swap p x)
  let S := T ∪ loop (D.run c) x
  have hne : T ⊂ S := ⟨subset_union_left,fun he => hx (he (mem_union_right _ (own _ _)))⟩
  have hg : gates E S = univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    obtain ⟨hl,hr⟩ := (mem_gates D).mp (ht.symm ▸ mem_univ j)
    exact (mem_gates E).mpr ⟨hne.1 hl,hne.1 hr⟩
  have eq := add_uniform D hb hc ht hx
  have hy : loop (E.run c) p = S := (eq c).1.mpr hc
  obtain ⟨K,hK,hl,hr,hm,hn,he⟩ := amplify E (Pinned.lace_built D hb _) hy hg
  refine ⟨K,hK,hl,hr,hm,hn.trans ?_,fun F => (he F).trans ?_⟩
  · rw [chance,chance,Weighted.event_flag,Weighted.event_flag]
    exact Weighted.eval_congr _ fun a _ => congrArg flag (propext (eq a).1)
  refine Weighted.eval_congr _ fun a _ => ?_
  exact if_congr (eq a).2.1 (congrArg F (eq a).2.2) rfl
termination_by Fintype.card α - T.card
decreasing_by
  have := Finset.card_lt_card hne
  have := Finset.card_le_univ S
  unfold S at *
  omega

end Mott.Wind.Sector
