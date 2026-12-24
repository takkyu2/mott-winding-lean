module

public import Winding.StampSupport

/-! # Positive density exactly on the admissible strict simplices at positive hopping -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

theorem clocks_positive (U : ℝ) (ht : 0 < t) {x : Named L} {v : List (Hop L)}
    {u : Fin v.length → ℝ} (ha : StrictAnti u) (hi : ∀ j, u j ∈ Set.Ioo 0 β)
    (hv : legal x v) : 0 < clocks U t β x v u := by
  induction v generalizing x β with
  | nil => exact Real.exp_pos _
  | cons e v ih =>
    obtain ⟨he,hv⟩ := hv
    simp only [clocks,ite_eq_left (show x e.2 = src e.1 ∧ 0 < u 0 ∧ u 0 < β from
      ⟨he,(hi 0).1,(hi 0).2⟩)]
    refine mul_pos (mul_pos (Real.exp_pos _) ht) (ih (u := fun j => u j.succ) ?_ ?_ hv)
    · exact fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)
    exact fun j => ⟨(hi j.succ).1,ha (Fin.succ_pos j)⟩

theorem positive_stamp_iff (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (z : Timed L) :
    0 < stampDensity U t β z ↔ admissible β z ∧ (0 < t ∨ z.1.2.2 = []) := by
  have hz := Z_pos L (div_nonneg ht hu.le) (mul_nonneg hb.le hu.le)
  constructor
  · intro h
    have ha := stamp_support hl z h
    refine ⟨ha,or_iff_not_imp_left.mpr fun hn => ?_⟩
    obtain rfl := le_antisymm (le_of_not_gt hn) ht
    rcases z with ⟨⟨σ,x,v⟩,u⟩
    cases v with
    | nil => rfl
    | cons e w => simp [stampDensity,clocks] at h
  rintro ⟨⟨hs,hi,hv,hc,_⟩,hh⟩
  rw [stampDensity,ite_eq_left hc]
  refine mul_pos (by positivity) ?_
  rcases hh with h|h
  · exact clocks_positive U h hs hi hv
  rcases z with ⟨⟨σ,x,v⟩,u⟩
  change v = [] at h
  subst v
  exact Real.exp_pos _

theorem nonempty_stamp (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) :
    ∃ z : Timed L, 0 < stampDensity U t β z := by
  let x : Named L := fun _ _ => ⟨0,hl⟩
  have hz := Z_pos L (div_nonneg ht hu.le) (mul_nonneg hb.le hu.le)
  refine ⟨⟨(1,x,[]),fun _ => 0⟩,?_⟩
  have he : endpoint x [] = x ∘ (1 : Wiring (L^3)) := rfl
  simp only [stampDensity,he,↓reduceIte,clocks]
  positivity

end Mott.Wind.Time
