module

public import Winding.DetectGain

/-! # Only a realizable three-cycle union can incur a cross term -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

variable (R : Finset α → ι → ℝ) {C : Finset α}

omit [Fintype α] in
theorem no_bridge (hn : ¬∃ i, Meets D i A B) (h : ι → ℝ) :
    bridge D h A B = 0 := by
  refine sum_eq_zero fun j _ => ?_
  change skewAt D j A B * h j = 0
  rw [skew_zero D (fun he => hn ⟨j,he⟩),zero_mul]

theorem no_cross (δ : ℝ) (ρ : α → ℝ) (ht : Three (D.run c) A B C)
    (hn : ¬ admitted D (A ∪ B ∪ C)) :
    crossValue D (spend δ ρ) R (fraction δ ρ) A B C = 0 := by
  rw [cross_scalar D R δ ρ ht]
  by_cases hm : ∃ i, Meets D i A B
  · obtain ⟨i,hi⟩ := hm
    have he : ¬∃ j, Meets D j A C := by
      rintro ⟨j,hj⟩
      exact hn ⟨_,ht.gather D hi hj⟩
    simp [compound,between,no_bridge D he]
  simp [compound,between,no_bridge D hm]

def activeTriple (ρ : α → ℝ) (A B C : Finset α) :=
  weightedTriples D R ρ A B C * flag (admitted D (A ∪ B ∪ C))

def activePair (ρ : α → ℝ) (A B : Finset α) :=
  weightedPairs D R ρ A B * flag (admitted D (A ∪ B))

theorem active_bound (hδ : 0 < δ) (hρ : Distribution ρ) (ht : Three (D.run c) A B C) :
    crossValue D (spend δ ρ) R (fraction δ ρ) A B C ≤
      4 * slope δ * (activeTriple D R ρ A B C + activeTriple D R ρ A C B) := by
  rw [activeTriple,activeTriple,union_right_comm A C B]
  by_cases hm : admitted D (A ∪ B ∪ C)
  · rw [flag_one hm,mul_one,mul_one]
    exact weighted_bound D R hδ hρ ht
  rw [flag_zero hm,no_cross D R δ ρ ht hm,mul_zero,mul_zero,add_zero,mul_zero]

theorem active_total (hδ : 0 < δ) (hρ : Distribution ρ) (c : Toss ι) :
    triAll (D.run c) (crossValue D (spend δ ρ) R (fraction δ ρ)) ≤
      8 * slope δ * triAll (D.run c) (activeTriple D R ρ) := by
  refine (triAll_mono (G := fun A B C =>
    4 * slope δ * (activeTriple D R ρ A B C + activeTriple D R ρ A C B))
    (fun _ _ _ ht => active_bound D R hδ hρ ht)).trans_eq ?_
  rw [triAll_mul,triAll_add,triAll_swap _ (activeTriple D R ρ)]
  ring

end Mott.Wind.Detect
