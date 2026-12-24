module

public import Winding.DetectSignal
public import Winding.Oscillation

/-! # The mass ramp pays for changes of the parent cutoff -/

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

def selected (p : α) (ρ : α → ℝ) (δ : ℝ) (T : Finset α) :=
  if ∃ c, loop (D.run c) p = T then withMass δ ρ T else 0

theorem selection (ρ : α → ℝ) (p : α) (hδ : 0 < δ) :
    Screen D p ρ δ (selected D p ρ δ) where
  low := by intro T; unfold selected; split; exact ramp_pos _ _; exact le_rfl
  high := by intro T; unfold selected; split; exact ramp_le _ _; exact zero_le_one
  long := by
    intro T hn
    by_contra! hx
    apply hn
    simp [selected,withMass,ramp_zero (by positivity : 0 < 3*δ) hx]
  real := by
    intro T hn
    by_contra hx
    exact hn (ite_eq_right hx)

theorem selected_loop (ρ : α → ℝ) (δ : ℝ) (p : α) (c : Toss ι) :
    selected D p ρ δ (loop (D.run c) p) = withMass δ ρ (loop (D.run c) p) :=
  ite_eq_left ⟨c,rfl⟩

theorem selected_cost (ρ : α → ℝ) (δ : ℝ) (p : α) (c : Toss ι) (B : Finset α) :
    oscill D (selected D p ρ δ) (loop (D.run c) p) B ≤
      |withMass δ ρ (loop (D.run c) p) - withMass δ ρ (loop (D.run c) p ∪ B)| := by
  let A := loop (D.run c) p
  change oscill D _ A B ≤ |withMass δ ρ A - withMass δ ρ (A ∪ B)|
  by_cases ht : admitted D (A ∪ B)
  swap
  · rw [oscill,flag_zero ht,mul_zero]
    exact abs_nonneg _
  obtain ⟨b,hb⟩ := ht
  have he : ∃ a, loop (D.run a) p = A ∪ B :=
    ⟨b,identify hb (mem_union_left _ (own _ _))⟩
  have hg : admitted D (A ∪ B) := ⟨b,hb⟩
  have hh : selected D p ρ δ A = withMass δ ρ A := selected_loop D ρ δ p c
  rw [oscill,flag_one hg,mul_one,hh,selected,ite_eq_left he,← sq_abs,sq]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
  unfold withMass
  exact ⟨by linarith only [ramp_pos (3*δ) (netCharge ρ A),ramp_le (3*δ) (netCharge ρ (A ∪ B))],
    by linarith only [ramp_le (3*δ) (netCharge ρ A),ramp_pos (3*δ) (netCharge ρ (A ∪ B))]⟩

theorem motion_bound (p : α) (hδ : 0 < δ) (hρ : Distribution ρ) :
    motion D (selected D p ρ δ) p ≤ 1/(3*δ) := by
  refine Weighted.eval_upper _ (fair ι).total fun c _ => ?_
  exact (sum_le_sum fun B _ => selected_cost D ρ δ p c B).trans
    (mass_fluctuates hδ hρ _ _ (listed _ _))

end Mott.Wind.Detect
