module

public import Winding.MacroStrongStatement
public import Winding.MacroNeutral

/-! # Pointwise cancellations indexed by the distinguished cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec MeasureTheory
variable {L : ℕ} {U t β s δ b a p K : ℝ} {i : Axis} {μ : Measure (Timed L)}
  {z : Timed L} {x : Spec.Path L} {A B : Finset (Particle L)}

theorem row_value (i : Axis) (hA : A ∈ cycles x.1) :
    pathTurns i x A ^ 2 + (∑ B ∈ (cycles x.1).erase A, pathTurns i x A * pathTurns i x B) =
      pathTurns i x A * totalTurns i x := by
  rw [totalTurns,← add_sum_erase _ _ hA,← mul_sum,mul_add,sq]

theorem residual_zero (i : Axis) (hn : pathNeutral x) : pathResidual i x = 0 := by
  refine sum_eq_zero fun A ha => ?_
  rw [row_value i ha,hn i,mul_zero,abs_zero]

theorem residual_nonneg (i : Axis) (x : Spec.Path L) : 0 ≤ pathResidual i x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem residual_bound (i : Axis) (x : Spec.Path L) :
    pathResidual i x ≤ (L:ℝ)^3 * pathSelf i x := by
  let T := cycles x.1
  let W := pathTurns i x
  have hn : (T.card:ℝ) ≤ (L:ℝ)^3 := by
    have hh : T.card ≤ L^3 := card_image_le.trans_eq (by simp)
    exact_mod_cast hh
  have hv : 0 ≤ ∑ A ∈ T, |W A| := sum_nonneg fun _ _ => abs_nonneg _
  have he : pathResidual i x = (∑ A ∈ T, |W A|) * |totalTurns i x| := by
    rw [sum_mul]
    exact sum_congr rfl fun A ha => by rw [row_value i ha,abs_mul]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs W T) hv).trans ?_
  rw [← sq]
  have hc : (∑ A ∈ T, |W A|)^2 ≤ (T.card:ℝ) * ∑ A ∈ T, |W A|^2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [sq_abs] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => sq_nonneg _))

theorem residual_select (i : Axis) (x : Spec.Path L)
    (S : Finset (Finset (Particle L))) (hs : S ⊆ cycles x.1) :
    |(∑ A ∈ S, pathTurns i x A ^ 2) +
      ∑ A ∈ S, ∑ B ∈ (cycles x.1).erase A, pathTurns i x A * pathTurns i x B| ≤
      pathResidual i x := by
  rw [← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))

theorem residual_macro (i : Axis) (x : Spec.Path L) (δ : ℝ) :
    |macroSelf δ i x + macroCross δ i x| ≤ pathResidual i x :=
  residual_select i x _ (filter_subset _ _)

end Mott.Wind.Time
