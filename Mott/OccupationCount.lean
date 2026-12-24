module

public import Mott.Occupation
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-! # Exponential bound on canonical sector dimensions via a generating weight -/

@[expose] public section
noncomputable section
open Classical Finset

namespace Mott

theorem half_sum_le (p : ℕ) : ∑ j : Fin p, ((1:ℝ) / 2) ^ j.val ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul ((1:ℝ) / 2) p
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) p]

theorem occ_card_geom (S : Type) [Fintype S] (p : ℕ) :
    (Fintype.card (Occ S p) : ℝ) * (1 / 2) ^ p ≤ 2 ^ Fintype.card S := by
  let j : Occ S p → S → Fin (p+1) := fun u a => ⟨number u a, Nat.lt_succ_of_le (number_le u a)⟩
  have inj : Function.Injective j :=
    fun _ _ h => occ_ext fun a => congrArg Fin.val (congrFun h a)
  let f : (S → Fin (p+1)) → ℝ := fun x => ∏ a, ((1:ℝ) / 2) ^ (x a).val
  have hv (u : Occ S p) : f (j u) = (1 / 2) ^ p := by
    simp only [f, j, prod_pow_eq_pow_sum, number_sum]
  calc
    _ = ∑ u : Occ S p, f (j u) := by simp [hv]
    _ = ∑ x ∈ univ.image j, f x := (sum_image inj.injOn).symm
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
      dsimp [f]; exact prod_nonneg fun _ _ => by positivity
    _ = ∏ _ : S, ∑ i : Fin (p+1), ((1:ℝ) / 2) ^ i.val :=
      (Fintype.prod_sum (fun (_ : S) (i : Fin (p+1)) => ((1:ℝ) / 2) ^ i.val)).symm
    _ ≤ ∏ _ : S, (2 : ℝ) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
      fun _ _ => half_sum_le _
    _ = _ := by simp

end Mott
