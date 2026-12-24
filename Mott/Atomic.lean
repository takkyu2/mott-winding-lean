module

public import Mott.Cubic
public import Mott.OccupationCount

/-! # Charge relative to the unit state. The chemical potential is 1/2 + h. -/

@[expose] public section
noncomputable section

open Finset
namespace Mott

def atom (h : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) ^ 2 / ((2 : ℕ) : ℝ) - h * ((n : ℝ) - 1)

@[simp] theorem atom_one (h : ℝ) : atom h 1 = 0 := by simp [atom]

theorem atom_lower (h : ℝ) (hh : |h| ≤ 3 / 8) (n : ℕ) :
    |(n : ℝ) - 1| / 8 ≤ atom h n := by
  have h₁ := (abs_le.mp hh).1
  have h₂ := (abs_le.mp hh).2
  unfold atom
  rcases n with _ | _ | n
  · norm_num; linarith
  · norm_num
  · push_cast
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      0 ≤ (n : ℝ) + 1 + 1 - 1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_le_mul_of_nonneg_right h₂
      (Nat.cast_nonneg (α := ℝ) n)]

variable {S : Type} [Fintype S] {p : ℕ}

def diagonalEnergy (h : ℝ) (u : Occ S p) : ℝ := ∑ x, atom h (number u x)

theorem diagonalEnergy_eq (h : ℝ) (u : Occ S p) :
    diagonalEnergy h u = potential u - (1 / 2 + h) * ((p : ℝ) - Fintype.card S) := by
  have eq (n : ℕ) : atom h n =
      (n : ℝ) * (n - (1 : ℝ)) / 2 - (1 / 2 + h) * (n - (1 : ℝ)) := by
    unfold atom; ring
  unfold diagonalEnergy potential
  simp only [eq, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, number_sum, sum_const,
    card_univ, nsmul_eq_mul, mul_one]

theorem diagonalEnergy_unit_filling {L : ℕ} (h : ℝ) (u : States L) :
    diagonalEnergy h u = potential u := by simp [diagonalEnergy_eq]

theorem diagonalEnergy_lower (h : ℝ) (hh : |h| ≤ 3 / 8) (u : Occ S p) :
    ((p : ℝ) - Fintype.card S) / 8 ≤ diagonalEnergy h u := by
  have e : ∑ a, ((number u a : ℝ) - 1) / 8 = ((p : ℝ) - Fintype.card S) / 8 := by
    rw [← sum_div, sum_sub_distrib, ← Nat.cast_sum, number_sum]
    simp
  rw [← e]
  exact sum_le_sum fun a _ => le_trans (div_le_div_of_nonneg_right (le_abs_self _)
    (by norm_num)) (atom_lower h hh _)

end Mott
