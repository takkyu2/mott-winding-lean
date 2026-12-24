module

public import Winding.Letter

/-! # A bound uniform in the requested sequence of hops at fixed volume -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {r B β U t a d s C K b q : ℝ}

theorem stay_upper (hu : 0 < U) (x : Named L) : |stay U x| ≤ offset L U := by
  have hh : 0 ≤ potential (occupation x) := by
    refine sum_nonneg (fun i _ => div_nonneg ?_ (by norm_num))
    rcases Nat.eq_zero_or_pos (number (occupation x) i) with h|h
    · simp [h]
    have h' : (1:ℝ) ≤ number (occupation x) i := by exact_mod_cast h
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h')
  rw [abs_of_nonneg (stay_nonneg hu.le _),stay]
  exact sub_le_self _ (mul_nonneg hu.le hh)

theorem factor_upper (ht : 0 ≤ t) (x : Named L) (e : Hop L) : |factor t x e| ≤ t := by
  unfold factor
  split
  · exact (abs_of_nonneg ht).le
  simpa only [abs_zero] using ht

theorem coeff_bound (hu : 0 < U) (ht : 0 ≤ t) (x : Named L) (v : List (Hop L))
    (n : ℕ) : |coeff U t x v n| ≤ (offset L U+t)^n := by
  have hh : 0 ≤ offset L U := by unfold offset; positivity
  induction n generalizing v x with
  | zero => rw [coeff_zero]; split <;> norm_num
  | succ n ih =>
    have hstay := mul_le_mul (stay_upper hu x) (ih x v) (abs_nonneg _) hh
    rw [← abs_mul] at hstay
    rw [pow_succ',add_mul]
    cases v with
    | nil =>
      rw [coeff_empty]
      exact le_add_of_le_of_nonneg hstay (by positivity)
    | cons e v =>
      rw [coeff_step hu]
      refine (abs_add_le _ _).trans (add_le_add hstay ?_)
      rw [abs_mul]
      exact mul_le_mul (factor_upper ht x e) (ih _ _) (abs_nonneg _) ht

end Mott.Wind.Time
