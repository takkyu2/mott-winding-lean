module

public import Mott.Activity

/-! # Every active cell costs a full layer of defect energy or an incident hop -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n : ℕ}
  {h t w : ℝ}

theorem atom_nonneg (hh : |h| ≤ 3 / 8) (j : ℕ) : 0 ≤ atom h j :=
  le_trans (by positivity) (atom_lower _ hh j)

theorem atom_defect (hh : |h| ≤ 3 / 8) {j : ℕ} (hj : j ≠ 1) : 1/8 ≤ atom h j := by
  have he : 1 ≤ |(j:ℝ) - 1| := by
    rcases j with _ | _ | j
    · norm_num
    · contradiction
    · apply le_trans _ (le_abs_self _)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  exact (div_le_div_of_nonneg_right he (by norm_num)).trans (atom_lower _ hh _)

def cost (h t w : ℝ) (z : Draw S K) : ℝ :=
  (∑ a, t * atom h (input z a) / 2) + w / 8 * jumps z

def siteCost (h t w : ℝ) (a : S) (z : Draw S K) : ℝ :=
  t * atom h (input z a) / 2 + w / 16 * contacts a z

theorem cost_eq (h t w : ℝ) (z : Draw S K) : cost h t w z = ∑ a, siteCost h t w a z := by
  simp only [cost, siteCost, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, contacts_sum,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem siteCost_nonneg (hh : |h| ≤ 3 / 8) (ht : 0 ≤ t) (hw : 0 ≤ w) (a : S) (z : Draw S K) :
    0 ≤ siteCost h t w a z := by
  have := atom_nonneg hh (input z a)
  unfold siteCost
  positivity

theorem active_cost [NeZero K] {z : Tape S K n} (hz : Linked z)
    (hh : |h| ≤ 3 / 8) (ht : 0 ≤ t) (hw : w = ((n+1:ℕ):ℝ) * t) {a : S} (ha : a ∈ active z) :
    w / 16 ≤ ∑ i, siteCost h t w a (z i) := by
  have hw' : 0 ≤ w := hw.symm ▸ mul_nonneg (Nat.cast_nonneg _) ht
  rcases active_cases hz ha with hu | hj
  · calc
      _ = ∑ _ : Fin (n+1), t / 16 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hw]; ring
      _ ≤ _ := sum_le_sum fun i _ => by
        unfold siteCost
        apply le_add_of_le_of_nonneg _ (by positivity)
        linarith [mul_le_mul_of_nonneg_left (atom_defect hh (hu i)) ht]
  · have hj' : (1 : ℝ) ≤ ∑ i, (contacts a (z i) : ℝ) := by exact_mod_cast hj
    simp only [siteCost, sum_add_distrib, ← mul_sum]
    refine le_add_of_nonneg_of_le (sum_nonneg fun i _ => ?_) (le_mul_of_one_le_right
      (by positivity) hj')
    exact div_nonneg (mul_nonneg ht (atom_nonneg hh _)) (by norm_num)

theorem layer_cost [NeZero K] {z : Tape S K n} (hz : Linked z)
    (hh : |h| ≤ 3 / 8) (ht : 0 ≤ t) (hw : w = ((n+1:ℕ):ℝ) * t) :
    (active z).card * (w / 16) ≤ ∑ i, cost h t w (z i) := by
  simp_rw [cost_eq]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun a ha => active_cost hz hh ht hw ha).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
    sum_nonneg fun i _ => siteCost_nonneg hh ht (by rw [hw]; positivity) _ _

end Mott
