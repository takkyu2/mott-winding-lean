module

public import Winding.FockEmbed

/-! # Counting the sets that can see one nonempty configuration -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {i j : κ}

variable {β : Type} (b : Finset β) (m : β → ℝ) (s : β → Finset κ) {R : ℝ}

theorem excess_cost (x : Toss κ) (a : β) :
    flag (excess (s a) x ≤ 0) * (∑ j, flag (x j)) ≤
      2 * ∑ j, flag (j ∈ s a) * flag (x j) := by
  have he : (∑ j, flag (j ∈ s a) * flag (x j)) = ∑ j ∈ s a, flag (x j) := by
    conv_rhs => arg 1; rw [show s a = univ.filter (· ∈ s a) by ext; simp]
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ s a <;> simp [flag,hi]
  rw [he]
  by_cases hx : excess (s a) x ≤ 0
  · rw [flag_one hx,one_mul]
    rw [excess_eq] at hx
    linarith only [hx]
  rw [flag_zero hx,zero_mul]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => flag_nonneg _)

theorem excess_overlap (hm : ∀ a ∈ b, 0 ≤ m a)
    (hr : ∀ j, ∑ a ∈ b, m a * flag (j ∈ s a) ≤ R)
    {x : Toss κ} (hx : x ≠ zeroBits κ) :
    ∑ a ∈ b, m a * flag (excess (s a) x ≤ 0) ≤ 2 * R := by
  have ht : 0 < ∑ j, flag (x j) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have he : x i = true := by simpa [zeroBits] using hi
    refine sum_pos' (fun _ _ => flag_nonneg _) ⟨i,mem_univ _,?_⟩
    rw [flag_one he]
    norm_num
  apply le_of_mul_le_mul_right _ ht
  rw [sum_mul]
  simp only [mul_assoc]
  refine (sum_le_sum (s := b) fun a ha => mul_le_mul_of_nonneg_left (excess_cost s x a) (hm a ha)).trans ?_
  simp only [mul_left_comm (m _) 2,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (hr j) (flag_nonneg _)

end Mott.Wind.Fock
