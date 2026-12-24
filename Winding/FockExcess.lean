module

public import Winding.FockWeight

/-! # Counting occupied sites inside and outside a set of observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {i j : κ}

def excess (S : Finset κ) (x : Toss κ) :=
  ∑ i, (if i ∈ S then (-1:ℝ) else 1) * flag (x i)

theorem excess_eq (S : Finset κ) (x : Toss κ) :
    excess S x = (∑ i, flag (x i)) - 2 * ∑ i ∈ S, flag (x i) := by
  rw [show S = univ.filter (· ∈ S) by ext; simp]
  rw [sum_filter,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]; ring

theorem excess_turn (S : Finset κ) (x : Toss κ) (i : κ) :
    excess S (turn i x) - excess S x =
    (if i ∈ S then -1 else 1) * (1 - 2 * flag (x i)) := by
  rw [excess,excess,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · rw [show turn i x i = !x i by simp [turn]]
    by_cases hi : i ∈ S <;> cases x i <;> norm_num [flag,hi]
  exact fun j _ h => by rw [show turn i x j = x j from Function.update_of_ne h _ _,sub_self]

theorem excess_step (S : Finset κ) (x : Toss κ) (i : κ) :
    excess S x ≤ excess S (turn i x) + 1 := by
  have he := excess_turn S x i
  by_cases hi : i ∈ S <;> cases hx : x i <;> simp [hi,hx,flag] at he <;> linarith

theorem excess_next {S : Finset κ} (hi : i ∉ S) (x : Toss κ) :
    excess (insert i S) x = excess S (turn i x) - 1 := by
  have he := excess_turn S x i
  rw [ite_eq_right hi,one_mul,excess_eq S x] at he
  rw [excess_eq (insert i S),sum_insert hi]
  linarith

theorem excess_le {S : Finset κ} (hi : i ∉ S) (x : Toss κ) :
    excess (insert i S) x ≤ excess S x := by
  rw [excess_eq,excess_eq,sum_insert hi]
  linarith [flag_nonneg (x i)]

theorem excess_vac (S : Finset κ) : excess S (zeroBits κ) = 0 := by
  simp [excess,zeroBits,flag]

end Mott.Wind.Fock
