module

public import Winding.FockOverlap

/-! # A dimension-free inequality for vectors supported above half incidence -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {i j : κ}

variable {β : Type} {b : Finset β} {m : β → ℝ} {s : β → Finset κ} {R : ℝ}

theorem band_inner {X Y : State κ} {S : Finset κ} (h : Band S 0 Y) (h0 : Y (zeroBits κ) = 0) :
    2 * ip X Y - ip Y Y ≤
      ∑ x, flag (x ≠ zeroBits κ) * flag (excess S x ≤ 0) * (X x)^2 := by
  simp only [ip,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x = zeroBits κ
  · simp [hx,h0,flag]
  by_cases hc : excess S x ≤ 0
  · rw [flag_one hx,flag_one hc]
    linarith only [sq_nonneg (X x-Y x)]
  rw [flag_zero hc,h x (not_le.mp hc)]
  simp

theorem vector_bessel (hm : ∀ a ∈ b, 0 ≤ m a) (hR : 0 ≤ R)
    (hr : ∀ j, ∑ a ∈ b, m a * flag (j ∈ s a) ≤ R)
    (X : State κ) (Y : β → State κ) (hy : ∀ a ∈ b, Band (s a) 0 (Y a))
    (h0 : ∀ a ∈ b, Y a (zeroBits κ) = 0) :
    ∑ a ∈ b, m a * (2 * ip X (Y a) - ip (Y a) (Y a)) ≤ 2 * R * ip X X := by
  refine (sum_le_sum (s := b) fun a ha => mul_le_mul_of_nonneg_left
    (band_inner (X := X) (hy a ha) (h0 a ha)) (hm a ha)).trans ?_
  simp only [ip,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x = zeroBits κ
  · simp only [flag_zero (show ¬ x ≠ zeroBits κ from not_not.mpr hx),zero_mul,mul_zero,sum_const_zero]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  simp only [flag_one hx,one_mul,← mul_assoc,← sum_mul,← sq]
  exact mul_le_mul_of_nonneg_right (excess_overlap b m s hm hr hx) (sq_nonneg _)

end Mott.Wind.Fock
