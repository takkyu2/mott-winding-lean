module

public import Winding.OrderedPair
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Collect all possible waiting times around an ordered pair -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}

variable {A : Matrix S S ℝ}

theorem concatenate {d : ℕ} {a₀ b₀ : ℝ} (ha : ∀ x y, 0 ≤ A x y)
    (h₁ : a₀ ≤ (A^c) x v) (h₂ : b₀ ≤ (A^d) v y) (hb : 0 ≤ b₀) :
    a₀*b₀ ≤ (A^(c+d)) x y := by
  rw [pow_add,Matrix.mul_apply]
  exact (mul_le_mul h₁ h₂ hb (entries_pow_nonneg ha _ _ _)).trans
    (single_le_sum (fun i _ => mul_nonneg (entries_pow_nonneg ha _ x i)
      (entries_pow_nonneg ha _ i y)) (mem_univ v))

theorem wait_jump (ha : ∀ x y, 0 ≤ A x y) (hn : x ≠ y)
    (hx : Real.exp (-t) ≤ A x x) (hy : Real.exp (-t) ≤ A y y)
    (hz : Real.exp (-t)*(t*r) ≤ A x y) (hr : 0 ≤ r)
    (hc : 1 ≤ c*t) (hd : c*t ≤ 2) :
    Real.exp (-2)*r ≤ (A^c) x y := by
  have he (b : ℝ) (hb : Real.exp (-t) ≤ b) : 1 ≤ Real.exp t * b := by
    rw [Real.exp_neg] at hb
    simpa using mul_le_mul_of_nonneg_left hb (Real.exp_pos t).le
  have hl := Steps.one_hop (A := Real.exp t • A)
    (fun a b => mul_nonneg (Real.exp_pos _).le (ha a b)) (he _ hx) (he _ hy) hn c
  rw [smul_pow,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    ← Real.exp_nat_mul] at hl
  apply le_of_mul_le_mul_left _ (Real.exp_pos (c*t))
  refine le_trans ?_ hl
  calc
    _ = Real.exp (c*t + -2)*r := by rw [← mul_assoc,← Real.exp_add]
    _ ≤ 1*r := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) hr
    _ ≤ (c*t)*r := mul_le_mul_of_nonneg_right hc hr
    _ = c*(Real.exp t * (Real.exp (-t)*(t*r))) := by
      rw [← mul_assoc (Real.exp t),← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,mul_assoc]
    _ ≤ _ := by gcongr

theorem unit_exchange {π : Perm S} (hp : Inside R π) (hx : x ∈ R) (hy : y ∈ R) (hn : x ≠ y)
    (hb : ∀ x y, 0 ≤ B x y) (hd : ∀ x, B x x = 0) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (h₁ : r ≤ B x y) (h₂ : r ≤ B y x)
    (hc : 1 ≤ c*t) (hu : c*t ≤ 2) (h : ℝ) :
    Real.exp (-4)*r^2 ≤ (K R h t B ^ (2*c)) π (swap x y * π : Perm S) := by
  have ha := K_nonneg hb ht R h
  have hf := inside_spike hp hx hy
  have hg : Inside R (swap x y * π : Perm S) := (inside_swap hx hy).comp hp
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hw : Real.exp (-t) ≤ K R h t B (spike π x y) (spike π x y) := by
    rw [rest hf hd,onsite_spike π hx hy hn,mul_one]
  have hi : (π : S → S) ≠ spike π x y := by
    intro he'
    exact hn (by simpa [spike] using congrFun he' (π.symm x))
  have hj : spike π x y ≠ ⇑(swap x y * π : Perm S) := by
    intro he'
    exact hn.symm (by simpa [spike,hn.symm] using congrFun he' (π.symm y))
  rw [show Real.exp (-4)*r^2 = Real.exp (-2)*r*(Real.exp (-2)*r) by
    rw [mul_mul_mul_comm,← Real.exp_add,sq]; norm_num,two_mul]
  refine concatenate ha (wait_jump ha hi (by rwa [perm_rest hp hd]) hw ?_ hr hc hu)
    (wait_jump ha hj hw (by rwa [perm_rest hg hd]) ?_ hr hc hu) (by positivity)
  · rw [K_first hp hx hy hn hd]
    exact (mul_le_of_le_one_left (by positivity) he).trans (mul_le_mul_of_nonneg_left h₁ ht)
  rw [K_second hp hx hy hn hd]
  gcongr

end Mott.Wind.Exchange
