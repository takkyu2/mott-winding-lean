module

public import Mott.Packing

/-! # A uniform squared-error bound for all marks in one interval -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {G : ℕ → Point → Prop} {f e : Point → ℝ} {s : ℝ}

variable {U : Finset E} {a : E → Point} {K : ℝ} {o : Point}


structure Landscape (b d : ℕ) (s : ℝ) (G : ℕ → Point → Prop) (f e : Point → ℝ) : Prop where
  regime : Regime b s
  layers : Layered b d G
  positive : ∀ z, 0 ≤ e z
  near : ∀ {i x y}, G 0 x → G 0 y → Adj i x y →
    |f x - f y| ≤ Real.sqrt (e x) + Real.sqrt (e y)

def price (b : ℕ) (s : ℝ) := (16*b:ℝ)^2 * s^2

theorem price_nonneg (b : ℕ) (s : ℝ) : 0 ≤ price b s := by unfold price; positivity

namespace Landscape
variable (H : Landscape b d s G f e)
include H

theorem pos : 0 < b := lt_of_lt_of_le (by decide) H.regime.wide

theorem at_level (hk : k ≤ d) : Regularity b G f e s k :=
  lift_all H.regime H.layers H.positive H.near hk

theorem weighted_step (h : Sparse b d s K U a)
    (ha : ∀ i ∈ U, Inside b d o G (a i)) (hk : k < d) :
    4^(k+1) * (∑ i ∈ U, (valueAt b G f k (a i) - valueAt b G f (k+1) (a i))^2)
      ≤ price b s * K * expense b e d o := by
  have hl := sum_le_sum (s := U) (fun i hi =>
    step_sq (H.at_level hk.le) H.regime H.layers hk H.positive (ha i hi))
  rw [← mul_sum,← mul_sum] at hl
  have ht := h.energy H.pos (fun i hi => (ha i hi).1) H.positive hk
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos H.regime.positive k) 2)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  rw [mul_left_comm (4^(k+1):ℝ)]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_
  rw [price,pow_succ s]; ring

theorem weighted (h : Sparse b d s K U a) (hK : 0 ≤ K)
    (ha : ∀ i ∈ U, Inside b d o G (a i)) (hk : k ≤ d) :
    4^k * (∑ i ∈ U, (valueAt b G f k (a i) - levels b G f d o)^2) ≤
      price b s * K * expense b e d o := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have hz (i) (hi : i ∈ U) : (valueAt b G f d (a i) - levels b G f d o)^2 = 0 := by
      rw [valueAt,(mem_tiles (pow_pos H.pos d)).mp (ha i hi).1,sub_self]; ring
    rw [sum_eq_zero hz,mul_zero]
    exact mul_nonneg (mul_nonneg (price_nonneg _ _) hK) (expense_nonneg H.positive _ _ _)
  | of_succ k hk ih =>
    have ht := H.weighted_step h ha hk
    have hh (u v z : ℝ) : (u-z)^2 ≤ 2*(u-v)^2+2*(v-z)^2 := by
      linarith [sq_nonneg (u+z-2*v)]
    have hl := sum_le_sum (s := U) (fun i _ => hh (valueAt b G f k (a i))
      (valueAt b G f (k+1) (a i)) (levels b G f d o))
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hl
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (4:ℝ)^k)).trans ?_
    rw [pow_succ] at ih ht
    linarith only [ih,ht]

theorem trace (h : Sparse b d s K U a) (hK : 0 ≤ K)
    (ha : ∀ i ∈ U, Inside b d o G (a i)) :
    ∑ i ∈ U, (f (a i) - levels b G f d o)^2 ≤ price b s * K * expense b e d o := by
  simpa only [pow_zero,one_mul,valueAt,levels,parent_one] using H.weighted h hK ha (Nat.zero_le d)

theorem one_point (ha : Inside b d o G x) (hs : 2 ≤ s) :
    (f x - levels b G f d o)^2 ≤ price b s * expense b e d o := by
  have h : Sparse b d s 1 ({()} : Finset Unit) (fun _ => x) := by
    intro k hk y
    have hh : ((({()} : Finset Unit).filter fun _ => parent (b^k) x = y).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_filter_le _ _).trans_eq (card_singleton ())
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4:ℝ)^k)).trans ?_
    rw [mul_one,← pow_mul,mul_comm k,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  simpa using H.trace h zero_le_one (fun _ _ => ha)

end Landscape
end BoxGrid
end Mott
