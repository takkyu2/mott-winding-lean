module

public import Mott.TraceBound

/-! # Comparing many marked values with the same family of absorbing boxes -/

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


structure Anchored (b d : ℕ) (s : ℝ) (o : Point) (G : ℕ → Point → Prop)
    (f : Point → ℝ) (m : ℝ) : Prop where
  exists_zeros : ∃ A : Finset Point, Sparse b d s 1 A id ∧
    (∀ z ∈ A, Inside b d o G z ∧ f z = 0) ∧ m ≤ 2*A.card

namespace Landscape
variable (H : Landscape b d s G f e) {M : ℝ}
include H

theorem anchor_level (h : Anchored b d s o G f M) :
    M * (levels b G f d o)^2 ≤ 2 * price b s * expense b e d o := by
  obtain ⟨A,hs,ha,hc⟩ := h.exists_zeros
  have ht := H.trace hs zero_le_one (fun i hi => (ha i hi).1)
  have he (i : Point) (hi : i ∈ A) :
      (f (id i) - levels b G f d o)^2 = (levels b G f d o)^2 := by
    simp [(ha i hi).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one] at ht
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left ht zero_le_two

theorem anchored (h : Sparse b d s K U a) (hK : 0 ≤ K)
    (ha : ∀ i ∈ U, Inside b d o G (a i))
    (hz : Anchored b d s o G f M) (hu : (U.card:ℝ) ≤ K*M) :
    ∑ i ∈ U, f (a i)^2 ≤ 6 * price b s * K * expense b e d o := by
  let v := levels b G f d o
  have hs (w : ℝ) : w^2 ≤ 2*(w-v)^2+2*v^2 := by linarith [sq_nonneg (w-2*v)]
  refine (sum_le_sum (s := U) (fun i _ => hs (f (a i)))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have ht := H.trace h hK ha
  have hm := H.anchor_level hz
  have he := mul_le_mul_of_nonneg_right hu (sq_nonneg v)
  unfold v at *
  linarith only [ht,mul_le_mul_of_nonneg_left hm hK,he]

theorem samples (h : Sparse b d s K U a) (hK : 0 ≤ K)
    (ha : ∀ i ∈ U, Inside b d o G (a i))
    (hz : Anchored b d s o G f M) (hu : (U.card:ℝ) ≤ K*M)
    {w : E → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hw : ∀ i ∈ U, (w i - f (a i))^2 ≤ P*e (a i)) :
    ∑ i ∈ U, w i ^ 2 ≤ (2*P + 12 * price b s) * K * expense b e d o := by
  have ht := h.energy H.pos (fun i hi => (ha i hi).1) H.positive (Nat.zero_le _)
  simp only [pow_zero,one_mul,parent_one,expense_zero] at ht
  have hs (i) (hi : i ∈ U) : w i ^ 2 ≤ 2*P*e (a i)+2*f (a i)^2 := by
    linarith only [hw i hi,sq_nonneg (w i-2*f (a i))]
  refine (sum_le_sum hs).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ht hP,H.anchored h hK ha hz hu]

end Landscape

end BoxGrid
end Mott
