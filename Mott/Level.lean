module

public import Mott.Weighted

/-! # Comparing integer levels by a local move
The outgoing mass X at charge k couples to the incoming mass Y at charge k+1.
Only O(volume) second moments and a positive density of moves are needed. -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Weighted
variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y : Ω → ℝ} {b v a : ℝ}

def Step (Q : Ω → ℤ) (X Y : Ω → ℝ) (b : ℝ) (u z : Ω) : Prop :=
  Q u + 1 = Q z ∧ |X u - X z| ≤ b ∧ |Y u - Y z| ≤ b

structure Slides (P : Weighted Ω) (Q : Ω → ℤ) (X Y : Ω → ℝ) (b : ℝ) : Prop where
  left : ∀ u ∈ P.dom, 0 ≤ X u
  right : ∀ u ∈ P.dom, 0 ≤ Y u
  compare : ∀ f g : Ω → ℝ,
    (∀ u ∈ P.dom, ∀ z ∈ P.dom, Step Q X Y b u z → f u ≤ g z) →
    P.eval (fun u => X u * f u) ≤ P.eval (fun z => Y z * g z)

theorem Slides.reverse (h : P.Slides Q X Y b) (f g : Ω → ℝ)
    (he : ∀ u ∈ P.dom, ∀ z ∈ P.dom, Step Q X Y b u z → g z ≤ f u) :
    P.eval (fun z => Y z * g z) ≤ P.eval (fun u => X u * f u) := by
  have hc := h.compare (fun u => -f u) (fun z => -g z)
    (fun u hu z hz hs => neg_le_neg (he u hu z hz hs))
  simpa only [mul_neg,eval_neg,neg_le_neg_iff] using hc

theorem Slides.balance (h : P.Slides Q X Y b) (f : ℤ → ℝ) :
    P.eval (fun u => X u * f (Q u + 1)) = P.eval (fun u => Y u * f (Q u)) := by
  apply le_antisymm
  · exact h.compare _ _ fun u _ z _ e => by rw [e.1]
  · exact h.reverse _ _ fun u _ z _ e => by rw [e.1]

def scatter (Q : Ω → ℤ) (X Y : Ω → ℝ) (a : ℝ) (u : Ω) :=
  (Q u : ℝ)^2 + (X u - a)^2 + (Y u - a)^2

structure Regular (P : Weighted Ω) (Q : Ω → ℤ) (X Y : Ω → ℝ) (b v a : ℝ) : Prop
    extends Slides P Q X Y b where
  bound : 1 ≤ b
  scale : 0 < v
  many : v ^ 2 ≤ b * a
  moment : P.eval (scatter Q X Y a) ≤ b * v ^ 2 * P.total

theorem level_algebra (i k : ℤ) (x y a v : ℝ) :
    v * (a * flag (i = k)) ≤
      2 * (v ^ 2 + ((i : ℝ)^2 + (x-a)^2 + (y-a)^2)) +
        v * (x * flag (k < i + 1) - y * flag (k < i)) := by
  rcases lt_trichotomy i k with h|rfl|h
  · rw [flag_zero h.ne,flag_zero (show ¬ k < i + 1 by omega),flag_zero (not_lt.mpr h.le)]
    nlinarith [sq_nonneg (x-a),sq_nonneg (y-a),sq_nonneg (i:ℝ)]
  · rw [flag_one rfl,flag_zero (lt_irrefl _),flag_one (show i < i + 1 by omega)]
    nlinarith [sq_nonneg (x-a+v),sq_nonneg (y-a),sq_nonneg (i:ℝ),sq_nonneg (x-a)]
  · rw [flag_zero h.ne',flag_one (show k < i + 1 by omega),flag_one h]
    nlinarith [sq_nonneg (x-a+v),sq_nonneg (y-a-v),sq_nonneg (i:ℝ),
      sq_nonneg (x-a),sq_nonneg (y-a)]

def spread (b : ℝ) := 2 * b * (1+b)

theorem Regular.upper (h : P.Regular Q X Y b v a) (k : ℤ) :
    v * P.level Q k ≤ spread b * P.total := by
  have hv := h.scale
  have hb : 0 < b := zero_lt_one.trans_le h.bound
  have hh : v * (a * P.level Q k) ≤ 2 * (v^2 * P.total + P.eval (scatter Q X Y a)) := by
    have he := P.eval_mono (f := fun u => v * (a * flag (Q u = k)))
      (g := fun u => 2 * (v^2 + scatter Q X Y a u) +
      v * (X u * flag (k < Q u + 1) - Y u * flag (k < Q u)))
      (fun u _ => level_algebra (Q u) k (X u) (Y u) a v)
    rw [eval_mul,eval_mul,eval_add,eval_mul,eval_add,eval_const,eval_mul,eval_sub,
      h.toSlides.balance (fun i => flag (k < i)),sub_self,mul_zero,add_zero] at he
    exact he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  calc
    _ ≤ b * (v * (a * P.level Q k)) := by
      convert mul_le_mul_of_nonneg_right h.many (mul_nonneg hv.le (P.level_nonneg Q k)) using 1
      ring
    _ ≤ b * (2 * (v^2 * P.total + b * v ^ 2 * P.total)) :=
      mul_le_mul_of_nonneg_left (hh.trans (by gcongr; exact h.moment)) hb.le
    _ = _ := by unfold spread; ring

end Mott.Weighted
