module

public import Mott.Columns

/-! # Reaching an intact coordinate plane from any remaining vertex -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid
variable {b : ℕ} {i j : Axis} {x y z : Site b} {A : Finset (Site b)}

variable {f g h r : Site b → ℝ} {B : Finset (Site b)}

variable {d : ℝ}

theorem short_column (i : Axis) (x : Site b) (hd : 0 ≤ d) (hh : ∀ x, h x ≤ d) :
    column h i x ≤ b*d := by
  refine (sum_le_sum (s := line i x) (fun y _ => hh y)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast line_size i x) hd

namespace Paved
variable (H : Paved A f h)
include H

theorem planes (hd : 0 ≤ d) (hh : ∀ x, h x ≤ d)
    (hz : ∀ (y : Site b) i, y i = z i → y ∈ A)
    (hx : x i = z i) (S : Finset Axis) (hs : ∀ j ∉ S, x j = z j) :
    |f x - f z| ≤ S.card * (2*b*d) := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have he : x = z := funext fun j => hs j (notMem_empty _)
    simp [he]
  | @insert j S hj ih =>
    let v := Function.update x j (z j)
    have hi : v i = z i := by by_cases he : i = j <;> simp [v,he,hx]
    have hv (l) (hl : l ∉ S) : v l = z l := by
      by_cases he : l = j
      · simp [v,he]
      rw [show v l = x l by simp [v,he]]
      exact hs _ (by simp [he,hl])
    have hl : |f x - f v| ≤ 2 * b * d := by
      by_cases he : i = j
      · subst j
        have h₁ : v = x := by dsimp [v]; rw [← hx,Function.update_eq_self]
        rw [h₁,sub_self,abs_zero]; positivity
      have h₁ : line j x ⊆ A := fun y hy => hz _ i (((mem_line.mp hy) _ he).symm.trans hx)
      refine (H.straight (on_update _ _ _) h₁).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (short_column _ _ hd hh) zero_le_two
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ (f v) _).trans (add_le_add hl (ih hi hv))

theorem center_dist (hd : 0 ≤ d) (hh : ∀ x, h x ≤ d)
    (hz : ∀ (y : Site b) i, y i = z i → y ∈ A)
    (ha : Aᶜ.card ≤ 2) (hx : x ∈ A) :
    |f x - f z| ≤ 8*b*d := by
  obtain ⟨i,hi⟩ := open_axis ha hx
  let v := Function.update x i (z i)
  have he := H.planes hd hh hz (show v i = z i by simp [v]) univ
    (fun j hj => (hj (mem_univ _)).elim)
  rw [card_univ,Fintype.card_fin,Nat.cast_ofNat] at he
  refine (abs_sub_le _ (f v) _).trans ?_
  refine (add_le_add ((H.straight (on_update x i (z i)) hi).trans
    (mul_le_mul_of_nonneg_left (short_column _ _ hd hh) zero_le_two)) he).trans_eq ?_
  ring

theorem diameter (hd : 0 ≤ d) (hh : ∀ x, h x ≤ d)
    (hb : 3 ≤ b) (ha : Aᶜ.card ≤ 2) (hx : x ∈ A) (hy : y ∈ A) :
    |f x - f y| ≤ 16*b*d := by
  obtain ⟨z,hz⟩ := center hb ha
  have he := H.center_dist hd hh hz ha hy
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ (f z) _).trans
    ((add_le_add (H.center_dist hd hh hz ha hx) he).trans_eq (by ring))

end Paved

structure Filled (A : Finset (Site b)) (f h : Site b → ℝ) : Prop extends Paved A f h where
  few : Aᶜ.card ≤ 2
  fill : ∀ x, ∃ y ∈ A, f x = f y

theorem Filled.diameter (H : Filled A f h) (hd : 0 ≤ d) (hh : ∀ x, h x ≤ d)
    (hb : 3 ≤ b) (x y : Site b) : |f x - f y| ≤ 16*b*d := by
  obtain ⟨u,hu,h₁⟩ := H.fill x
  obtain ⟨v,hv,h₂⟩ := H.fill y
  rw [h₁,h₂]; exact H.toPaved.diameter hd hh hb H.few hu hv

end BoxGrid
end Mott
