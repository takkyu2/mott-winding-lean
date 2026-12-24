module

public import Mott.Terrain

/-! # Neighbor and point comparisons with the same budget of local debits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

variable {A : Point → Prop}

variable {r : Point → Prop} {w e : Point → ℝ} {C : ℝ}


def expenseFactor (B : ℕ) (C : ℝ) := allowance B C * ((2*(32*B)+1:ℕ):ℝ)^3

theorem expenseFactor_nonneg (B : ℕ) (hC : 0 ≤ C) : 0 ≤ expenseFactor B C := by
  unfold expenseFactor allowance; positivity

namespace Terrain
variable (D : Terrain H B A r w e C)
include D


theorem room : 2*(16*B) < H := by have := D.width; omega

theorem adjacent (hx : A (parent H x)) (hy : A (parent H y)) (he : Adj i x y) :
    |patched H B r w x - patched H B r w y| ≤
      Real.sqrt (paid B C e x) + Real.sqrt (paid B C e y) := by
  have hb := D.speed
  exact (D.patch_step ((inset_near D.room x).mono (by omega))
    ((he.near.trans (inset_near D.room y)).mono (by omega))
    (fun _ hz => he.shield D.room hx hy hz)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem point (hx : Safe H (32*B) A x) (hr : r x) :
    (w x - patched H B r w x)^2 ≤ paid B C e x := by
  have hi := inset_near D.room x
  have hp := D.patch_step (Near.refl _ x) (hi.mono (by omega)) (fun z hz =>
    hx.shift (hz.near (Near.refl _ _) hi) (by omega))
  have hn : nearby B r x = x := ite_eq_left hr
  rw [hn] at hp
  have hh := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs,Real.sq_sqrt (D.nonneg _)] at hh
  exact hh

theorem same (hx : A (parent H x)) :
    ∃ y, parent H y = parent H x ∧ r y ∧ patched H B r w x = w y := by
  have hs : Safe H (16*B) A (inset H (16*B) x) := by
    intro y hy; rwa [inset_parent D.room hy]
  obtain ⟨h,h'⟩ := D.chosen hs
  exact ⟨_,inset_parent D.room (h.mono (by omega)),h',rfl⟩

theorem budget (X : Finset Point) {D₀ : ℝ} (he : ∀ U : Finset Point, ∑ z ∈ U, e z ≤ D₀) :
    ∑ x ∈ X, paid B C e x ≤ expenseFactor B C * D₀ := by
  let U := X.biUnion (ball (32*B))
  have h₁ (x : Point) (hx : x ∈ X) :
      fund B e x = ∑ z ∈ U, if Near (32*B) z x then e z else 0 := by
    have heq : ball (32*B) x = U.filter (fun z => Near (32*B) z x) := by
      ext z
      rw [mem_filter]
      exact ⟨fun h => ⟨mem_biUnion.mpr ⟨_,hx,h⟩,(mem_ball.mp h).symm⟩,
        fun h => mem_ball.mpr h.2.symm⟩
    rw [fund,heq,sum_filter]
  have h₂ (z : Point) (hz : z ∈ U) :
      (∑ x ∈ X, if Near (32*B) z x then e z else 0) ≤ ((2*(32*B)+1:ℕ):ℝ)^3 * e z := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (D.positive _)
    have h' : X.filter (Near (32*B) z) ⊆ ball (32*B) z :=
      fun _ hh => mem_ball.mpr (mem_filter.mp hh).2
    exact_mod_cast (card_le_card h').trans (ball_card _ _)
  unfold paid expenseFactor
  rw [← mul_sum,sum_congr rfl h₁,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) D.cost)
  refine (sum_le_sum h₂).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (he U) (by positivity)

end Terrain
end BoxGrid
end Mott
