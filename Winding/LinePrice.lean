module

public import Winding.LineTerrain

/-! # Localized expenditure and transmission to the fine lattice -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Atlas Shell
variable {H R V a k b : ℕ} {ℓ : Layout H} {x y z p X : Point}
  {A E : Point → Prop} {f e : Point → ℝ} {σ C w : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point} {w₀ : β → ℝ} {Z : Finset Point}

def fuel (J : Finset β) (a₀ : β → Point) (w₀ : β → ℝ) (R : ℕ) (X : Point) :=
  ∑ j ∈ J, flag (Near R X (a₀ j)) * w₀ j ^ 2

def pile (J : Finset β) (a₀ : β → Point) (w₀ : β → ℝ) (H : ℕ) (x : Point) :=
  fuel J a₀ w₀ 64 (parent H x)

def markup (ℓ : Layout H) (C : ℝ) := 2 * (C^2 + expenseFactor ℓ.B (lineCost ℓ.B ℓ.a ^ 2))

def priceAt (ℓ : Layout H) (C : ℝ) (J : Finset β) (a₀ : β → Point) (w₀ : β → ℝ) (x : Point) :=
  markup ℓ C * fuel J a₀ w₀ 65 (parent H x)

theorem fuel_pos (J : Finset β) (a₀ : β → Point) (w₀ : β → ℝ) (R : ℕ) (X : Point) :
    0 ≤ fuel J a₀ w₀ R X :=
  sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (sq_nonneg _)

theorem fuel_ge {i : β} (hi : i ∈ J) (h : Near R X (a₀ i)) (w₀ : β → ℝ) :
    w₀ i ^ 2 ≤ fuel J a₀ w₀ R X := by
  unfold fuel
  refine le_trans ?_ (single_le_sum (fun _ _ => mul_nonneg (flag_nonneg _) (sq_nonneg _)) hi)
  rw [flag_one h,one_mul]

theorem fuel_step (h : Near 1 X y) (J : Finset β) (a₀ : β → Point) (w₀ : β → ℝ) :
    fuel J a₀ w₀ 64 y ≤ fuel J a₀ w₀ 65 X := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hh : Near 64 y (a₀ j)
  · rw [flag_one hh,flag_one (h.trans hh)]
  rw [flag_zero hh]
  exact flag_nonneg _

theorem markup_pos (ℓ : Layout H) (C : ℝ) : 0 ≤ markup ℓ C :=
  mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (expenseFactor_nonneg _ (sq_nonneg _)))

theorem priceAt_pos (ℓ : Layout H) (C : ℝ) (J : Finset β) (a₀ : β → Point) (w₀ : β → ℝ)
    (x : Point) : 0 ≤ priceAt ℓ C J a₀ w₀ x :=
  mul_nonneg (markup_pos _ _) (fuel_pos _ _ _ _ _)

theorem cover_paid (ℓ : Layout H) (C : ℝ) (J : Finset β) (a₀ : β → Point)
    (w₀ : β → ℝ) (x : Point) :
    2*((C^2 * pile J a₀ w₀ H x) + paid ℓ.B (lineCost ℓ.B ℓ.a ^ 2) (pile J a₀ w₀ H) x)
      ≤ priceAt ℓ C J a₀ w₀ x := by
  have hh (y : Point) (hy : y ∈ ball (32*ℓ.B) x) :
      pile J a₀ w₀ H y ≤ fuel J a₀ w₀ 65 (parent H x) :=
    fuel_step (close_box ℓ.width (mem_ball.mp hy) ℓ.gap.le) J a₀ w₀
  rw [priceAt,markup,mul_assoc,add_mul,expenseFactor,mul_assoc (BoxGrid.allowance _ _),paid]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (fuel_step (.refl _ _) _ _ _) (sq_nonneg _)) ?_) zero_le_two
  refine mul_le_mul_of_nonneg_left ((sum_le_sum hh).trans ?_) (by unfold BoxGrid.allowance; positivity)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ball_card _ _) (fuel_pos _ _ _ _ _)

theorem priced {r : Point → Prop} (h : Terrain H ℓ.B (ℓ.jointTree A E 0) r f
    (pile J a₀ w₀ H) (lineCost ℓ.B ℓ.a ^ 2)) (C : ℝ) :
    Landscape ℓ.b (ℓ.h+ℓ.d) ℓ.σ (summit ℓ A E ℓ.h)
      (patched H ℓ.B r f) (priceAt ℓ C J a₀ w₀) := by
  have h₀ := h.land ℓ.side ℓ.scale (ℓ.layer A E)
  refine ⟨h₀.regime,h₀.layers,priceAt_pos _ _ _ _ _,?_⟩
  have hp (x) := le_trans (b :=
      2*((C^2 * pile J a₀ w₀ H x) + paid ℓ.B (lineCost ℓ.B ℓ.a ^ 2) (pile J a₀ w₀ H) x))
      (by linarith only [h₀.positive x,mul_nonneg (sq_nonneg C) (h.positive x)] :
        paid ℓ.B (lineCost ℓ.B ℓ.a ^ 2) (pile J a₀ w₀ H) x ≤ _) (cover_paid ℓ C J a₀ w₀ x)
  exact fun _ _ _ hx hy ha => (h₀.near hx hy ha).trans
    (add_le_add (Real.sqrt_le_sqrt (hp _)) (Real.sqrt_le_sqrt (hp _)))

end Mott.Wind.Lines
