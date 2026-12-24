module

public import Mott.Clamp

/-! # Extending values on retained sites across missing addresses -/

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


structure Terrain (H B : ℕ) (A r : Point → Prop) (w e : Point → ℝ) (C : ℝ) : Prop where
  speed : 16 ≤ B
  width : 32*B < H
  cost : 0 ≤ C
  positive : ∀ x, 0 ≤ e x
  find : ∀ x, Safe H (16*B) A x → ∃ y, Near (B/16) x y ∧ r y
  compare : ∀ x y, Safe H (12*B) A x → Near (B/3) x y → r x → r y →
    ∀ u : ℝ, 0 ≤ u → (∀ z, Near (8*B) x z → r z → e z ≤ u) → (w x - w y)^2 ≤ C*u

def nearby (B : ℕ) (r : Point → Prop) (x : Point) : Point :=
  if r x then x else
    if h : ∃ y, Near (B/16) x y ∧ r y then h.choose else x

def patched (H B : ℕ) (r : Point → Prop) (w : Point → ℝ) (x : Point) :=
  w (nearby B r (inset H (16*B) x))

def fund (B : ℕ) (e : Point → ℝ) (x : Point) := ∑ z ∈ ball (32*B) x, e z

def allowance (B : ℕ) (C : ℝ) : ℝ := (40*B:ℝ)^2 * C

def paid (B : ℕ) (C : ℝ) (e : Point → ℝ) (x : Point) := allowance B C * fund B e x

namespace Terrain
variable (D : Terrain H B A r w e C)
include D


theorem funds (x : Point) : 0 ≤ fund B e x := sum_nonneg fun _ _ => D.positive _

theorem nonneg (x : Point) : 0 ≤ paid B C e x :=
  mul_nonneg (mul_nonneg (sq_nonneg _) D.cost) (D.funds x)

theorem chosen (hx : Safe H (16*B) A x) :
    Near (B/16) x (nearby B r x) ∧ r (nearby B r x) := by
  rw [nearby]
  split
  next h => exact ⟨Near.refl _ _,h⟩
  rw [dite_eq_left (D.find x hx)]
  exact (D.find x hx).choose_spec

theorem link (hx : Safe H (16*B) A x) (hy : Safe H (16*B) A y)
    (hz : Near (18*B) o x) (he : Near 1 x y) :
    |w (nearby B r x) - w (nearby B r y)| ≤ Real.sqrt (C * fund B e o) := by
  obtain ⟨hu,hr⟩ := D.chosen hx
  obtain ⟨hv,ht⟩ := D.chosen hy
  have hb := D.speed
  have hl := D.compare _ _ (hx.shift hu (by omega))
    (((hu.symm.trans he).trans hv).mono (by omega)) hr ht _ (D.funds o)
    (fun u h _ => single_le_sum (f := e) (fun z _ => D.positive z)
      (mem_ball.mpr (((hz.trans hu).trans h).mono (by omega))))
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hl)

theorem patch_step (hx : Near (18*B) o x) (hy : Near (18*B) o y)
    (h : ∀ z, Between x y z → Safe H (16*B) A z) :
    |w (nearby B r x) - w (nearby B r y)| ≤ Real.sqrt (paid B C e o) := by
  have hb := D.speed
  have ht := (hx.symm.trans hy).steps (w ∘ nearby B r) (Real.sqrt (C * fund B e o))
    fun u v hu hv => D.link (h _ hu) (h _ hv) (hu.near hx hy)
  rw [paid,allowance,mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  push_cast; linarith

end Terrain
end BoxGrid
end Mott
