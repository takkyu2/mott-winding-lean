module

public import Mott.ParcelSway

/-! # Finite uniform sampling and bounds for nested averages -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι V : Type}

def unif (V : Type) [Fintype V] : Weighted V where
  dom := univ
  w _ := (Fintype.card V : ℝ)⁻¹
  nonneg _ _ := by positivity

theorem unif_eval [Fintype V] (f : V → ℝ) :
    (unif V).eval f = (∑ i, f i) / Fintype.card V := by
  simp only [Weighted.eval,unif,← mul_sum,div_eq_inv_mul]

theorem unif_total (V : Type) [Fintype V] [Nonempty V] : (unif V).total = 1 := by
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [Weighted.total,unif,sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel₀ hp.ne']

theorem unif_sum [Fintype V] (f : V → ℝ) :
    Fintype.card V * (unif V).eval f = ∑ i, f i := by
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr _ =>
    have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [unif_eval,mul_div_cancel₀ _ hp.ne']

theorem unif_equiv [Fintype V] [Fintype U] (e : U ≃ V) (f : V → ℝ) :
    (unif U).eval (fun i => f (e i)) = (unif V).eval f := by
  rw [unif_eval,unif_eval,Equiv.sum_comp e f,Fintype.card_congr e]

theorem unif_prod [Fintype V] [Fintype U] (f : U × V → ℝ) :
    (unif (U × V)).eval f = (unif U).eval (fun i => (unif V).eval fun j => f (i,j)) := by
  simp only [unif_eval,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    ← sum_div,div_div,mul_comm (Fintype.card V:ℝ)]

namespace Weighted
variable (P : Weighted Ω) {a b : ℝ}

def paired (Q : Weighted V) : Weighted (Ω × V) := P.joint fun _ => Q

theorem paired_eval (Q : Weighted V) (f : Ω × V → ℝ) :
    (P.paired Q).eval f = P.eval (fun z => Q.eval fun i => f (z,i)) :=
  P.joint_eval _ _

theorem paired_total {Q : Weighted V} (hp : P.total = 1) (hq : Q.total = 1) :
    (P.paired Q).total = 1 := (P.joint_total (fun _ _ => hq)).trans hp

theorem eval_div (a : ℝ) (f : Ω → ℝ) :
    P.eval (fun z => f z / a) = P.eval f / a := by simp only [div_eq_mul_inv,P.eval_right]

theorem abs_upper (hp : P.total = 1) {f : Ω → ℝ} (h : ∀ z ∈ P.dom, |f z| ≤ a) :
    |P.eval f| ≤ a := (P.abs_eval f).trans (P.eval_upper hp h)

theorem eval_close {f g l : Ω → ℝ} (hl : P.eval l ≤ b)
    (he : ∀ z ∈ P.dom, |f z - g z| ≤ l z) : |P.eval f - P.eval g| ≤ b := by
  rw [← P.eval_sub]
  exact (P.abs_eval _).trans ((P.eval_mono he).trans hl)

theorem eval_cs (hp : P.total = 1) {f g : Ω → ℝ}
    (h : P.eval (fun z => (f z - g z)^2) ≤ a^2) (ha : 0 ≤ a) :
    |P.eval f - P.eval g| ≤ a := by
  rw [← P.eval_sub]
  refine le_of_sq_le_sq ?_ ha
  rw [sq_abs]; exact (P.square_mean hp _).trans h

end Weighted
end Mott
