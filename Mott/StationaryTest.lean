module

public import Mott.Sway

/-! # A small drift of the test observable averaged over all disjoint operations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι Γ : Type} {P : Weighted Ω} {x : Ω → Γ} {f : ι → Γ → Γ}
  {a b : ι → Ω → ℝ} {W : ι → Γ → ℝ} {i j : ι} {H K : ℝ}

variable [Fintype ι] {r : ℕ}


namespace Weighted
variable (P : Weighted Ω)

theorem cauchy (v w : Ω → ℝ) :
    (P.eval (fun u => v u * w u))^2 ≤
      P.eval (fun u => (v u)^2) * P.eval (fun u => (w u)^2) :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun u hu => mul_nonneg (P.nonneg u hu) (sq_nonneg _))
    (fun u hu => mul_nonneg (P.nonneg u hu) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))

theorem square_mean (hp : P.total = 1) (v : Ω → ℝ) :
    (P.eval v)^2 ≤ P.eval (fun u => (v u)^2) := by
  simpa only [mul_one,one_pow,P.const_eval hp] using P.cauchy v (fun _ => 1)

theorem abs_eval (v : Ω → ℝ) : |P.eval v| ≤ P.eval (fun u => |v u|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun u hu => by rw [abs_mul,abs_of_nonneg (P.nonneg u hu)]

end Weighted

namespace Operations

theorem drift {N : Γ → ℝ} {T δ : ℝ}
    (h : Operations P x f a b H) (hw : Sway f W K r)
    (hp : P.total = 1) (hN : ∀ z, |N z| ≤ T) (hd : 0 ≤ δ)
    (hc : T^2 * cost H K r ≤ δ^2 * Fintype.card ι) :
    |P.eval (fun u => ∑ i, a i u * W i (x u) * (N (f i (x u)) - N (x u)))| ≤
      δ * Fintype.card ι := by
  let Y := fun u => ∑ i, signal x f a b W i u
  have ht : P.eval (fun u => (N (x u))^2) ≤ T^2 := by
    apply P.eval_upper hp
    intro u _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hN _) 2
  have he : P.eval (fun u => ∑ i, a i u * W i (x u) * (N (f i (x u)) - N (x u))) =
      P.eval (fun u => N (x u) * Y u) := by
    simp only [Y,mul_sum,P.eval_sum,h.paired]
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  refine (P.cauchy (fun u => N (x u)) Y).trans ((mul_le_mul ht (h.variance hw hp)
    (P.eval_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)).trans ?_)
  rw [mul_left_comm (T^2),sq (Fintype.card ι:ℝ),← mul_assoc (δ^2),mul_comm _ (Fintype.card ι:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

end Operations
end Mott
