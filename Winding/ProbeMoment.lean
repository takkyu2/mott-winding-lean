module

public import Winding.ProbeBudget
public import Winding.ProbePairing

/-! # Variational lower bound on the winding of long cycles alone -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}


variable {b : ι → ℝ} {K : ℝ} (d : α → ℝ) (z : ℝ)

def longSelf (δ : ℝ) (ρ d : α → ℝ) (f : Perm α) :=
  ∑ A ∈ loops f, if δ < netCharge ρ A then netCharge d A ^ 2 else 0

theorem long_point (hδ : 0 < δ) (hR : Distant R ρ δ)
    (a : Toss ι) :
    2*z*testing D (spend δ ρ) R (fraction δ ρ) (netCharge d) a -
      z^2*secondTest D (spend δ ρ) R (fraction δ ρ) a ≤ longSelf δ ρ d (D.run a) := by
  unfold testing secondTest longSelf
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun A ha => ?_
  split
  · linarith only [sq_nonneg (netCharge d A -
      z * score D (spend δ ρ) R (fraction δ ρ) a A)]
  next h =>
    rw [short_zero D R hδ hR a ha (le_of_not_gt h)]
    simp

/-- A trial field may be chosen separately on every support. The result concerns
the actual charge of cycles that themselves carry enough section mass. -/
theorem probe_moment (hD : D.Built) (hb : Budget R b) (ha : Addition D R K) (hk : 0 ≤ K)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hR : Distant R ρ δ) :
    2*z*(fair ι).law.eval (fun a => pairing D R ρ d (D.run a)) -
      z^2*expense δ K (∑ j, b j) ≤
      (fair ι).law.eval (fun a => longSelf δ ρ d (D.run a)) := by
  have he := (fair ι).law.eval_mono (fun a _ => long_point D R d z hδ hR a)
  rw [Weighted.eval_sub,Weighted.eval_mul,Weighted.eval_mul,
    probe_dual D _ R _ ρ d hD (spend_skew δ ρ) (spend_match δ ρ)] at he
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (affordable D R hD hb ha hk hρ hδ) (sq_nonneg z)) _) he

end Mott.Wind.Probe
