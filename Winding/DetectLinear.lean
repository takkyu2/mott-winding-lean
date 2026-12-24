module

public import Winding.DetectLoss

/-! # A probability inequality affine in the two mean costs and the opportunity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

variable {G R : ℝ}

def premium (δ a K w v : ℝ) := 2*δ*v*returnRate a K w
def overhead (δ J M : ℝ) := 28*δ + 4 + δ * costBound δ J M
def charge (δ a K w v : ℝ) := 2 + 2*δ*(v*returnRate a K w + 10)

theorem premium_pos (hδ : 0 < δ) (ha : 0 < a) (hK : 0 < K) (hw : 0 < w)
    (hv : 0 < v) : 0 < premium δ a K w v :=
  mul_pos (by positivity) (rate_pos ha hK hw)

theorem charge_pos (hδ : 0 < δ) (ha : 0 < a) (hK : 0 < K) (hw : 0 < w)
    (hv : 0 < v) : 0 < charge δ a K w v := by
  have := rate_pos ha hK hw
  unfold charge
  positivity

theorem fine_eq (a K w : ℝ) (hv : 0 < v) : v * fine a K w v = v * returnRate a K w + 10 := by
  rw [fine,mul_add,mul_div_cancel₀ _ hv.ne']

theorem linearise (hv : 0 < v)
    (he : δ * (2*v * (returnRate a K w * G - 14*v - fine a K w v * R)) ≤
      δ * (v^2 * costBound δ J M) + 2 * R + 4*v^2) :
    premium δ a K w v * G ≤ v^2 * overhead δ J M + charge δ a K w v * R := by
  unfold premium overhead charge
  linarith only [he,congrArg (fun x => 2*δ*x*R) (fine_eq a K w hv)]

theorem linear_bound (hb : D.Built) (hs : Screen D p ρ δ χ)
    (hL : 0 < L) (ha : 0 < a) (hK : 0 < K) (hw : 0 < w)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hv : 0 < v) (hv' : v ≤ 1) :
    premium δ a K w v * (opportunity D q ρ χ p a w L - (1+a)/K * spread D q χ p L) ≤
      v^2 * overhead δ (motion D χ p) (spread D q χ p L) +
        charge δ a K w v * probability D q ρ δ v L := by
  refine le_trans ?_ (linearise hv (squeeze D q hb hs hL ha hK hw hρ hδ hv hv'))
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (opportunity_le D q hs hL ha hK w))
    (premium_pos hδ ha hK hw hv).le

end Mott.Wind.Detect
