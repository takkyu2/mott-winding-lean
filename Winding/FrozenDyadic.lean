module

public import Winding.FrozenCauchy

/-! # All dyadic scales after freezing an additional set of switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Coins ι)
  (u w : Toss ι → ℝ) {J K F : Finset ι} {d : ℝ} {x : Toss ι}

open Level
variable {L M H : ℝ} (y z : Toss ι → ℝ)

def error (K : Finset ι) (H L : ℝ) (n : ℕ) (x : Toss ι) :=
  ∑ k ∈ range n, y x ^ 2 *
    (pulse C u (fun b => y b ^ 2) (level L k) K x - amp (level L k) H)^2

theorem error_avg (K : Finset ι) (H L : ℝ) (n : ℕ) (x : Toss ι) :
    C.avg K (error C u y K H L n) x =
      ∑ k ∈ range n, C.avg K (fun b => y b ^ 2) x *
        (rate (level L k) (C.avg K u x) (C.avg K (fun b => y b ^ 2) x) -
          amp (level L k) H)^2 := by
  unfold Coins.avg error
  rw [Weighted.eval_sum _ (range n) (fun k b => (y (mix K x b)) ^ 2 *
    (pulse C u (fun b => y b ^ 2) (level L k) K (mix K x b) - amp (level L k) H)^2)]
  refine sum_congr rfl fun k _ => ?_
  rw [← Weighted.eval_right]
  refine C.law.eval_congr fun b _ => ?_
  rw [← pulse_ignores C u (fun b => y b ^ 2) K (level L k) x _
    (mix_apart K x b)]
  rfl

theorem error_bound (hu : ∀ a, 0 ≤ u a) (hL : 0 < L) (hH : 0 ≤ H) (hM : M ≤ H)
    (hz : C.avg K (fun b => z b ^ 2) x = C.avg K u x * M) (n : ℕ) :
    C.avg K (error C u y K H L n) x ≤ (80/(L+H)) *
      (C.avg K (fun b => (y b - z b)^2) x + C.avg K u x * (H-M)) := by
  have h₁ := C.avg_nonneg K hu x
  have h₂ := C.avg_nonneg K (fun b => sq_nonneg (y b)) x
  have h₃ := C.avg_nonneg K (fun b => sq_nonneg (z b)) x
  have h₄ := C.avg_nonneg K (fun b => sq_nonneg (y b - z b)) x
  have ht := residual_estimate h₂ h₃ h₄
    (hz.le.trans (mul_le_mul_of_nonneg_left hM h₁)) (square_diff C K x y z)
  rw [hz,← mul_sub] at ht
  rw [error_avg]
  exact rates_sum hL h₁ h₂ hH (add_nonneg h₄ (mul_nonneg h₁ (sub_nonneg.mpr hM))) ht n

theorem two_steps (hu : ∀ a, 0 ≤ u a) (hk : K ⊆ J) (hL : 0 < L) (hH : 0 ≤ H)
    (hM : M ≤ H) (hz : ∀ b, C.avg K (fun c => z c ^ 2) b = C.avg K u b * M)
    (n : ℕ) (x : Toss ι) :
    C.avg J (error C u y K H L n) x ≤ (80/(L+H)) *
      (C.avg J (fun b => (y b - z b)^2) x + C.avg J u x * (H-M)) := by
  rw [← nested C hk x (error C u y K H L n)]
  refine (C.avg_mono J (fun a => error_bound C u y z hu hL hH hM (hz a) n) x).trans_eq ?_
  change C.law.eval _ = _
  rw [Weighted.eval_mul,Weighted.eval_add,Weighted.eval_right]
  rw [← nested C hk x (fun b => (y b - z b)^2),← nested C hk x u]
  rfl

end Mott.Wind.Freeze
