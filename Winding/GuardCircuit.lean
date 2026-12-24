module

public import Winding.GuardSpread

/-! # An affine estimate suitable for iterated averages, with two fixed costs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open Probe Level Detect
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (q : α → ℝ) {ρ : α → ℝ}
  {v : Finset α → ℝ} {J M Z δ a K w L x b : ℝ}

theorem circuit (hb : D.Built) (hv : Valid ρ δ J v) (hρ : Distribution ρ)
    (hδ : 0 < δ) (hL : 0 < L) (ha : 0 < a) (hK : 0 < K) (hx : 0 < x) (hx' : x ≤ 1)
    (hm : 0 ≤ M)
    (he : ∀ c, v (loop (D.run c) p) ≠ 0 →
      billAt D q p (loop (D.run c) p) ≤ M * powerAt D q p (loop (D.run c) p))
    (E : Toss ι → Prop) (hg : ∀ c, E c → prime D q ρ δ a L p v (loop (D.run c) p)) :
    balance δ a J M K x ((fair ι).law.event E) (Detect.probability D q ρ δ x L) := by
  have hw : 0 < 6*δ := by positivity
  have h := linear_bound D q hb (screen D hv p) hL ha hK hw hρ hδ hx hx'
  have hs := spread_le D q hv hL hm he
  refine le_trans ?_ (h.trans ?_)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub (event_le D q E hg)
      (mul_le_mul_of_nonneg_left hs (by positivity))) (premium_pos hδ ha hK hw hx).le
  exact add_le_add (mul_le_mul_of_nonneg_left
    (overhead_mono hδ (motion_le D hv p) hs) (sq_nonneg _)) le_rfl

end Mott.Wind.Guard
