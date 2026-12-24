module

public import Winding.LevelCapture

/-! # A bounded test giving a positive normalized response without an upper bound on energy -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {T : Finset α} {p : α} {c : Toss ι} (h : ι → ℝ) (q : α → ℝ)


theorem levels_variation (hb : D.Built) (hc : loop (D.run c) p = T) (hL : 0 < L) (n : ℕ) :
    twins D T p (fun B => ∑ k ∈ range n,
      norm2 (field (level L k) (voltageGap D q p (T \ B)) -
        field (level L k) (voltageGap D q p T))) ≤
    (32 / (L + norm2 (voltageGap D q p T))) *
      (2 * (chance D T p * exposure D p T (rooted D q p T))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (voltage_variation D q hb hc)
    (div_nonneg (by norm_num) (add_nonneg hL.le (norm2_pos _))))
  rw [← twins_mul]
  exact twins_mono D fun _ _ => fields_diff hL _ _ _

theorem response_energy (hb : D.Built) (hc : loop (D.run c) p = univ)
    (hL : 0 < L) (hK : 0 < K) (hH : halfNorm D h univ = H) (hp : 0 < H)
    (hk : ∀ x y, signed D univ h x ≠ 0 → signed D univ h y ≠ 0 →
       resistance D univ p x y ≤ K)
    (hv : 0 < v) (hv' : v ≤ 1) (hx : x^2 ≤ v^2*L)
    (hn : width L (12*K*H) ≤ level L n) :
    (chance D univ p * H / 2) / price L (12*K*H) H -
        (chance D univ p * H)/(L+H) * (6*v) ≤
      twins D univ p (fun B => signal L H x (flow D univ h B) (n+1)) := by
  have hR : 0 ≤ 12*K*H := by positivity
  have he := capped_energy D h hb hc hk hK (hH.symm ▸ hp)
  rw [hH] at he
  have hi : twins D univ p (fun B => flow D univ h B ^ 2) = chance D univ p * H :=
    (isometry D hb hc h).trans (congrArg (_ * ·) hH)
  have hs := twins_mono D (e := p) (T := univ)
    (F := fun B => (price L (12*K*H) H)⁻¹ * cappedSquare (12*K*H) (flow D univ h B) +
      (-(6*v)/(L+H)) * flow D univ h B ^ 2)
    (G := fun B => signal L H x (flow D univ h B) (n+1)) (by
      intro a _
      refine le_trans (le_of_eq ?_) (signal_gain hL hp.le hR hv hv' hx hn _)
      ring)
  rw [twins_add,twins_mul,twins_mul,hi] at hs
  have hP := price_pos hL hR hp.le
  refine le_trans ?_ hs
  refine le_trans (sub_le_sub_right (div_le_div_of_nonneg_right he hP.le) _) ?_
  exact le_of_eq (by ring)

end Mott.Wind.Level
