module

public import Winding.CertSpool

/-! # Optimizing the trial amplitude and cancelling the shift of the physical chemical potential -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}


end Signal
open Signal Recorder
variable {g₀ u₀ z₀ : ℕ} {J θ ξ γ : ℝ}
  {r₀ h₀ w₀ : ℝ} {π : Reel p n m}

def macroYield (ℓ : Layout H) (ξ γ : ℝ) := 6*(ξ/3) * Road.areaCoeff ℓ.b * (γ/2)

def macroGain (ℓ : Layout H) (ξ γ J : ℝ) := macroYield ℓ ξ γ ^ 2 / expense ℓ (ξ/3) J

theorem macroYield_pos (ℓ : Layout H) (hξ : 0 < ξ) (hγ : 0 < γ) :
    0 < macroYield ℓ ξ γ := by
  have := Road.area_pos ℓ.base_pos
  unfold macroYield
  positivity

theorem macroGain_pos (ℓ : Layout H) (hξ : 0 < ξ) (hγ : 0 < γ) (hj : 0 ≤ J) :
    0 < macroGain ℓ ξ γ J := div_pos (pow_pos (macroYield_pos ℓ hξ hγ) _)
      (expense_pos ℓ (by positivity) hj)

omit [NeZero L] in
theorem macroYield_le {p : ℝ} (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hγ : 0 < γ)
    (hp : γ/2 ≤ p) :
    macroYield ℓ ξ γ * (L:ℝ)^2 ≤ Signal.area ℓ (ξ/3) * p := by
  unfold macroYield Signal.area
  have hh := Road.area_lower hc
  have := Road.area_pos ℓ.base_pos
  calc
    _ = 6*(ξ/3) * (Road.areaCoeff ℓ.b * (L:ℝ)^2) * (γ/2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) hp (by positivity)
        (mul_nonneg (by positivity) (le_trans (by positivity) hh))

omit [NeZero L] [NeZero K] in
theorem value_shift {r w : ℝ} (hp : L^3 ≤ K) (n m : ℕ) (h k : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) (ξ : ℝ) :
    meshMean squares (sizeCut (L^3) ξ) L K hp n m h hr hw i =
      meshMean squares (sizeCut (L^3) ξ) L K hp n m k hr hw i := by
  have hs : ∀ z : Film (Site L) K n m,
      canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z =
      canonW (L^3) (cubicRates L r) k (w/((n+1:ℕ):ℝ)) z :=
    canon_shift (site_card L).symm _ _ _ _
  simp only [meshMean,actual_eval]
  simp only [Weighted.eval,Weighted.total,fixedLaw,hs]

theorem macro_mesh (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J) (hγ : 0 < γ)
    (cal : Calendar τ m d) (α : Stamp N M ≃ τ)
    (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r₀) (hw : 0 ≤ w₀) (i : Axis) (a : Fin (L^3))
    (hf : γ/2 ≤ meshFraction α cal hk hL hp P ℓ i a J ξ) :
    macroGain ℓ ξ γ J * L ≤ meshMean squares (sizeCut (L^3) (ξ/3)) L K hp n m 0 hr hw i := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have he := expense_pos ℓ (show 0 < ξ/3 by positivity) hj
  have hx := macroYield_pos ℓ hξ hγ
  let t := macroYield ℓ ξ γ / (expense ℓ (ξ/3) J * L)
  have ht : 0 ≤ t := by unfold t; positivity
  rw [value_shift hp n m 0 h₀]
  refine le_trans ?_ (mesh_gain hc hξ hj ht cal α hk hL hp P hr hw i a)
  rw [mul_assoc (2*t)]
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left
    (macroYield_le hc hξ hγ hf) (by positivity)) le_rfl)
  exact le_of_eq (by unfold macroGain t; field_simp; ring)

end Mott.Wind
