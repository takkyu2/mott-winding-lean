module

public import Winding.DetectWork

/-! # The power condition on the event supplied by the strip construction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

variable {g₀ u₀ z₀ : ℕ} {J θ ξ γ K₀ v₀ : ℝ}
  {P₀ : Toss B.Mark → Prop}
open Probe Road

namespace Signal

def powerScale (ℓ : Layout H) := congestion H (localCost ℓ) ^ 2 / areaCoeff ℓ.b ^ 2

theorem powerScale_pos (ℓ : Layout H) : 0 < powerScale ℓ :=
  div_pos (pow_pos (congestion_pos ℓ.width (cost_bounds ℓ).1) _)
    (pow_pos (area_pos ℓ.base_pos) _)

variable (D : Signal B)

theorem band_power (hc : Climb ℓ g₀ u₀ z₀ L) (hj : 0 ≤ J) (c : Toss B.Mark)
    (hp : (D.repin (c,D.root)).clearBand α ℓ J) :
    (L:ℝ) ≤ powerScale ℓ * Detect.powerAt D.net (filmD B.slots (seam D.axis) B.z)
      D.focus (loop (D.net.run c) D.focus) := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := cost_bounds ℓ
  have ha := field_charge hc D.axis (D.quality_rates α ℓ h₁)
    h₀.le hj (D.quality_le _ _) (D.majorant_upper α ℓ) (D.majorant_nn α ℓ)
    (fun s => (D.row_le α ℓ s).trans h₂) (fun j => (D.column_le α ℓ j).trans h₃)
    (D.coeff_change α ℓ)
  refine Detect.area_power D.net _ _ (congestion_pos ℓ.width h₀) ha
    (Nat.cast_pos.mpr (NeZero.pos L)) (area_pos ℓ.base_pos) ?_
  have hh : duty ℓ D.axis (D.quality α ℓ) J (loop (D.net.run c) D.focus) = 1 := hp
  refine le_trans ?_ (energy_work hc hj (D.reads α ℓ (c,D.root))).symm.le
  change _ ≤ duty ℓ D.axis (D.quality α ℓ) J (loop (D.net.run c) D.focus) * _
  rw [hh,one_mul]
  exact area_lower hc

def sampleCost (B : Book τ L K n m p d) (π : Reel p n m) (i : Axis) (a : Fin p) (ξ : ℝ) :=
  Detect.meanExposure (B.contacts.circuit π) (filmD B.slots (seam i) B.z)
    (uniformPin (sectionAt (0,0))) ξ L (sectionAt (0,0) a)

def successAt (B : Book τ L K n m p d) (i : Axis) (ξ v₀ : ℝ) (π : Reel p n m) :=
  flag (Recorder.hit ξ (v₀*Real.sqrt L) (sectionAt (0,0)) (filmD B.slots (seam i) B.z) (dial π))

end Signal

end Mott.Wind
