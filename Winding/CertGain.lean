module

public import Winding.CertPrice

/-! # Long-cycle gain on the physical fair circuit -/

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


variable {g₀ u₀ z₀ : ℕ} {J θ ξ γ : ℝ}
  {P₀ : Toss B.Mark → Prop}
open Probe Road

def expense (ℓ : Layout H) (ξ J : ℝ) := Road.overhead H ξ (localCost ℓ) J

theorem expense_pos (ℓ : Layout H) (hξ : 0 < ξ) (hj : 0 ≤ J) :
    0 < expense ℓ ξ J := overhead_pos ℓ.width hξ (cost_bounds ℓ).1 hj

def area (ℓ : Layout H) (ξ : ℝ) := 6 * ξ * Road.yieldArea ℓ

def Value (i : Axis) (ξ : ℝ) (π : Reel p n m) :=
  Recorder.through Recorder.squares (Recorder.sizeCut p ξ)
    (sectionAt (0,0)) (filmD B.slots (seam i) B.z) (dial π)

def clearBand (α : Stamp N M ≃ τ) (ℓ : Layout H) (J : ℝ) :=
  duty ℓ D.axis (D.quality α ℓ) J D.wire = 1

theorem fair_gain (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J) (ht : 0 ≤ θ)
    (hp : ∀ c, P₀ c → (D.repin (c,D.root)).clearBand α ℓ J ∧
      6*ξ*p ≤ ((orbit (Mott.turn (B.contacts.replace c D.π)) D.root).card:ℝ)) :
    (2*θ*area ℓ ξ)*(fair B.Mark).law.event P₀ - θ^2 * (expense ℓ ξ J * (L:ℝ)^3) ≤
      (fair B.Mark).law.eval (fun c => Value (B := B) D.axis ξ (B.contacts.replace c D.π)) := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := cost_bounds ℓ
  simp only [Value,← B.contacts.circuit_run]
  refine strip_gain (D := D.net) (a := D.root) hc D.axis (D.quality_rates α ℓ h₁)
    h₀ hj (D.quality_le _ _) (D.majorant_upper α ℓ) (D.majorant_nn α ℓ)
    (fun s => (D.row_le α ℓ s).trans h₂) (fun j => (D.column_le α ℓ j).trans h₃)
    (D.coeff_change α ℓ) (B.contacts.built _) (sectionAt (0,0)) (filmD B.slots (seam D.axis) B.z)
    P₀ hξ ht (fun y k => ⟨_,D.reads α ℓ (y,k)⟩) ?_
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := hp y hy
  refine ⟨?_,hy₁⟩
  rw [uniform_size,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p)]
  have hh : SectionOf (D.net.run y) (Mott.turn (B.contacts.replace y D.π)) (sectionAt (0,0)) :=
    B.contacts.at_section y D.π
  rwa [section_orbit hh]

end Signal
end Mott.Wind
