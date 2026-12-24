module

public import Winding.CertQuality

/-! # Local coefficients that read the true voltage on any closed support -/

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


variable {U U' Z Z' : Finset (Port p n m)} {e e' : Samples ℓ}
  {A₁ A₂ : Finset (Samples ℓ)}

def decoder (α : Stamp N M ≃ τ) (ℓ : Layout H) (s t : Site L)
    (U Z : Finset (Port p n m)) : B.Mark → ℝ :=
  if h : D.bridge α ℓ s t U Z then (D.bridge_rep h).choose else 0

def coeff (α : Stamp N M ≃ τ) (ℓ : Layout H) (s t : Site L)
    (U : Finset (Port p n m)) :=
  D.decoder α ℓ s t (D.record α ℓ s U) (D.record α ℓ t U)

def voltage (α : Stamp N M ≃ τ) (ℓ : Layout H) (ω : Test B) (s : Site L) :=
  D.readingAt ℓ s (D.delegate α ℓ s (D.record α ℓ s (D.repin ω).wire)) ω

theorem coeff_box (α : Stamp N M ≃ τ) (ℓ : Layout H) (s t : Site L) (U : Finset (Port p n m)) :
    Cert.Box (D.links α H ℓ.B s ∪ D.links α H ℓ.B t) (fixedPrice ℓ) (D.coeff α ℓ s t U) := by
  unfold coeff decoder
  split
  next h => exact (D.bridge_rep h).choose_spec.1
  exact Cert.Box.zero _ _

theorem reads (α : Stamp N M ≃ τ) (ℓ : Layout H) (ω : Test B) :
    Road.Reads (D.quality α ℓ) (D.coeff α ℓ) (D.repin ω).wire D.axis (D.currents ω)
      (D.voltage α ℓ ω) := by
  intro x h s hs t ht
  have hx : D.Permit α ℓ (D.repin ω).wire x := by
    by_contra he
    exact h (ite_eq_right he)
  have hb := hx s hs t ht
  have he := (D.bridge_rep hb).choose_spec.2 ω
    (show D.keeps (D.record α ℓ s (D.repin ω).wire ∪ D.record α ℓ t (D.repin ω).wire) ω from
      union_subset inter_subset_left inter_subset_left)
  rw [coeff,decoder,dite_eq_left hb,← he,increment,voltage,voltage,offsetAt]
  ring

omit [NeZero L] in
theorem links_repin (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) (ω : Test B) :
    (D.repin ω).links α H ℓ.B s = D.links α H ℓ.B s := rfl

theorem quality_repin (α : Stamp N M ≃ τ) (ℓ : Layout H) (ω : Test B) :
    (D.repin ω).quality α ℓ = D.quality α ℓ := rfl

end Signal
end Mott.Wind
