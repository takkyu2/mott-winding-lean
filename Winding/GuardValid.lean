module

public import Winding.GuardNet

/-! # Uniform validity for any fixed family of local chart tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots Shell Probe
variable {H L b k m : ℕ} {ℓ : Layout H} {X Y x y : Point} {A E : Point → Prop}
  {U : Finset Point} {C : ℝ} {anchor : Prop}
variable {α : Type} [Fintype α] {K : Point → Finset α} {F : Finset α → Point → Prop}
  {T V : Finset α}
variable {As : Bridge.Index ℓ.b → Point → Prop}
  {Es : Bridge.Index ℓ.b → Finset α → Point → Prop}
  {loc : Bridge.Index ℓ.b → Point} {Ks : Bridge.Index ℓ.b → Point → Finset α}
  {t : Bridge.Index ℓ.b}
  {ρ : α → ℝ} {δ : ℝ} {v : Finset α → ℝ}
variable {P : Prop}

theorem valid
    (hs : ∀ t, localTest (Ks t) (Es t)) (hk : ∀ t X, ((Ks t X).card : ℝ) ≤ C)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hρ : Distribution ρ) :
    Valid ρ δ (cost ℓ.b m C δ) (weight ℓ m P loc Es δ ρ) where
  low := nonneg
  high := Guard.high
  long := by
    intro T h
    by_contra! hn
    apply h
    refine le_antisymm ((upper .mass T).trans ?_) (nonneg _)
    exact (ramp_zero (by positivity : 0 < 3*δ) hn).le
  step := (increasing hs hk hc hδ hρ).steps

end Mott.Wind.Guard
