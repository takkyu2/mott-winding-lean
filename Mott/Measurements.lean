module

public import Mott.ChooseCuts

/-! # A finite list of numerical requirements for the cycle lower bound -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ}

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero p]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
namespace Atlas
variable {Y : Weighted (Tip (Site L) p)} {D : ℝ}
variable {t i l J t₁ t₂ : ℕ} {c Z ξ δ η α ρ : ℝ}
variable {dx dt u X U V : ℝ} {W d₁ d₂ : ℕ}

structure Measurements (ℓ : Layout H) (N M p : ℕ) (r D c ε : ℝ) where
  l : ℕ
  j : ℕ
  k : ℕ
  i : ℕ
  m : ℕ
  W : ℕ
  d₁ : ℕ
  d₂ : ℕ
  Z : ℝ
  ξ : ℝ
  δ : ℝ
  η : ℝ
  ρ : ℝ
  α : ℝ
  dx : ℝ
  u : ℝ
  X : ℝ
  U : ℝ
  V : ℝ
  quality : Quality ℓ l j k i m ε D Z ξ δ ρ
  cuts : Cuts ℓ N M p l k W d₁ d₂ c ξ ρ X U V
  funding : Funding (Fintype.card (ℓ.Index l)) p X Z dx U V
  insert : InsertTime (Fintype.card (ℓ.Index l)) p (6*ℓ.sideAt k) (ℓ.sideAt l ^ 3) r u X Z dx
  error : 0 ≤ ξ
  fit : 2*dx + 8*Z^2*ξ ≤ η
  sign : 0 ≤ α
  variation : 12*Z^2*η ≤ α^2
  coarse : η/2 + 16*(ℓ.b^(l-k):ℕ)*α ≤ 1/16

theorem Measurements.finite (z : Measurements ℓ N M p r D c ε)
    (P : MeshLaw p J (cubicRates L r) h dt)
    (B : Panel ℓ N M C S ε D P.law) (hL : 3 ≤ L) (ht : dt ≤ z.u) :
    (gainFraction H M c)^2 ≤ P.law.eval (fun q => pair q.2) + 1 / (p:ℝ) := by
  obtain ⟨t₁,t₂,⟨he⟩,h₁,h₂,hr⟩ := z.cuts.select P.total z.funding z.insert
    P.positive ht P.span z.error z.fit
  exact B.gain P hL z.cuts.positive z.cuts.covers z.quality he z.sign z.variation z.coarse h₁ h₂ hr

end Atlas
end Mott
