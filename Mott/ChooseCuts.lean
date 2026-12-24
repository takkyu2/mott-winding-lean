module

-- Adapted from mott-cycles-3d-lean: apply the row-boundary shadow bound.

public import Mott.Funding

/-! # Picking the cuts from the same physical law, controlling the band and shadow prices -/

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

structure Cuts (ℓ : Layout H) (N M p l k W d₁ d₂ : ℕ) (c ξ ρ X U V : ℝ) : Prop where
  covers : (p:ℝ) ≤ c * ℓ.space
  positive : 0 < c
  number : 0 < W
  fits₁ : 2^(W+d₁) ≤ p
  fits₂ : 2^(W+d₂) ≤ p
  first : (2:ℝ)^(W+d₁+1) ≤ U
  second : (2:ℝ)^(W+d₂+1) ≤ X
  lower : V ≤ (2:ℝ)^d₂
  band : ℓ.factor l k * c ≤ ξ * W
  shade : (rush ℓ N M 1:ℝ)*c ≤ ρ * 2^d₁

theorem rush_mul (ℓ : Layout H) (N M : ℕ) (ht : 0 < t) :
    rush ℓ N M t ≤ t * rush ℓ N M 1 := by
  unfold rush
  rw [one_mul,← Nat.mul_assoc t ((M+1)+1),Nat.mul_add t (M+1) 1,Nat.mul_one]
  apply Nat.mul_le_mul_right
  omega

namespace Cuts
variable (z : Cuts ℓ N M p l k W d₁ d₂ c ξ ρ X U V)
include z

omit [NeZero p] in
theorem paid (ht : 0 < t) (ht' : t * 2^d₁ ≤ p) :
    rush ℓ N M t / ℓ.space ≤ ρ := by
  have hf : (t:ℝ)*2^d₁ ≤ c*ℓ.space :=
    le_trans (by exact_mod_cast ht' : (t:ℝ)*2^d₁ ≤ (p:ℝ)) z.covers
  rw [div_le_iff₀ ℓ.space_pos]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^d₁)
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rush_mul ℓ N M ht))
    (by positivity)) ?_
  rw [Nat.cast_mul,mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)) ?_
  linarith only [mul_le_mul_of_nonneg_right z.shade ℓ.space_pos.le]

omit [NeZero L] [NeZero p] in
theorem tight (he : W * Y.eval (fun q => boundaryMass t q.2) ≤ p) :
    Tight ℓ Y l k t ξ := by
  rw [Tight,← mul_div_assoc,div_le_iff₀ ℓ.space_pos]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr z.number : 0 < (W:ℝ))
  linarith only [mul_le_mul_of_nonneg_left (he.trans z.covers) (ℓ.factor_nonneg l k),
    mul_le_mul_of_nonneg_right z.band ℓ.space_pos.le]


omit [NeZero L] [NeZero p] in
theorem select {M' : ℕ} (hY : Y.total = 1)
    (hf : Funding n p X Z dx U V)
    (hi : InsertTime n p a M' r u X Z dx)
    (ht : 0 < dt) (hu : dt ≤ u) (hs : 1 ≤ dt*J)
    (ha : 0 ≤ ξ) (he : 2*dx + 8*Z^2*ξ ≤ η) :
    ∃ t₁ t₂, Nonempty (Comparison n p J a M' t₁ t₂ dt r Z ξ dx η) ∧
      Tight ℓ Y l k t₁ ξ ∧ Tight ℓ Y l k t₂ ξ ∧ rush ℓ N M t₁ / ℓ.space ≤ ρ := by
  obtain ⟨t₁,ht₁,hv₁,hw₁,he₁⟩ := threshold Y hY Prod.snd z.number z.fits₁
  obtain ⟨t₂,ht₂,hv₂,hw₂,he₂⟩ := threshold Y hY Prod.snd z.number z.fits₂
  refine ⟨t₁,t₂,hf.compare hi ht hu hs ht₁ ht₂ ?_ ?_ ?_ ha he,
    z.tight he₁,z.tight he₂,z.paid ht₁ hv₁⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left z.first (Nat.cast_nonneg _))
    exact_mod_cast hw₁
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left z.second (Nat.cast_nonneg _))
    exact_mod_cast hw₂
  refine le_trans (mul_le_mul_of_nonneg_left z.lower (Nat.cast_nonneg _)) ?_
  exact_mod_cast hv₂

end Cuts
end Atlas
end Mott
