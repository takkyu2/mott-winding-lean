module

public import Mott.Panel

/-! # The two threshold bands and the reservoir on the same cut law -/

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

def absorberFactor (H M : ℕ) : ℝ := ((↑((M+1)*H^3:ℕ)):ℝ)

theorem absorberFactor_pos (hH : 0 < H) (M : ℕ) : 0 < absorberFactor H M := by
  unfold absorberFactor; positivity

namespace Panel
variable (P : Panel ℓ N M C S ε D Y)
include P

theorem margin (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (v : ℓ.Offset l k) (t : ℕ) :
    (Y.paired (unif (ℓ.Index l))).eval (fun z => z.1.margin t (ℓ.small L l k v z.2)) ≤
      ℓ.factor l k * (Y.eval (fun q => boundaryMass t q.2) / ℓ.space) := by
  rw [Weighted.paired_eval,← Y.eval_div,← Y.eval_mul]
  exact Y.eval_mono fun q _ => P.zone.bands hl hk v t q

theorem meetings_le (hl : ℓ.Density l j) (t : ℕ)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c * ℓ.space) :
    Y.eval (meetings (ℓ.area L l) t) ≤
      (ε^4 + 2*(ℓ.risk 0 D (ε^15) + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3)) +
      c*absorberFactor H M*Y.eval (fun q => largest q.2) := by
  rw [← sub_le_iff_le_add,← Y.eval_mul,← Y.eval_sub]
  refine (P.apply _ (fun A => ε^4 + 2*(ℓ.vacancy A 0 +
    ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3)) ?_).trans ?_
  swap
  · simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.mass]
    have hh := P.fraction 0 (Nat.zero_le _)
    linarith only [hh]
  intro A ι _ _ F u σ h
  rw [Weighted.eval_sub,Weighted.eval_mul]
  have he := h.coarse hl hc hp t
  have hd := P.zone.discarded hl.fits A
  unfold absorberFactor
  linarith only [he,hd]

end Panel

structure Quality (ℓ : Layout H) (l j k i m : ℕ) (ε D Z ξ δ ρ : ℝ) : Prop where
  strata : ℓ.Density l j
  small : k ≤ l
  level : k ≤ ℓ.n
  adjacent : 3 ≤ ℓ.b^(l-k)
  scale : 2*((H:ℝ)^3*2^k) ≤ Z
  rings : Bands ℓ i m
  many : 0 < m
  sign : 0 ≤ δ
  pay : ℓ.cost*2 ≤ m*δ^2
  discard : ε^4 + 2*(ℓ.risk 0 D (ε^15) + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3) ≤ 1/8
  scarce : ℓ.risk 0 D (ε^15) + ε + ρ ≤ 1/32
  poor : ℓ.factor l k * ℓ.risk k D (ε^15) + ((ℓ.b:ℝ)^6*ε)^(2^k) +
    Z * (ℓ.factor l k * ρ) ≤ ξ
  early : δ + ℓ.noise i m (ε^15) + ℓ.bulk i m / (ℓ.sideAt k:ℝ)^3 +
    ℓ.factor l k * (ℓ.fringe i m + ℓ.bulk i m * ℓ.risk i D (ε^15)) +
    ℓ.factor l k * ρ ≤ ξ

def Tight (ℓ : Layout H) (Y : Weighted (Tip (Site L) p)) (l k t : ℕ) (ξ : ℝ) :=
  ℓ.factor l k * (Y.eval (fun q => boundaryMass t q.2) / ℓ.space) ≤ ξ

theorem Panel.checks (P : Panel ℓ N M C S ε D Y)
    (hq : Quality ℓ l j k i m ε D Z ξ δ ρ) (hz : 0 < Z)
    (ht : Tight ℓ Y l k t₁ ξ) (ht' : Tight ℓ Y l k t₂ ξ)
    (hr : rush ℓ N M t₁ / ℓ.space ≤ ρ) :
    Checks (Y.paired (unif (ℓ.Index l))) t₁ t₂ Z ξ (ℓ.small L l k) := by
  have hh := mul_le_mul_of_nonneg_left hr (ℓ.factor_nonneg l k)
  have hl := hq.strata.fits
  refine ⟨fun v => ?_,fun v => (P.margin hl hq.small v t₁).trans ht,
    fun v => (P.margin hl hq.small v t₂).trans ht',fun v w _ => ?_⟩
  · exact (P.poor hl hq.small hq.level hz hq.scale v t₁).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left hh hz.le) _).trans hq.poor)
  exact (P.early hl hq.small hq.rings hq.many hq.sign hq.pay v w t₁).trans
    ((add_le_add_right hh _).trans hq.early)

end Atlas
end Mott
