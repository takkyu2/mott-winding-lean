module

public import Winding.CertGain
public import Winding.BeltLaw

/-! # Disintegration of the comparison over canonical films -/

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

def usableBand (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (ℓ : Layout H)
    (i : Axis) (a : Fin p) (J : ℝ) (π : Reel p n m) (c : Toss B.Mark) :=
  ∃ ha : B.Aligned π, (Signal.mk π c i a ha).clearBand α ℓ J

def goodFraction (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (ℓ : Layout H)
    (i : Axis) (a : Fin p) (J ξ : ℝ) :=
  (spool B.slots B.z).eval fun π => (fair B.Mark).law.event fun c =>
    usableBand B α ℓ i a J (B.straight π) c ∧
      2*ξ*p < ((orbit (Mott.turn (B.contacts.replace c (B.straight π))) a).card:ℝ)

theorem spool_gain (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J) (ht : 0 ≤ θ)
    (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (i : Axis) (a : Fin p) :
    2*θ*Signal.area ℓ (ξ/3) * goodFraction B α ℓ i a J ξ -
      θ^2 * (expense ℓ (ξ/3) J * (L:ℝ)^3) ≤
    (spool B.slots B.z).eval (Signal.Value (B := B) i (ξ/3)) := by
  rw [← B.align_law,goodFraction,← Weighted.eval_mul,
    ← Weighted.const_eval _ (spool_total B.slots B.z) (θ^2 * _),← Weighted.eval_sub]
  conv_lhs => rw [← Weighted.positive_eval]
  conv_rhs => rw [← Weighted.positive_eval]
  refine Weighted.eval_mono _ fun π hπ => ?_
  have ha := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  let D : Signal B := ⟨B.straight π,fun _ => false,i,a,ha⟩
  refine D.fair_gain (α := α) hc (by positivity : 0 < ξ/3) hj ht ?_
  rintro c ⟨⟨_,h⟩,he⟩
  exact ⟨h,(show 6*(ξ/3)*(p:ℝ) = 2*ξ*p by ring).trans_le he.le⟩

def meshFraction (α : Stamp N M ≃ τ) (cal : Calendar τ m d) (hk : 2 ≤ K)
    (hL : 3 ≤ L) (hp : p ≤ K)
    (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (ℓ : Layout H) (i : Axis) (a : Fin p) (J ξ : ℝ) :=
  (P.histories K).eval fun z =>
    if hz : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 then
      goodFraction (registerFilm cal hk hL hp hz) α ℓ i a J ξ
    else 0

theorem mesh_gain (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J) (ht : 0 ≤ θ)
    (cal : Calendar τ m d) (α : Stamp N M ≃ τ)
    (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r₀) (hw : 0 ≤ w₀) (i : Axis) (a : Fin (L^3)) :
    2*θ*Signal.area ℓ (ξ/3) * meshFraction α cal hk hL hp P ℓ i a J ξ -
      θ^2 * (expense ℓ (ξ/3) J * (L:ℝ)^3) ≤
      meshMean squares (sizeCut (L^3) (ξ/3)) L K hp n m h₀ hr hw i := by
  rw [meshMean,actual,Weighted.joint_eval,meshFraction,← Weighted.eval_mul,
    ← Weighted.const_eval _ (P.histories_total hp) (θ^2 * _),← Weighted.eval_sub]
  refine (P.histories K).eval_mono fun z hz => ?_
  have he : canonW (L^3) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [dite_eq_left he,Weighted.positive_eval]
  exact spool_gain hc hξ hj ht (registerFilm cal hk hL hp he) α i a

end Mott.Wind
