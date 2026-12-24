module

public import Winding.DetectQuantile

/-! # Winding mass at bounded mean resistance on each film -/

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
open Signal Recorder
variable {r₀ h₀ w₀ : ℝ} {π : Reel p n m}

variable {P₀' M₀ b₀ : ℝ}

def markedSuccess (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (ℓ : Layout H)
    (i : Axis) (a : Fin p) (J ξ : ℝ) (π : Reel p n m) :=
  (fair B.Mark).law.event fun c =>
    usableBand B α ℓ i a J (B.straight π) c ∧
      2*ξ*p < ((orbit (Mott.turn (B.contacts.replace c (B.straight π))) a).card:ℝ)

def lostFraction (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (ℓ : Layout H)
    (i : Axis) (a : Fin p) (J ξ M₀ : ℝ) :=
  (spool B.slots B.z).eval fun π =>
    Detect.blocked M₀ (markedSuccess B α ℓ i a J ξ π)
      (sampleCost B (B.straight π) i a (ξ/3))

theorem spool_quantile (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J)
    (hv : Detect.quantile (ξ/3) (powerScale ℓ) P₀' M₀ v₀ b₀)
    (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (i : Axis) (a : Fin p) :
    b₀ * (goodFraction B α ℓ i a J ξ - lostFraction B α ℓ i a J ξ M₀ - P₀') ≤
      (spool B.slots B.z).eval (successAt B i (ξ/3) v₀) := by
  rw [← B.align_law,goodFraction,lostFraction]
  simp only [← Weighted.positive_eval (spool B.slots B.z)]
  refine Detect.integrate_hit _ (by rw [Weighted.positive_total,spool_total]) _ _ _ ?_
  intro π hπ
  have ha := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  let D : Signal B := ⟨B.straight π,fun _ => false,i,a,ha⟩
  refine hv.2.2 (markedSuccess B α ℓ i a J ξ π) (sampleCost B (B.straight π) i a (ξ/3))
    _ (((fair B.Mark).law.event_le _).trans_eq (fair _).total)
    (Weighted.eval_nonneg _ fun _ _ => flag_nonneg _) ?_
  intro K₀ hk hv'
  refine D.fair_compare (α := α) hc (by positivity : 0 < ξ/3) hj hk hv.1 hv' ?_
  rintro c ⟨⟨_,h⟩,he⟩
  exact ⟨h,(show 6*(ξ/3)*(p:ℝ) = 2*ξ*p by ring).trans_le he.le⟩

def meshLost (α : Stamp N M ≃ τ) (cal : Calendar τ m d) (hk : 2 ≤ K)
    (hL : 3 ≤ L) (hp : p ≤ K)
    (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (ℓ : Layout H) (i : Axis) (a : Fin p) (J ξ M₀ : ℝ) :=
  (P.histories K).eval fun z =>
    if hz : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 then
      lostFraction (registerFilm cal hk hL hp hz) α ℓ i a J ξ M₀
    else 0

theorem mesh_quantile (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J)
    (hv : Detect.quantile (ξ/3) (powerScale ℓ) P₀' M₀ v₀ b₀)
    (cal : Calendar τ m d) (α : Stamp N M ≃ τ)
    (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r₀) (hw : 0 ≤ w₀) (i : Axis) (a : Fin (L^3)) :
    b₀ * (meshFraction α cal hk hL hp P ℓ i a J ξ -
      meshLost α cal hk hL hp P ℓ i a J ξ M₀ - P₀') ≤
      meshHit L K (ξ/3) (v₀*Real.sqrt L) hp n m h₀ hr hw i := by
  rw [meshHit,actual,Weighted.joint_eval,meshFraction,meshLost]
  refine Detect.integrate_hit _ (P.histories_total hp) _ _ _ ?_
  intro z hz
  have he : canonW (L^3) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [dite_eq_left he,dite_eq_left he,Weighted.positive_eval]
  exact spool_quantile hc hξ hj hv (registerFilm cal hk hL hp he) α i a

end Mott.Wind
