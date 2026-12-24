module

public import Winding.DetectFair

/-! # Keeping the same physical film in the mean resistance cost and the winding event -/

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

def spoolCost (B : Book τ L K n m p d) (i : Axis) (a : Fin p) (ξ : ℝ) :=
  (spool B.slots B.z).eval fun π => sampleCost B (B.straight π) i a ξ

theorem spool_compare (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J)
    (hk : 0 < K₀) (hv : 0 < v₀) (hv' : v₀ ≤ 1)
    (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (i : Axis) (a : Fin p) :
    Detect.comparison (ξ/3) (powerScale ℓ) K₀ v₀
      (goodFraction B α ℓ i a J ξ) (spoolCost B i a (ξ/3))
      ((spool B.slots B.z).eval (successAt B i (ξ/3) v₀)) := by
  rw [← B.align_law,goodFraction,spoolCost]
  simp only [← Weighted.positive_eval (spool B.slots B.z)]
  refine Detect.comparison_avg _ (by rw [Weighted.positive_total,spool_total]) _ _ _ ?_
  intro π hπ
  have ha := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  let D : Signal B := ⟨B.straight π,fun _ => false,i,a,ha⟩
  refine D.fair_compare (α := α) hc (by positivity : 0 < ξ/3) hj hk hv hv' ?_
  rintro c ⟨⟨_,h⟩,he⟩
  exact ⟨h,(show 6*(ξ/3)*(p:ℝ) = 2*ξ*p by ring).trans_le he.le⟩

def meshCost (cal : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
    (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (i : Axis) (a : Fin p) (ξ : ℝ) :=
  (P.histories K).eval fun z =>
    if hz : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 then
      spoolCost (registerFilm cal hk hL hp hz) i a ξ
    else 0

theorem mesh_compare (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J)
    (hk : 0 < K₀) (hv : 0 < v₀) (hv' : v₀ ≤ 1)
    (cal : Calendar τ m d) (α : Stamp N M ≃ τ)
    (hk' : 2 ≤ K) (hL : 3 ≤ L) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r₀) (hw : 0 ≤ w₀) (i : Axis) (a : Fin (L^3)) :
    Detect.comparison (ξ/3) (powerScale ℓ) K₀ v₀
      (meshFraction α cal hk' hL hp P ℓ i a J ξ) (meshCost cal hk' hL hp P i a (ξ/3))
      (meshHit L K (ξ/3) (v₀*Real.sqrt L) hp n m h₀ hr hw i) := by
  rw [meshHit,actual,Weighted.joint_eval,meshFraction,meshCost]
  refine Detect.comparison_avg _ (P.histories_total hp) _ _ _ ?_
  intro z hz
  have he : canonW (L^3) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [dite_eq_left he,dite_eq_left he,Weighted.positive_eval]
  exact spool_compare hc hξ hj hk hv hv' (registerFilm cal hk' hL hp he) α i a

end Mott.Wind
