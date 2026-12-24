module

public import Winding.ParallelSlices

/-! # The band event forces linear marked energy

This is a statement about the conditional-current quadratic form, not
a deterministic lower bound for the winding of the marked sample.
-/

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


variable [NeZero (3*H)] {garden : Garden H L}
  {g₀ u₀ z₀ : ℕ} {π : Reel p n m} {coin : Toss B.Mark}

def resistance (ℓ : Layout H) : ℝ :=
  256*(chartCount ℓ.b:ℝ)^2 * (travelCost ℓ.B ℓ.a * vicinityVolume H)

omit [NeZero (3*H)] [NeZero L] [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem resistance_pos (ℓ : Layout H) : 0 < resistance ℓ := by
  have hp := ℓ.base_pos
  have hh : 0 < ℓ.B := by have := ℓ.speed; omega
  have hv := vicinityVolume_pos H
  unfold resistance chartCount travelCost amplification
  positivity

theorem Signal.screened (D : Signal B) (hz : ℓ.zoned L) (ho : Ordered B α)
    (he : belt B garden α D.aligned ℓ D.axis D.root D.c) :
    Passage.screened ℓ D.axis (D.volt ℓ) (D.budget ℓ) := by
  intro j hj
  obtain ⟨w,A,hp⟩ := he j hj
  exact ⟨A,hp.clear,fun _ hx => D.local_edge ho hz hp hx⟩

theorem Signal.linear (D : Signal B) (hc : Climb ℓ g₀ u₀ z₀ L)
    (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (ho : Ordered B α)
    (he : belt B garden α D.aligned ℓ D.axis D.root D.c) :
    (L:ℝ) ≤ resistance ℓ * D.loss := by
  have ht := Passage.linear hc hx (D.screened hz ho he) (D.budget_pos ℓ)
  exact ht.trans ((mul_le_mul_of_nonneg_left (D.budget_sum ℓ) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

theorem band_energy (hc : Climb ℓ g₀ u₀ z₀ L)
    (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (ho : Ordered B α)
    (he : onBand B garden α ℓ i a π coin) :
    (L:ℝ) ≤ resistance ℓ * current B i (rootPort n m a) π coin := by
  obtain ⟨ha,hb⟩ := he
  exact Signal.linear ⟨π,coin,i,a,ha⟩ hc hx hz ho hb

variable {ξ : ℝ}

/-- The size restriction is made before applying the marked identity.
It survives the disintegration into canonical films. -/
theorem band_mean (hc : Climb ℓ g₀ u₀ z₀ L)
    (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (ho : Ordered B α) (hξ : 0 ≤ ξ)
    (garden : Garden H L) (i : Axis) (a : Fin p) :
    (L:ℝ) * bandProb B garden α ℓ i a ξ ≤
      resistance ℓ * (2 * (spool B.slots B.z).eval (fun π =>
        giantFlag ξ (Mott.turn π) * self (filmD B.slots (seam i) B.z) (dial π))) := by
  rw [← B.align_law,bandProb,← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun π _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (giant_circuit B hξ i a (B.straight π))
    (resistance_pos ℓ).le)
  rw [Weighted.event,← Weighted.eval_mul,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun c _ => ?_
  split
  next he =>
    rw [mul_one,ite_eq_left he.2]
    exact band_energy hc hx hz ho he.1
  rw [mul_zero]
  refine mul_nonneg (resistance_pos ℓ).le ?_
  split
  · exact markedEnergy_nonneg _ _ _ _
  exact le_rfl

variable {r₀ h₀ w₀ : ℝ}

theorem mesh_energy (hc : Climb ℓ g₀ u₀ z₀ L) (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L)
    (cal : Calendar τ m d) (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r₀) (hw : 0 ≤ w₀) (hξ : 0 ≤ ξ)
    (garden : Garden H L) (i : Axis) (a : Fin (L^3)) :
    (L:ℝ) * meshBelt garden α cal hk hL hp P ℓ i a ξ ≤
      resistance ℓ * (2 * classMesh L K (giantFlag ξ) hp n m 0 hr hw i) := by
  rw [class_shift _ hp n m 0 h₀,classMesh,actual,Weighted.joint_eval,meshBelt,
    ← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_mul]
  refine (P.histories K).eval_mono fun z hz' => ?_
  have ht : canonW (L^3) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  rw [dite_eq_left ht,Weighted.positive_eval]
  exact band_mean (B := registerFilm cal hk hL hp ht) (α := α) hc hx hz ho hξ garden i a

end Mott.Wind
