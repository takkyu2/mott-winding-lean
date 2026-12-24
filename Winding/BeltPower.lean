module

public import Winding.BeltEdge

/-! # The first-row subcircuit alone has linear winding power, uniformly over the new root -/

@[expose] public section
noncomputable section
open Finset Equiv Filter
namespace Mott.Wind.Grid
set_option synthInstance.maxSize 2048

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal Lines
variable {D D' : Signal B}
variable {T V k₀ a₀ q₀ r₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable {F : Atlas B.Mark p N M H} {A : Point → Prop}
open Probe
variable {J₀ : Finset B.Mark} {j₀ : ↥J} {f₀ : ↥J → ℝ} {x₀ y₀ : Port p n m}
variable {g₀ u₀ z₀ : ℕ}
open Passage
variable {E : Point → Prop} {k₁ m₁ : ℕ} {C₀ D₀ : ℝ}
variable [NeZero (3*H)] {garden : Garden H L}
  {wh : Point → τ → Chime (3*H)}

def factor (ℓ : Layout H) := 1 +
  256*(chartCount ℓ.b:ℝ)^2 * (detourCost ℓ.B ℓ.a^2 * vicinityVolume H)

omit [NeZero (3*H)] in
theorem factor_pos (ℓ : Layout H) : 0 < factor ℓ := by
  have := vicinityVolume_pos H
  unfold factor
  positivity

theorem power (D : Signal B) (ha : (rootedAt D a).wire = D.wire)
    (hJ : chosen D α H ℓ.B ⊆ J)
    (hc : Climb ℓ g₀ u₀ z₀ L) (hx : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (ho : Ordered B α)
    (he : belt B garden α D.aligned ℓ D.axis D.root D.c) :
    (L:ℝ) ≤ factor ℓ * Detect.powerAt (live D J) (seamLoad D) (rootPort n m a) D.wire := by
  have hs : Passage.screened ℓ D.axis (extension D J a (ℓ.B/16)) (expenseAt D J a ℓ) := by
    intro j hj
    obtain ⟨w,A,hp⟩ := he j hj
    exact ⟨A,hp.clear,fun _ hh => edge_control D ha hJ ho hz hp hh⟩
  have ht := Passage.linear hc hx hs (fun _ => mul_nonneg (sq_nonneg _) (supply_nonneg _ _ _ _))
  unfold expenseAt at ht
  rw [← mul_sum] at ht
  have hq := supply_total (rootedAt D a) J H
  rw [ha] at hq
  have hf := Detect.power_nonneg (live D J) (seamLoad D) (rootPort n m a) D.wire
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (by positivity)).trans ?_)
  change 256*(chartCount ℓ.b:ℝ)^2 * (detourCost ℓ.B ℓ.a^2 *
    (vicinityVolume H * Detect.powerAt (live D J) (seamLoad D) (rootPort n m a) D.wire)) ≤ _
  unfold factor
  linarith only [hf]

end Mott.Wind.Grid
