module

public import Winding.BridgeMass

/-! # Recentring the seam charge at any selected root on the original support -/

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

def supply (D : Signal B) (J : Finset B.Mark) (H : ℕ) (s : Site L) :=
  ∑ j ∈ gates (live D J) D.wire, vicinity H s (B.path j.val).y * currentAt D J j ^ 2

omit [NeZero (3*H)] [Fintype τ] in
theorem supply_nonneg (D : Signal B) (J : Finset B.Mark) (H : ℕ) (s : Site L) :
    0 ≤ supply D J H s :=
  sum_nonneg fun _ _ => mul_nonneg (vicinity_pos _ _ _) (sq_nonneg _)

omit [NeZero (3*H)] [Fintype τ] in
theorem supply_total (D : Signal B) (J : Finset B.Mark) (H : ℕ) :
    ∑ s, supply D J H s ≤ vicinityVolume H * Detect.powerAt (live D J) (seamLoad D) D.focus D.wire := by
  rw [← Detect.power_eq,halfNorm,mul_sum]
  unfold supply
  rw [sum_comm]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (vicinity_size _ _) (sq_nonneg _)

omit [NeZero (3*H)] [Fintype τ] in
theorem supply_controls (hi : j₀ ∈ gates (live D J) D.wire)
    (hs : separation s (B.path j₀.val).y ≤ 16*H) :
    |currentAt D J j₀| ≤ Real.sqrt (supply D J H s) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold supply
  refine le_trans ?_ (single_le_sum (fun _ _ => mul_nonneg (vicinity_pos _ _ _) (sq_nonneg _)) hi)
  rw [vicinity_one hs,one_mul]

omit [NeZero (3*H)] in
theorem supply_meter (ha : (rootedAt D a).wire = D.wire) (hJ : chosen D α H V ⊆ J)
    (s δ : Site L) :
    Meter B D.π D.wire (adjusted (rootedAt D a) J δ) δ (D.links α H V s)
      (Real.sqrt (supply (rootedAt D a) J H s)) := by
  rw [← ha]
  refine (gauge_rule (rootedAt D a) J δ).meter ((covers _ _ _ _ _).trans hJ)
    (Real.sqrt_nonneg _) ?_
  exact fun _ hj hi => supply_controls hj (D.links_near hi)

end Mott.Wind.Grid
