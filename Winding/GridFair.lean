module

public import Winding.GridUnit

/-! # The first marked particle is fixed, the proof samples a second root -/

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
variable {Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H}
  {As Es : Bridge.Index ℓ.b → Point → Prop}
  {t₁ t₂ : Bridge.Index ℓ.b}
variable [NeZero (3*H)]
variable {ξ v₁ K₁ : ℝ} {garden : Garden H L} {c : Toss B.Mark} {b₁ : Toss ↥J}
  {Ts : Bridge.Index ℓ.b → Finset (Port p n m) → Point → Prop}

namespace Prepared
variable (G : Prepared D α ℓ m₁ Fs As J g₀ u₀ z₀)
include G

theorem roots_average :
    6*fraction H ℓ.b * flag (good D garden α ℓ Fs As) ≤
      (unif (Fin p)).eval fun a => scores D α ℓ m₁ Fs As J a D.c := by
  classical
  by_cases h : good D garden α ℓ Fs As
  swap
  · rw [flag_zero h,mul_zero]
    exact Weighted.eval_nonneg _ fun _ _ => flag_nonneg _
  rw [flag_one h,mul_one,unif_eval,Fintype.card_fin,
    le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p)]
  refine (G.counts h).trans ?_
  let S := roots D ℓ m₁ As (fields D α ℓ Fs As)
  have he (a) (ha : a ∈ S) : scores D α ℓ m₁ Fs As J a D.c = 1 :=
    flag_one (G.qualifies_at h ha)
  refine le_trans (b := ∑ a ∈ S, scores D α ℓ m₁ Fs As J a D.c) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => flag_nonneg _))
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]

theorem fair (garden : Garden H L) (hk : 0 < K₁) (hv : 0 < v₁) (hv' : v₁ ≤ 1) :
    rate ℓ M m₁ K₁ v₁
      (6*fraction H ℓ.b * ((Mott.fair B.Mark).law.event fun c =>
        good (D.repin (c,D.root)) garden α ℓ Fs As))
      ((Mott.fair B.Mark).law.eval (hit D (fraction H ℓ.b) v₁)) := by
  refine (G.average hk hv hv').mono hk hv ?_ le_rfl
  rw [Weighted.event_flag,← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun c _ => (G.change (c,D.root)).roots_average

end Prepared

end Mott.Wind.Grid
