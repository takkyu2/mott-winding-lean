module

public import Winding.DetectCompare

/-! # A winding-event estimate on the fair switches of a Bose film -/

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
open Probe Road

namespace Signal

variable (D : Signal B)

theorem fair_compare (hc : Climb ℓ g₀ u₀ z₀ L) (hξ : 0 < ξ) (hj : 0 ≤ J)
    (hk : 0 < K₀) (hv : 0 < v₀) (hv' : v₀ ≤ 1)
    (hp : ∀ c, P₀ c → (D.repin (c,D.root)).clearBand α ℓ J ∧
      6*ξ*p ≤ ((orbit (Mott.turn (B.contacts.replace c D.π)) D.root).card:ℝ)) :
    Detect.comparison ξ (powerScale ℓ) K₀ v₀
      ((fair B.Mark).law.event P₀) (sampleCost B D.π D.axis D.root ξ)
      ((fair B.Mark).law.eval fun c => successAt B D.axis ξ v₀ (B.contacts.replace c D.π)) := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let e : Fin p ↪ Port p n m := sectionAt (0,0)
  let d := filmD B.slots (seam D.axis) B.z
  have hh (c : Toss B.Mark) (he : P₀ c) :
      6 * ξ ≤ netCharge (uniformPin e) (loop (D.net.run c) D.focus) ∧
        (L:ℝ) ≤ powerScale ℓ * Detect.powerAt D.net d D.focus (loop (D.net.run c) D.focus) := by
    refine ⟨?_,D.band_power hc hj c (hp c he).1⟩
    have hx : SectionOf (D.net.run c) (Mott.turn (B.contacts.replace c D.π)) e :=
      B.contacts.at_section c D.π
    change 6 * ξ ≤ netCharge (uniformPin e) (loop (D.net.run c) (e D.root))
    rw [uniform_size,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p),
      section_orbit hx]
    exact (hp c he).2
  refine (Detect.one_cost D.net d (B.contacts.built _) (pin_law e)
    hξ hL (powerScale_pos ℓ) hk hv hv' P₀ hh).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (Detect.charge_pos hξ (powerScale_pos ℓ) hk (by positivity) hv).le)
  refine (Detect.hit_le D.net d e ξ v₀ L).trans_eq ?_
  rw [Weighted.event_flag]
  refine Weighted.eval_congr _ fun c _ => ?_
  rw [successAt,← B.contacts.circuit_run]
  rfl

end Signal

end Mott.Wind
