module

public import Winding.ProbeResistance

/-! # An upper cutoff that retains at least half of the energy of a split -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (h : ι → ℝ)
  {C₀ E : Finset α}

variable {c : Toss ι}

def cappedSquare (R x : ℝ) := if x ^ 2 ≤ R then x ^ 2 else 0

theorem tail_capped {R x : ℝ} :
    R * x ^ 2 ≤ R * cappedSquare R x + x ^ 4 := by
  rw [cappedSquare]
  split
  · exact le_add_of_nonneg_right (by positivity)
  next hg =>
    rw [mul_zero,zero_add,show x^4 = x^2 * x^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hg) (sq_nonneg _)

theorem capped_energy (hb : D.Built) (hc : loop (D.run c) e = univ) {K : ℝ}
    (hk : ∀ x y, signed D univ h x ≠ 0 → signed D univ h y ≠ 0 →
       resistance D univ e x y ≤ K)
    (hp : 0 < K) (hn : 0 < halfNorm D h univ) :
    chance D univ e * halfNorm D h univ / 2 ≤
      twins D univ e (fun B => cappedSquare (12 * K * halfNorm D h univ) (flow D univ h B)) := by
  let R := 12 * K * halfNorm D h univ
  have hr : 0 < R := by unfold R; positivity
  have hi : twins D univ e (fun B => flow D univ h B ^ 2) =
      chance D univ e * halfNorm D h univ := isometry D hb hc _
  have hl := twins_mono D (e := e) (T := univ)
    (F := fun B => R * flow D univ h B ^ 2)
    (G := fun B => R * cappedSquare R (flow D univ h B) + flow D univ h B ^ 4)
    (fun _ _ => tail_capped)
  rw [twins_mul,hi,twins_add,twins_mul] at hl
  apply le_of_mul_le_mul_left _ hr
  dsimp only [R] at hl ⊢
  linarith only [hl,resistance_fourth D h hb hc hk]

end Mott.Wind.Probe
