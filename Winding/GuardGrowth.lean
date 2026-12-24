module

public import Winding.GuardJoin

/-! # Unit weight on the successful event and a uniform bound on the changes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots Shell Probe
variable {H L b k m : ℕ} {ℓ : Layout H} {X Y x y : Point} {A E : Point → Prop}
  {U : Finset Point} {C : ℝ} {anchor : Prop}
variable {α : Type} [Fintype α] {K : Point → Finset α} {F : Finset α → Point → Prop}
  {T V : Finset α}
variable {As : Bridge.Index ℓ.b → Point → Prop}
  {Es : Bridge.Index ℓ.b → Finset α → Point → Prop}
  {loc : Bridge.Index ℓ.b → Point} {Ks : Bridge.Index ℓ.b → Point → Finset α}
  {t : Bridge.Index ℓ.b}
  {ρ : α → ℝ} {δ : ℝ} {v : Finset α → ℝ}
variable {P : Prop}

omit [Fintype α] in
theorem unit (hδ : 0 < δ) (hp : P) (ht : 6*δ ≤ netCharge ρ T)
    (hf : ∀ t, full ℓ m (loc t) (t = 0) (Es t T)) :
    weight ℓ m P loc Es δ ρ T = 1 := by
  refine le_antisymm (high _) (le_envelope (entries _ _ _ _ _ _ _) ?_)
  intro v hv
  change Entry ℓ m P loc Es δ ρ v at hv
  cases hv with
  | fixed => exact (flag_one hp).symm.le
  | mass => exact (ramp_full (by positivity) (by linarith only [ht])).symm.le
  | chart t h => exact (hf t).score h

def cost (b m : ℕ) (C δ : ℝ) := change b m C + 1/(3*δ)

theorem change_pos (b m : ℕ) (hc : 0 ≤ C) : 0 ≤ change b m C := by
  unfold change; positivity

theorem cost_pos (b m : ℕ) (hc : 0 ≤ C) (hδ : 0 < δ) : 0 ≤ cost b m C δ :=
  add_nonneg (change_pos _ _ hc) (by positivity)

theorem increasing
    (hs : ∀ t, localTest (Ks t) (Es t)) (hk : ∀ t X, ((Ks t X).card : ℝ) ≤ C)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hρ : Distribution ρ) :
    Increasing (weight ℓ m P loc Es δ ρ) (cost ℓ.b m C δ) := by
  refine inc_envelope (entries _ _ _ _ _ _ _) entry_pos ?_
  intro v hv
  change Entry ℓ m P loc Es δ ρ v at hv
  cases hv with
  | fixed => exact inc_const (cost_pos _ _ hc hδ) _
  | chart t ht => exact weaken (ht.cost (hs t) (hk t) hc) (le_add_of_nonneg_right (by positivity))
  | mass =>
    refine weaken ⟨?_,mass_fluctuates hδ hρ⟩ (le_add_of_nonneg_left (change_pos _ _ hc))
    intro S T h
    exact min_le_min le_rfl (max_le_max le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub_right (hρ.mono h) _) (by positivity)))

end Mott.Wind.Guard
