module

public import Mott.Schur

/-! # Exclusion of an extensive occupation of any one-particle mode -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open Filter
variable {r β C c q B : ℝ}

open scoped Topology

theorem ChargeAt.uniform (h : ChargeAt r β) :
    (∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, 3 ≤ L → ‖densityOperator L r β‖ ≤ B) ∧
    Tendsto (fun L : ℕ => ‖densityOperator L r β‖ / (L:ℝ)^3) atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,he⟩ := h
  let D := C * (2/(1-Real.exp (-c)))^3
  have hl : 0 < 1-Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hh : 0 < D := by unfold D; positivity
  have hb (L : ℕ) (hL : 3 ≤ L) : ‖densityOperator L r β‖ ≤ D := by
    let : NeZero L := ⟨by omega⟩
    exact density_decay hC hc (he L hL).2.1
  refine ⟨⟨D,hh,hb⟩,?_⟩
  have hd : Tendsto (fun L : ℕ => D/(L:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hd (Eventually.of_forall fun L => by positivity) ?_
  filter_upwards [eventually_ge_atTop 3] with L hL
  exact div_le_div_of_nonneg_right (hb L hL) (by positivity)

end Mott
