module

public import Winding.LevelDaughter

/-! # Charging the parent by the missing section mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
variable {δ w : ℝ}
open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {T : Finset α} {p : α} {c : Toss ι} (h : ι → ℝ) (q : α → ℝ)

variable {ρ : α → ℝ}


theorem mass_resistance (hc : loop (D.run c) p = T)
    (hρ : Distribution ρ) (hK : 0 ≤ K)
    (hk : ∀ x ∈ T, ρ x ≠ 0 → resistance D T p p x ≤ K) :
    twins D T p (netCharge ρ) ≤ K * chance D T p := by
  have he : twins D T p (netCharge ρ) =
      twins D T p (fun B => ∑ x ∈ T, ρ x * cutTest p x B) := by
    apply twins_congr
    intro a _
    let B := off D T p a
    have hp : p ∉ B := fun hp => (mem_sdiff.mp hp).2 (own _ _)
    have ht : T.filter (· ∈ B) = B := by
      ext x
      simp [B,off]
    change ∑ x ∈ B, ρ x = ∑ x ∈ T, ρ x * cutTest p x B
    conv_lhs => rw [← ht,sum_filter]
    exact sum_congr rfl fun x _ => by simp [cutTest,hp,flag]
  rw [he,twins_sum D T p T (fun x B => ρ x * cutTest p x B)]
  have hp := chance_pos D hc
  refine le_trans ?_ (show netCharge ρ T * (K * chance D T p) ≤ K * chance D T p from
    mul_le_of_le_one_left (by positivity) (hρ.le T))
  rw [netCharge,sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [twins_mul]
  by_cases h : ρ x = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp (hk x hx h)) (hρ.pos x)

def payment (ρ : α → ℝ) (δ L H x : ℝ) (n : ℕ) (T B : Finset α) :=
  shared δ (netCharge ρ (T \ B)) (netCharge ρ B) L H x (flow D T h B) n

omit [Fintype α] in
theorem mass_add {B : Finset α} (hb : B ⊆ T) :
    netCharge ρ (T \ B) + netCharge ρ B = netCharge ρ T := by
  rw [add_comm,← net_union _ disjoint_sdiff_self_right,union_sdiff_of_subset hb]

end Mott.Wind.Level
