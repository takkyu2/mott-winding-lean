module

public import Winding.RouteSpool

/-! # The complete chart error on the canonical film measure -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Route
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
  {ℓ : Layout H} {Q V : ℕ} {s q D r h w γ ζ : ℝ}
  {u₀ g₀ z₀ m₀ t₀ m₁ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
  {K₁ v₁ b₁ : ℝ}

variable {Ω : Type} {P : Weighted Ω} {E : Ω → Bridge.Index ℓ.b → Point → Prop} {r₀ : ℝ}

def cost (b : ℕ) : ℝ := (Bridge.charts b:ℝ)*(Bridge.depth b+24:ℝ)

theorem supported_rate (hc : Climb ℓ g₀ u₀ z₀ L) (e : ClimbExtra ℓ N M z₀ D ε r₀)
    (hf : FineRate ℓ.b ε)
    (hh : ∀ t j, Rare ℓ.b ℓ.n j P (fun ω => E ω t) (D*(L:ℝ)^2) (ε^15)) :
    P.event (fun ω => ¬supported ℓ (E ω)) ≤
      (Bridge.charts ℓ.b:ℝ)*3*(4/(z₀:ℝ)) := by
  let bad (w : Bridge.Index ℓ.b × Axis) ω :=
    ¬(stocked ℓ w.2 (E ω w.1) ∧ Plots.Tame ℓ (E ω w.1))
  refine (P.event_union univ bad ?_).trans ((sum_le_sum (fun w _ =>
    Plots.lack_rate hc hf e.cost (hh w.1) w.2)).trans_eq ?_)
  · intro ω _ hn
    by_contra h'
    have ht (t i) : stocked ℓ i (E ω t) ∧ Plots.Tame ℓ (E ω t) :=
      by_contra fun he => h' ⟨(t,i),mem_univ _,he⟩
    exact hn ⟨fun t i => (ht t i).1,fun t => (ht t 0).2⟩
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Bridge.card,Nat.cast_mul]
  simp [Axis]

theorem cost_bound [NeZero L] (hc : Climb ℓ g₀ u₀ z₀ L) (e : ClimbExtra ℓ N M z₀ D ε r₀)
    (hf : FineRate ℓ.b ε) (hz : ℓ.zoned L) (hp : P.total = 1)
    (hh : ∀ t j, Rare ℓ.b ℓ.n j P (fun ω => E ω t) (D*(L:ℝ)^2) (ε^15)) :
    P.eval (fun ω => price ℓ u₀ z₀ (E ω)) ≤ cost ℓ.b/z₀ := by
  have he := stock hc e hz hp (hh 0)
  have hb := supported_rate hc e hf hh
  unfold price toll
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ hp]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two) le_rfl) (Nat.cast_nonneg _)) hb).trans_eq ?_
  unfold cost
  ring

end Mott.Wind.Route
