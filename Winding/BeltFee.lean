module

public import Winding.Belt

/-! # Averaging the cost of the charts over actual fixed-particle films -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}

variable {i : Axis} {a j m : ℕ} {η : ℝ} {A' : Point → Prop}


variable {E : Ω → ℕ → Point → Prop} {r₀ : ℝ}

def chartCost (b : ℕ) : ℝ := 4*chartCount b+15

theorem chart_fee_bound [NeZero L] (h : Climb ℓ g u z L) (e : ClimbExtra ℓ N M z D ε r₀)
    (hf : FineRate ℓ.b ε) (hz : ℓ.zoned L) (hp : P.total = 1)
    (hh : ∀ a j, Rare ℓ.b ℓ.n j P (fun ω => E ω a) (D*(L:ℝ)^2) (ε^15))
    (i : Axis) :
    P.eval (fun ω => fee ℓ i u z (E ω)) ≤ chartCost ℓ.b/z := by
  have he := stock h e hz hp (hh 0)
  let bad a ω := ¬stocked ℓ i (E ω a)
  have hb : P.event (fun ω => ¬allStocked ℓ i (E ω)) ≤
      (chartCount ℓ.b+1:ℝ)*(3/(z:ℝ)) := by
    refine (P.event_union (range (chartCount ℓ.b+1)) bad ?_).trans
      ((sum_le_sum (fun a _ => stocked_rate h hf (hh a) e.cost i)).trans_eq ?_)
    · intro ω _ hw
      unfold allStocked at hw
      push Not at hw
      obtain ⟨a,ha,he⟩ := hw
      exact ⟨a,mem_range.mpr (by omega),he⟩
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  unfold fee
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ hp]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two) le_rfl) hb).trans_eq ?_
  unfold chartCost
  ring

end Mott.Wind
