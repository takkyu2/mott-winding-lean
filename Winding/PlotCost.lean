module

public import Winding.PlotWatch
public import Winding.BeltFee

/-! # Charging both failures of the overlap tests and density violations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V W : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}

variable {i : Axis} {E : Ω → ℕ → Point → Prop} {r₀ : ℝ}

theorem lack_rate (h : Climb ℓ g u z L) (e : FineRate ℓ.b ε) (hd : D ≤ z)
    (hh : ∀ j, Rare ℓ.b ℓ.n j P test (D*(L:ℝ)^2) (ε^15)) (i : Axis) :
    P.event (fun ω => ¬(stocked ℓ i (test ω) ∧ Tame ℓ (test ω))) ≤ 4/(z:ℝ) := by
  have he : D*(L:ℝ)^2 ≤ 2*(L:ℝ)^3 := by
    refine (mul_le_mul_of_nonneg_right (hd.trans h.ratio) (sq_nonneg _)).trans ?_
    rw [← pow_succ']
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have ha := (tame_rate h e he (hh 1)).trans
    ((pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (small_cap h))
  have hb := stocked_rate h e hh hd i
  refine le_trans ?_ (((P.event_or _ _).trans (add_le_add hb ha)).trans_eq (by ring))
  exact P.event_mono fun _ _ hn => not_and_or.mp hn

def surveyCost (b : ℕ) : ℝ := 5*chartCount b+16

theorem survey_cost_bound [NeZero L] (h : Climb ℓ g u z L) (e : ClimbExtra ℓ N M z D ε r₀)
    (hf : FineRate ℓ.b ε) (hz : ℓ.zoned L) (hp : P.total = 1)
    (hh : ∀ a j, Rare ℓ.b ℓ.n j P (fun ω => E ω a) (D*(L:ℝ)^2) (ε^15))
    (i : Axis) :
    P.eval (fun ω => charge ℓ i u z (E ω)) ≤ surveyCost ℓ.b/z := by
  have he := stock h e hz hp (hh 0)
  let bad a ω := ¬(stocked ℓ i (E ω a) ∧ Tame ℓ (E ω a))
  have hb : P.event (fun ω => ¬suppliedCharts ℓ i (E ω)) ≤
      (chartCount ℓ.b+1:ℝ)*(4/(z:ℝ)) := by
    refine (P.event_union (range (chartCount ℓ.b+1)) bad ?_).trans
      ((sum_le_sum (fun a _ => lack_rate h hf e.cost (hh a) i)).trans_eq ?_)
    · intro ω _ hw
      by_contra hn
      have ht (a) (ha : a ≤ chartCount ℓ.b) : stocked ℓ i (E ω a) ∧ Tame ℓ (E ω a) :=
        by_contra fun he => hn ⟨a,mem_range.mpr (by omega),he⟩
      exact hw ⟨fun a ha => (ht a ha).1,fun a ha => (ht a ha).2⟩
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  unfold charge
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ hp]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two) le_rfl) hb).trans_eq ?_
  unfold surveyCost
  ring

end Mott.Wind.Plots
