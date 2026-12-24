module

public import Winding.PlotTame

/-! # Summing over the top scale and all density tests under the canonical penalty -/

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

theorem pay_all (h : Climb ℓ g u z L) (hd : D ≤ 2*(L:ℝ)^3) (hp : 0 ≤ D) :
    (ℓ.blocks.card:ℝ) * (D * (1/128)^ℓ.capacity) +
      (ℓ.n:ℝ) * (D * (1/128)^ℓ.capacity) ≤ (1/8:ℝ)^ℓ.capacity := by
  have hb : 1 ≤ ℓ.blocks.card := by rw [Layout.blocks,tiles_card]; exact pow_pos (pow_pos ℓ.base_pos _) _
  have hn : 1 + (ℓ.n:ℝ) ≤ 2^ℓ.capacity := by
    rw [add_comm]
    exact_mod_cast (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (below_binary ℓ.n)) : ℓ.n < 2^(2^ℓ.n))
  have hs : (ℓ.blocks.card:ℝ) + ℓ.n ≤ (1+(ℓ.n:ℝ))*ℓ.blocks.card := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hb))
  rw [← add_mul,← mul_assoc]
  calc
    _ ≤ (2^ℓ.capacity * 4^ℓ.capacity) * (1/128:ℝ)^ℓ.capacity := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_right hs hp).trans ?_
      rw [mul_assoc]
      exact mul_le_mul hn (block_tax h hd) (by positivity) (by positivity)
    _ ≤ _ := by rw [← mul_pow,← mul_pow]; gcongr; norm_num

theorem tame_rate (h : Climb ℓ g u z L) (e : FineRate ℓ.b ε) (hd : D ≤ 2*(L:ℝ)^3)
    (hr : Rare ℓ.b ℓ.n 1 P test D (ε^15)) :
    P.event (fun ω => ¬Tame ℓ (test ω)) ≤ (1/8:ℝ)^ℓ.capacity := by
  let bad := fun ω => ∃ k ∈ range ℓ.n, excess ℓ k (test ω)
  have ha : P.event (fun ω => unsafePlot ℓ (test ω)) ≤
      (ℓ.blocks.card:ℝ) * (D * (1/128)^ℓ.capacity) := by
    refine (P.event_union ℓ.blocks (fun X ω => unsafeHere ℓ.b ℓ.n X (test ω))
      (fun _ _ h => h)).trans ((sum_le_sum (fun X _ => top_rate h e hr X)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
  have hb : P.event bad ≤ (ℓ.n:ℝ) * (D * (1/128)^ℓ.capacity) := by
    refine (P.event_union (range ℓ.n) (fun k ω => excess ℓ k (test ω))
      (fun _ _ h => h)).trans ((sum_le_sum (fun _ hk => excess_rate h e hr
        (mem_range.mp hk).le)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_range]
  refine le_trans ?_ (((P.event_or _ _).trans (add_le_add ha hb)).trans (pay_all h hd hr.scale))
  refine P.event_mono fun ω _ hw => or_iff_not_imp_left.mpr fun hx => ?_
  by_contra hn
  exact hw ⟨hx,fun k hk he => hn ⟨k,mem_range.mpr hk,he⟩⟩

end Mott.Wind.Plots
