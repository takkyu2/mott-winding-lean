module

public import Winding.PathFee

/-! # The fourth power of the route length is summable against the failure density -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L g u z b k n r m a l : ℕ} {ℓ : Layout H} {X Y Z x y : Point}
  {U V W : Finset Point} {I I' : Finset ℕ} {f : ℕ → Point} {A E : Point → Prop}
  {i j : ℕ} {θ : ℝ}

open Chime Passage Road
variable [NeZero L] {v : ℕ → Site L} {q : Site L → ℕ} {d₀ : Axis} {δ s t₀ : Site L}
variable {A₀ E₀ : ℕ → Point → Prop}


theorem count_fee (hh : 0 < H) (hm : 0 < m) (δ : Site L) (X : Point) :
    ∑ s, fee H m δ X s ≤ (23:ℝ)^3 * m^4 * H^3 := by
  let T := univ.filter fun s => Near (8*m+3) (home H δ s) X
  have ht : T.card ≤ (ball (8*m+3) X).card*H^3 := by
    refine count_by (f := home H δ) (fun _ hs => mem_ball.mpr (mem_filter.mp hs).2.symm) ?_
    intro Y _
    refine le_trans ?_ (tiles_card H Y).le
    refine card_le_card_of_injOn (fun s => coords (s-δ))
      (fun s hs => (mem_tiles hh).mpr (mem_filter.mp hs).2) ?_
    intro s _ t _ he
    simpa only [wrap_coords,sub_left_inj] using congrArg (wrap L) he
  have hc : T.card ≤ (23*m)^3 * H^3 := ht.trans (Nat.mul_le_mul_right _
    ((ball_card _ _).trans (Nat.pow_le_pow_left (by omega) _)))
  unfold fee
  rw [← mul_sum,flag_count]
  have he : (T.card:ℝ) ≤ (23*(m:ℝ))^3 * H^3 := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring)

omit [NeZero L] in
theorem fee_density (hb : 2 ≤ b) (j : ℕ) :
    density b j * (chunk b (j+1):ℝ)^4 ≤ (1/2:ℝ)^j := by
  have hp : (2:ℝ) ≤ b := by exact_mod_cast hb
  rw [density,chunk_succ,Nat.cast_pow,← pow_mul,inv_mul_le_iff₀
    (pow_pos (by linarith : 0 < (b:ℝ)) _),one_div,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp j)
    (by positivity : (0:ℝ) ≤ (b:ℝ)^((4*j+1)*4))).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

omit [NeZero L] in
theorem failed_count (ha : Tame ℓ A) (he : Tame ℓ E) (hj : j < ℓ.n) :
    ((failures ℓ j A ∪ failures ℓ j E).card:ℝ) ≤ 4*ℓ.blocks.card*density ℓ.b j := by
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  have h₁ := le_of_not_gt (show ¬((ℓ.blocks.card:ℝ)*density ℓ.b j*2 <
    (failures ℓ j A).card) from ha.2 j hj)
  have h₂ := le_of_not_gt (show ¬((ℓ.blocks.card:ℝ)*density ℓ.b j*2 <
    (failures ℓ j E).card) from he.2 j hj)
  linarith only [h₁,h₂]

end Mott.Wind.Plots
