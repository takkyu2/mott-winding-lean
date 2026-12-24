module

public import Winding.FrozenVariation

/-! # The price of freezing many overlapping sets, paid once per affected input -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K F : Finset ι} {x y : Toss ι}
open Probe
variable {α : Type} [Fintype α] (D : Switches ι α) (q : α → ℝ)
  {T : Finset α} {p : α} {a : Toss ι} {d L : ℝ}

def price (T : Finset α) (p : α) (J K : Finset ι) (L : ℝ) (a : Toss ι) :=
  160/(L + heat D q T p J a) * dropHeat D q T p J K a

omit [Fintype ι] in
theorem price_free (T : Finset α) (p : α) (J K : Finset ι) (L : ℝ) :
    Ignores J (price D q T p J K L) := by
  intro x y h
  have he : coef D q T p J x = coef D q T p J y :=
    funext fun i => coef_free D q T p J i x y h
  rw [price,price,heat,heat,dropHeat,dropHeat,he]

theorem freeze_cost (hb : D.Built) (ha : J ⊆ gates D T) (hk : K ⊆ J) (p : α)
    (hL : 0 < L) (n : ℕ) :
    (fair ι).law.eval (variation D q T p J K L n) ≤
      (fair ι).law.eval (fun a => single D T p a * price D q T p J K L a) := by
  rw [← (fair ι).avg_integral J,← (fair ι).avg_test J _ (price_free D q T p J K L)]
  exact Weighted.eval_mono _ fun a _ => variation_avg D q hb ha hk p a hL n

omit [Fintype ι] in
theorem sum_price {β : Type} (s : Finset β) (m : β → ℝ) (retain : β → Finset ι)
    {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i ∈ J, ∑ b ∈ s, m b * flag (i ∉ retain b) ≤ R)
    (T : Finset α) (p : α) (a : Toss ι) (hL : 0 < L) :
    ∑ b ∈ s, m b * price D q T p J (retain b) L a ≤ 160*R := by
  have h := heat_nonneg D q T p J a
  have he (b : β) :
      dropHeat D q T p J (retain b) a =
        ∑ i ∈ J, flag (i ∉ retain b) * coef D q T p J a i ^ 2 := by
    rw [dropHeat,sdiff_eq_filter,sum_filter]
    exact sum_congr rfl fun i _ => by simp [flag,ite_mul]
  simp only [price,he,mul_left_comm (m _) (160 / _),← mul_sum]
  have hs : ∑ b ∈ s, m b * (∑ i ∈ J, flag (i ∉ retain b) * coef D q T p J a i ^ 2)
      ≤ R * heat D q T p J a := by
    simp only [heat,mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    simp only [← mul_assoc,← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 160/(L+heat D q T p J a))).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg hL.le hR]

theorem family_budget {β : Type} (s : Finset β) (m : β → ℝ) (retain : β → Finset ι)
    {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i ∈ J, ∑ b ∈ s, m b * flag (i ∉ retain b) ≤ R)
    (hm : ∀ b ∈ s, 0 ≤ m b) (hk : ∀ b ∈ s, retain b ⊆ J)
    (hb : D.Built) (ha : J ⊆ gates D T) (p : α) (hL : 0 < L) (n : ℕ) :
    ∑ b ∈ s, m b * (fair ι).law.eval (variation D q T p J (retain b) L n) ≤
      160*R * chance D T p := by
  refine (sum_le_sum (s := s) (fun b h => mul_le_mul_of_nonneg_left
    (freeze_cost D q hb ha (hk b h) p hL n) (hm b h))).trans ?_
  simp only [← Weighted.eval_mul]
  rw [← Weighted.eval_sum _ s (fun b a => m b * (single D T p a * price D q T p J (retain b) L a)),
    chance,Weighted.event_flag,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun a _ => ?_
  simp only [mul_left_comm _ (single D T p a),← mul_sum]
  rw [mul_comm (160*R)]
  exact mul_le_mul_of_nonneg_left (sum_price D q s m retain hR hr T p a hL) (flag_nonneg _)

end Mott.Wind.Freeze
