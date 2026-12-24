module

public import Mott.MarkGrid

/-! # Restricting to at most one proposal per clock tick costs at most the sum of squared loads -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {ι E U Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Fintype U]

open Catalogue

theorem Weighted.event_compl (P : Weighted Ω) (g : Ω → Prop) :
    P.event (fun x => ¬g x) = P.total - P.event g := by
  rw [event_flag,event_flag,← one_mul P.total,← P.eval_const,← P.eval_sub]
  refine P.eval_congr fun x _ => ?_
  by_cases h : g x <;> simp [flag,h]

theorem exp_offer {x : ℝ} (hx : 0 ≤ x) : Real.exp (x-x^2) ≤ 1+x := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(x-x^2)))
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
      (add_nonneg one_pos.le hx))
  nlinarith [pow_nonneg hx 3]

theorem mass_survival {x Z : ℝ} (n : ℕ) (hx : 0 ≤ x) (hz : 0 ≤ Z)
    (he : Z ≤ Real.exp (n*x)) :
    (1-n*x^2) * Z ≤ (1+x)^n := by
  calc
    _ ≤ Real.exp (-(n*x^2)) * Real.exp (n*x) := mul_le_mul
      (by linarith [Real.add_one_le_exp (-(n*x^2))]) he hz (Real.exp_pos _).le
    _ = Real.exp (x-x^2) ^ n := by rw [← Real.exp_add,← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (exp_offer hx) n

namespace MarkGrid
variable [DecidableEq Ω] (G : MarkGrid ι E U Ω) {w : Ω → ℝ} {a : ℝ}

omit [DecidableEq ι] in
theorem free_upper (hw : ∀ p, 0 ≤ w p) (h : G.Level w a) :
    freeZ w G.pool ≤ Real.exp (Fintype.card ι * load E a) := by
  rw [← G.pool_sum h,Real.exp_sum]
  exact prod_le_prod₀ (fun p _ => add_nonneg one_pos.le (hw p))
    fun p _ => (add_comm _ _).trans_le (Real.add_one_le_exp _)

def accepts (good : (ι → Option E) → Prop) (B : Finset Ω) :=
  ∃ x : ι → Option (E × U), G.draw x = B ∧ good (forget x)

theorem gain (hw : ∀ p, 0 ≤ w p) (ha : 0 ≤ a) (h : G.Level w a)
    (good : (ι → Option E) → Prop) :
    (1+load E a)^Fintype.card ι * ((lottery E ha).rows ι).law.event good ≤
      proposal w G.pool (fun B => flag (G.accepts good B)) := by
  rw [Weighted.event_flag,lottery_scale,← weight_observe (G.hit w)
    (fun _ => offer a) (fun _ x => x.map Prod.fst) (G.hit_observe h)]
  apply sum_le_sum_of_injOn G.draw G.draw_inj.injOn
  · intro B hB
    obtain ⟨x,_,rfl⟩ := mem_image.mp hB
    exact mem_powerset.mpr (G.draw_subset x)
  · intro x _
    rw [G.draw_prod]
    refine mul_le_mul_of_nonneg_left (flag_mono fun hx => ⟨x,rfl,hx⟩) ?_
    rw [← G.draw_prod]
    exact prod_nonneg fun p _ => hw p
  exact fun A _ _ => mul_nonneg (prod_nonneg fun p _ => hw p) (flag_nonneg _)

theorem lost (hw : ∀ p, 0 ≤ w p) (ha : 0 ≤ a) (h : G.Level w a)
    (good : (ι → Option E) → Prop) :
    proposal w G.pool (fun B => flag (¬G.accepts good B)) ≤
      (Fintype.card ι * (load E a)^2 +
        ((lottery E ha).rows ι).law.event (fun x => ¬good x)) * freeZ w G.pool := by
  let q := ((lottery E ha).rows ι).law.event good
  let b := (Fintype.card ι:ℝ) * (load E a)^2
  have hz := freeZ_pos hw G.pool
  have hq : 0 ≤ q := Weighted.event_nonneg _ _
  have hq' : q ≤ 1 := (Weighted.event_le _ _).trans_eq (PM.total _)
  have hb : 0 ≤ b := by unfold b; positivity
  have hf := mass_survival (Fintype.card ι) (load_nonneg E ha) hz.le (G.free_upper hw h)
  have hi : (1-b)*freeZ w G.pool * q ≤
      proposal w G.pool (fun B => flag (G.accepts good B)) :=
    (mul_le_mul_of_nonneg_right hf hq).trans (G.gain hw ha h good)
  have he : proposal w G.pool (fun B => flag (¬G.accepts good B)) +
      proposal w G.pool (fun B => flag (G.accepts good B)) = freeZ w G.pool := by
    rw [← proposal_one,proposal,proposal,proposal,← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    by_cases hB : G.accepts good B <;> simp [flag,hB]
  rw [Weighted.event_compl,PM.total]
  change _ ≤ (b+(1-q)) * freeZ w G.pool
  have hc := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hq')) hz.le
  linarith

end MarkGrid
end Mott
