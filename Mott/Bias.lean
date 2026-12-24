module

public import Mott.Light
public import Mott.Static

/-! # Two reference fugacities and the sign of the mean charge -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

namespace Catalogue
variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w u f g : Ω → ℝ} {D : Finset V} {a s : ℝ}

theorem mean_error (hw : ∀ p, 0 ≤ w p) (hu : ∀ p, 0 ≤ u p) (ha : 0 ≤ a)
    (he : ∀ p, w p * (f p - s*g p) ≤ a * u p)
    (hb : ∑ p ∈ F.objects D, u p ≤ D.card) :
    F.mean w f D - s * F.mean w g D ≤ a * D.card := by
  apply le_of_mul_le_mul_left _ (F.partition_pos hw D)
  rw [mul_sub,mul_left_comm _ s, F.mean_formula hw,F.mean_formula hw,
    mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ F.objects D, F.partition w D * (a * u p) := by
      refine sum_le_sum fun p _ => ?_
      have h := mul_le_mul_of_nonneg_left (he p)
        (F.partition_pos hw (D \ F.ban p)).le
      refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (F.partition_mono hw sdiff_subset)
        (mul_nonneg ha (hu p))))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ha) (F.partition_pos hw _).le

end Catalogue

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h : ℝ} {G : Vicinity S} {k : Fin (K+1)} {s : ℤ}

/-- The graph and time-step hypotheses used by the canonical comparison. -/
structure Dilute (G : Vicinity S) (K : ℕ) [NeZero K] (n m : ℕ) (B : Matrix S S ℝ)
    (t : ℝ) : Prop where
  hood : ∀ c : Cell S m, ((G.cylinder m).hood c).card ≤ 9
  diag : ∀ x, B x x = 0
  pos : ∀ x y, 0 ≤ B x y
  step : 0 ≤ t
  low : 512 * ((m+1:ℕ):ℝ) ≤ elapsed n m t
  small : ∀ h : ℝ, |h| ≤ 3/8 → (catalog G K n m).Light (closedW B h t)

theorem Dilute.beta (H : Dilute G K n m B t) : 512 ≤ elapsed n m t := by
  have he := H.low
  push_cast at he
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem Dilute.nonneg (H : Dilute G K n m B t) (h : ℝ) (u : Film S K n m) :
    0 ≤ closedW B h t u := closedW_nonneg H.pos H.step _

theorem Dilute.cost (H : Dilute G K n m B t) (hh : |h| ≤ 3/8)
    (D : Finset (Cell S m)) (x : Cell S m) :
    ∑ p ∈ (catalog G K n m).hits D x, closedW B h t p ≤ 1 :=
  Catalogue.light_cost _ H.hood (H.nonneg _) (H.small _ hh) _ _

theorem Dilute.qsmall (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) :
    (catalog G K n m).Small (closedW B h t) (fun p => (excess p : ℝ)) := by
  refine Catalogue.small_pair _ H.hood (H.nonneg _)
    (H.small (-3/8) (by norm_num)) (H.small (3/8) (by norm_num)) ?_
  intro p
  have hb := H.beta
  rcases le_total (excess p : ℝ) 0 with hq|hq
  · refine le_trans ?_ (le_add_of_nonneg_right (H.nonneg _ _))
    rw [closed_shift B h (-3/8),abs_of_nonpos hq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (H.nonneg _ _)
    have ha : elapsed n m t * (-3 / 8 - h) ≤ -2 := by
      nlinarith [(abs_le.mp hh).1]
    nlinarith [mul_le_mul_of_nonpos_right ha hq]
  · refine le_trans ?_ (le_add_of_nonneg_left (H.nonneg _ _))
    rw [closed_shift B h (3/8),abs_of_nonneg hq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (H.nonneg _ _)
    exact mul_le_mul_of_nonneg_right (by nlinarith [(abs_le.mp hh).2]) hq

theorem wrong_charge {β : ℝ} (hb : 512 ≤ β) {q : ℤ} (hq : q < 0) :
    -(q:ℝ) ≤ Real.exp (-15 * β/32) * Real.exp (-(β/2) * q) := by
  have h1 : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
  rw [← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith

theorem Dilute.bias_point (H : Dilute G K n m B t)
    (hs : s = -1 ∨ s = 1) (hk : (k.val : ℤ) - 1 = s) (p : Film S K n m) :
    closedW B (s/8) t p * (Catalogue.mark (defects n m k) p - s*(excess p : ℝ)) ≤
      Real.exp (-15 * elapsed n m t / 32) * closedW B (-3*s/8) t p := by
  have hw := H.nonneg (s/8) p
  have hn := mul_nonneg (Real.exp_pos (-15 * elapsed n m t / 32)).le (H.nonneg (-3*s/8) p)
  by_cases hq : 0 ≤ s * excess p
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr ?_)) hn
    by_cases he : p ∈ defects n m k
    · rw [Catalogue.mark,flag_one he,defect_charge he,hk]
      rcases hs with rfl|rfl <;> norm_num
    rw [Catalogue.mark,flag_zero he]
    exact_mod_cast hq
  have he : p ∉ defects n m k := by
    intro hp
    rw [defect_charge hp,hk] at hq
    exact hq (mul_self_nonneg _)
  rw [Catalogue.mark,flag_zero he,zero_sub,closed_shift B (s/8) (-3*s/8),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hw
  have hi := wrong_charge H.beta (lt_of_not_ge hq)
  rw [Int.cast_mul] at hi
  convert hi using 3
  ring

end Mott
