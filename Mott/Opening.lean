module

public import Mott.Series
public import Mott.Actual

/-! # The seam and permutation marginal after exposing a prefix -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} {A C : LabelKernel S p}
  {B : Matrix S S ℝ} {h t : ℝ}

abbrev Tip (S : Type) [Fintype S] (p : ℕ) := Occ S p × Wiring p
abbrev Strip (S : Type) [Fintype S] (p T : ℕ) := Tip S p × (Fin T → Config S p)

theorem slice_nonneg (h : ℝ) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (x y : Config S p) : 0 ≤ slice p h B t x y := by
  rw [slice_apply,parallelStep,of_apply]
  exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => leg_nonneg hb ht (x i) (y i))

def tips (ha : ∀ x y, 0 ≤ A x y) : Weighted (Tip S p) where
  dom := univ
  w z := wire A z.1 z.1 z.2
  nonneg _ _ := div_nonneg (ha _ _) (Nat.cast_nonneg _)

def opening (T : ℕ) (ha : ∀ x y, 0 ≤ A x y) (hc : ∀ x y, 0 ≤ C x y) :
    Weighted (Strip S p T) where
  dom := univ
  w z := Steps.weight A (place z.1.1) z.2 *
    C (Steps.finish (place z.1.1) z.2) (place z.1.1 ∘ z.1.2) / seamFactor z.1.1
  nonneg _ _ := div_nonneg (mul_nonneg (Steps.weight_nonneg ha _ _) (hc _ _))
    (Nat.cast_nonneg _)

theorem tips_total (ha : ∀ x y, 0 ≤ A x y) (he : Anonymous A) :
    (tips ha).total = symTrace A := by
  rw [symTrace_slot he]
  exact Fintype.sum_prod_type _

theorem opening_eval (ha : ∀ x y, 0 ≤ A x y) (hc : ∀ x y, 0 ≤ C x y)
    {J : LabelKernel S p} (hj : ∀ x y, 0 ≤ J x y) (he : A^T*C = J) (F : Tip S p → ℝ) :
    (opening T ha hc).eval (fun z => F z.1) = (tips hj).eval F := by
  subst J
  simp only [Weighted.eval,opening,tips,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun σ _ => ?_
  rw [← sum_mul,← sum_div,Steps.sum_suffix,wire]

theorem opening_total (ha : ∀ x y, 0 ≤ A x y) (hc : ∀ x y, 0 ≤ C x y)
    {J : LabelKernel S p} (hj : ∀ x y, 0 ≤ J x y) (he : A^T*C = J) :
    (opening T ha hc).total = (tips hj).total := by
  simpa only [Weighted.eval_const,one_mul] using opening_eval ha hc hj he (fun _ => 1)

theorem opening_unit (ha : ∀ x y, 0 ≤ A x y) (hc : ∀ x y, 0 ≤ C x y)
    {J : LabelKernel S p} (hj : ∀ x y, 0 ≤ J x y) (he : A^T*C = J) (F : Tip S p → ℝ) :
    (opening T ha hc).unit.eval (fun z => F z.1) = (tips hj).unit.eval F := by
  rw [Weighted.unit_eval,Weighted.unit_eval,opening_eval ha hc hj he,
    opening_total ha hc hj he]

def expandTip (F : Tip S p → ℝ) (c : S → ℕ) (σ : Wiring p) :=
  if he : ∑ x, c x = p then F (⟨c,he⟩,σ) else 0

omit [DecidableEq S] in
theorem tips_test (ha : ∀ x y, 0 ≤ A x y) (F : Tip S p → ℝ) :
    (tips ha).eval F = slotTest A (expandTip F) := by
  simp only [Weighted.eval,tips,Fintype.sum_prod_type,slotTest]
  refine sum_congr rfl fun u _ => sum_congr rfl fun σ _ => ?_
  rw [expandTip,dite_eq_left u.2]
  rfl

theorem actual_tips {K : ℕ} (hp : p ≤ K) (n m : ℕ) (h w : ℝ) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ w / ((n+1:ℕ):ℝ)) (ha : ∀ x y, 0 ≤ mesh p (m+1) (n+1) h w B x y)
    (F : Tip S p → ℝ) :
    (actual hp n m h hb ht).eval (fun z => expandTip F (initial z.1) (turn z.2)) =
      (tips ha).unit.eval F := by
  rw [actual_eval,fixed_eval,fixed_total hp,Weighted.unit_eval,tips_test,
    tips_total ha (mesh_anonymous _ _ _ _ _ _),reel_trace hp]

end Mott
