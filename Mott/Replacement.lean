module

public import Mott.Coefficient

/-! # Comparing coefficients when only rare objects have changed weights -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f : Ω → ℝ} {D E : Finset V} {A : Finset Ω} {p q : Ω} {x : V}

variable {R : Finset Ω} {u : Ω → ℝ}

theorem max_level (hw : ∀ p, 0 ≤ w p) (D : Finset V) (Q : Ω → ℤ) :
    ∃ k : ℤ, ∀ q : ℤ, F.coeff w Q D q ≤ F.coeff w Q D k := by
  obtain ⟨A,_,hA⟩ := exists_max_image (F.bags D) (fun A => F.coeff w Q D (charge Q A))
    ⟨∅,F.empty_mem D⟩
  refine ⟨charge Q A, fun q => ?_⟩
  by_cases h : ∃ B ∈ F.bags D, charge Q B = q
  · obtain ⟨B,hB,rfl⟩ := h
    exact hA B hB
  have he : F.coeff w Q D q = 0 := by
    refine sum_eq_zero fun B hB => ?_
    dsimp only
    rw [flag_zero (fun he => h ⟨B,hB,he⟩),mul_zero]
  rw [he]; exact F.coeff_nonneg hw _ _ _

omit [DecidableEq Ω] [Fintype Ω] in
theorem one_mark (hp : p ∈ R) (ha : p ∈ A) : 1 ≤ count R A := by
  have he : mark R p = 1 := flag_one hp
  exact he.ge.trans (single_le_sum (f := mark R) (fun _ _ => mark_nonneg _ _) ha)

theorem charged_mark (w : Ω → ℝ) (Q : Ω → ℤ) (q : ℤ) (hr : R ⊆ F.objects D) :
    F.massOn w D (fun A => count R A * flag (charge Q A = q)) =
      ∑ p ∈ R, w p * F.coeff w Q (D \ F.ban p) (q - Q p) := by
  rw [F.mark_int w hr]
  refine sum_congr rfl fun p hp => congrArg (_ * ·) (F.massOn_congr fun A ha => ?_)
  rw [charge,charge,sum_insert (F.fresh (hr hp) ha)]
  exact congrArg flag (propext (by omega))

theorem replace_error (hu : ∀ p, 0 ≤ u p) (hw : ∀ p, 0 ≤ w p)
    (hr : R ⊆ F.objects D) (he : ∀ p ∈ F.objects D, p ∉ R → u p = w p)
    (Q : Ω → ℤ) (q : ℤ) :
    F.coeff u Q D q ≤ F.coeff w Q D q +
      ∑ p ∈ R, u p * F.coeff u Q (D \ F.ban p) (q - Q p) := by
  rw [← F.charged_mark u Q q hr,coeff,coeff,massOn,massOn,massOn,← sum_add_distrib]
  refine sum_le_sum fun A ha => ?_
  by_cases h : ∃ p ∈ A, p ∈ R
  · obtain ⟨p,hp,hrp⟩ := h
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg
      (prod_nonneg fun p _ => hw p) (flag_nonneg _)))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (flag_nonneg _) (one_mark hrp hp))
      (prod_nonneg fun _ _ => hu _)
  have hi : (∏ p ∈ A, u p) = ∏ p ∈ A, w p :=
    prod_congr rfl fun p hp => he p ((F.mem_bags.mp ha).1 hp) fun hh => h ⟨p,hp,hh⟩
  rw [hi]
  exact le_add_of_nonneg_right (mul_nonneg (prod_nonneg fun _ _ => hw _)
    (mul_nonneg (count_nonneg _ _) (flag_nonneg _)))

theorem replace_le (hu : ∀ p, 0 ≤ u p) (hw : ∀ p, 0 ≤ w p)
    (hr : R ⊆ F.objects D) (he : ∀ p ∈ F.objects D, p ∉ R → u p = w p)
    (hl : ∑ p ∈ R, u p ≤ 1/2) (Q : Ω → ℤ) {C : ℝ} (hc : ∀ q, F.coeff w Q D q ≤ C)
    (q : ℤ) : F.coeff u Q D q ≤ 2 * C := by
  obtain ⟨k,hk⟩ := F.max_level hu D Q
  have hb := F.replace_error hu hw hr he Q k
  have ht : ∑ p ∈ R, u p * F.coeff u Q (D \ F.ban p) (k - Q p) ≤
      1/2 * F.coeff u Q D k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (F.coeff_nonneg hu Q D k))
    rw [sum_mul]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      ((F.coeff_mono hu Q sdiff_subset _).trans (hk _)) (hu p)
  exact (hk q).trans (by linarith [hc k])

omit [DecidableEq Ω] in
theorem rare_large (hu : ∀ p, 0 ≤ u p) (hd : ∀ x, (F.graph.hood x).card ≤ 9)
    (hl : F.Light u) (D : Finset V) (L : ℕ) :
    (∑ p ∈ F.objects D with L ≤ (F.supp p).card, u p) ≤
    (D.card:ℝ) * Real.exp (-(L:ℝ)) := by
  have hh : (∑ p ∈ F.objects D, F.reserve u p) ≤ D.card := by
    have hi := F.objects_sum (D := D) (g := F.reserve u)
      (fun p => mul_nonneg (hu p) (Real.exp_pos _).le) (F.light_hits hd hl D)
    exact hi.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [sum_filter,sum_mul]
  refine sum_le_sum fun p _ => ?_
  split
  · rename_i hp
    rw [reserve,mul_assoc, ← Real.exp_add]
    have hi : (L:ℝ) ≤ F.size p := Nat.cast_le.mpr hp
    exact le_mul_of_one_le_right (hu p) (Real.one_le_exp_iff.mpr (by linarith [F.size_nonneg p]))
  exact mul_nonneg (mul_nonneg (hu _) (Real.exp_pos _).le) (Real.exp_pos _).le

end Mott.Catalogue
