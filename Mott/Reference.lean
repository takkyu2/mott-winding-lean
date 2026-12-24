module

public import Mott.Tape

/-! # A reference substep retaining half the diagonal energy
The row estimate pays only for the selected sites. -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

variable {S : Type} {K : ℕ} [NeZero K]

def idle (a : S) : Row S K := ⟨⟨1, Nat.succ_lt_succ (NeZero.pos K)⟩, fun _ => a⟩

@[simp] theorem idle_count (a : S) : ((idle (K := K) a).1 : ℕ) = 1 := rfl

theorem idle_iff (a : S) (z : Row S K) :
    z = idle a ↔ z.1.val = 1 ∧ ∀ j, z.2 j = a := by
  constructor
  · rintro rfl; exact ⟨rfl,fun _ => rfl⟩
  · rcases z with ⟨l,d⟩
    rintro ⟨he,h⟩
    have hl : l = (idle (K := K) a).1 := Fin.ext he
    subst l
    exact congrArg (Sigma.mk _) (funext h)

variable [DecidableEq S] {B : Matrix S S ℝ} {h t : ℝ}

def softened (B : Matrix S S ℝ) (h t : ℝ) (a : S) (z : Row S K) : ℝ :=
  Real.exp (-t * atom h z.1.val / 2) * ∏ j, leg B t a (z.2 j)

def refSite (A : Finset S) (B : Matrix S S ℝ) (h t : ℝ) (a : S) (z : Row S K) : ℝ :=
  if a ∈ A then softened B h t a z else if z = idle a then 1 else 0

theorem refSite_nonneg {A : Finset S} (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (a : S) (z : Row S K) : 0 ≤ refSite A B h t a z := by
  unfold refSite
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => leg_nonneg hb ht _ _)
  · exact zero_le_one
  · exact le_rfl

variable [Fintype S]

theorem leg_sum (hb : ∀ x, ∑ y, B x y ≤ 1 / 256) (ht : 0 ≤ t) (a : S) :
    ∑ b, leg B t a b ≤ Real.exp (t / 256) := by
  simp only [leg, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  linarith [Real.add_one_le_exp (t / 256), mul_le_mul_of_nonneg_left (hb a) ht]

omit [NeZero K] in
theorem softened_sum (hp : ∀ x y, 0 ≤ B x y) (hb : ∀ x, ∑ y, B x y ≤ 1 / 256)
    (ht : 0 ≤ t) (hh : |h| ≤ 3 / 8) (a : S) (u : Fin (K+1)) :
    ∑ d : Fin u.val → S, softened B h t a (⟨u,d⟩ : Row S K) ≤
      Real.exp (t * (2 - u.val) / 256) := by
  simp only [softened, ← mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin u.val) (y : S) => leg B t a y)]
  simp only [prod_const, card_univ, Fintype.card_fin]
  calc
    _ ≤ Real.exp (-t * atom h u.val / 2) * Real.exp (t / 256) ^ u.val :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun _ _ => leg_nonneg hp ht _ _) (leg_sum hb ht a) _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hc := atom_lower h hh u.val
      have hd : ((u.val : ℝ) - 1) / 128 ≤ atom h u.val / 2 := by
        linarith [abs_nonneg ((u.val : ℝ) - 1), le_abs_self ((u.val : ℝ) - 1)]
      linarith [mul_le_mul_of_nonneg_left hd ht]

theorem refSite_sum (A : Finset S) (hp : ∀ x y, 0 ≤ B x y) (hb : ∀ x, ∑ y, B x y ≤ 1 / 256)
    (ht : 0 ≤ t) (hh : |h| ≤ 3 / 8) (a : S) (u : ℕ) :
    ∑ z : Row S K, (if z.1.val = u then refSite A B h t a z else 0) ≤
      Real.exp (t * ((if a ∈ A then 1 else 0) + 1 - (u : ℝ)) / 256) := by
  by_cases ha : a ∈ A
  · rw [Fintype.sum_sigma]
    by_cases hu : u < K+1
    · rw [sum_eq_single (⟨u,hu⟩ : Fin (K+1))]
      · simpa [refSite, ha, one_add_one_eq_two] using softened_sum hp hb ht hh a (⟨u,hu⟩ : Fin (K+1))
      · intro b _ hbe
        have he : b.val ≠ u := fun he => hbe (Fin.ext he)
        simp [he]
      · simp
    · have he (i : Fin (K+1)) : i.val ≠ u := fun h => hu (h ▸ i.isLt)
      simpa only [ne_eq, he, not_false_eq_true, ite_false, sum_const_zero] using
        (Real.exp_pos (t * ((if a ∈ A then 1 else 0) + 1 - (u : ℝ)) / 256)).le
  · rw [sum_eq_single (idle a)]
    · by_cases hu : u = 1
      · simp [refSite, ha, hu]
      · simp [ha, Ne.symm hu, (Real.exp_pos _).le]
    · intro b _ hb; simp [refSite, ha, hb]
    · simp

end Mott
