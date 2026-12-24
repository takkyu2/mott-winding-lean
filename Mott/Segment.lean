module

public import Mott.DrawWeight

/-! # Concatenation of conserved finite records
A record is either one microstep or one layer. Incompatible intermediate
profiles have zero weight. All sums here are finite. -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Equiv
namespace Mott

structure Record (S A : Type) where
  first : A → S → ℕ
  last : A → S → ℕ
  wt : A → ℝ

namespace Record

variable {S A : Type} {n : ℕ}

def Match (R : Record S A) (z : Fin (n+1) → A) : Prop :=
  ∀ i : Fin n, R.last (z i.castSucc) = R.first (z i.succ)

def block (R : Record S A) (n : ℕ) : Record S (Fin (n+1) → A) where
  first z := R.first (z 0)
  last z := R.last (z (Fin.last n))
  wt z := if R.Match z then ∏ i, R.wt (z i) else 0

@[simp] theorem match_cons (R : Record S A) (a : A) (z : Fin (n+1) → A) :
    R.Match (Fin.cons a z) ↔ R.last a = R.first (z 0) ∧ R.Match z := by
  rw [Match, Fin.forall_fin_succ]
  simp [Match]

@[simp] theorem first_cons (R : Record S A) (a : A) (z : Fin (n+1) → A) :
    (R.block (n+1)).first (Fin.cons a z) = R.first a := by simp [block]

@[simp] theorem last_cons (R : Record S A) (a : A) (z : Fin (n+1) → A) :
    (R.block (n+1)).last (Fin.cons a z) = (R.block n).last z := by
  simp [block]

@[simp] theorem wt_cons (R : Record S A) (a : A) (z : Fin (n+1) → A) :
    (R.block (n+1)).wt (Fin.cons a z) =
      if R.last a = (R.block n).first z then R.wt a * (R.block n).wt z else 0 := by
  simp [block, Fin.prod_univ_succ, ite_and, mul_ite]

theorem wt_nonneg {R : Record S A} (h : ∀ a, 0 ≤ R.wt a) (z : Fin (n+1) → A) :
    0 ≤ (R.block n).wt z := by
  simp only [block]
  split
  · exact prod_nonneg fun _ _ => h _
  · exact le_rfl

variable [Fintype S]

def Preserves (R : Record S A) : Prop :=
  ∀ a, R.wt a ≠ 0 → ∑ x, R.last a x = ∑ x, R.first a x

theorem Preserves.block {R : Record S A} (h : R.Preserves) (n : ℕ) : (R.block n).Preserves := by
  intro z hz
  have hw : R.Match z ∧ ∀ i, R.wt (z i) ≠ 0 := by
    simpa [Record.block, prod_ne_zero_iff] using hz
  have he (i : Fin (n+1)) : ∑ x, R.last (z i) x = ∑ x, R.first (z 0) x := by
    induction i using Fin.induction with
    | zero => exact h _ (hw.2 _)
    | succ i ih => rw [h _ (hw.2 _), ← hw.1 i, ih]
  exact he _

variable [Fintype A]

def kernel (R : Record S A) (p : ℕ) : Matrix (Occ S p) (Occ S p) ℝ :=
  Matrix.of fun u v => ∑ a, if R.first a = u.val ∧ R.last a = v.val then R.wt a else 0

omit [Fintype A] in
theorem join_sum {p : ℕ} {R : Record S A} (h : R.Preserves)
    (u v : Occ S p) (a : A) (z : Fin (n+1) → A) :
    (∑ m : Occ S p, (if R.first a = u.val ∧ R.last a = m.val then R.wt a else 0) *
      (if (R.block n).first z = m.val ∧ (R.block n).last z = v.val then
        (R.block n).wt z else 0)) =
    (if (R.block (n+1)).first (Fin.cons a z) = u.val ∧
        (R.block (n+1)).last (Fin.cons a z) = v.val then
        (R.block (n+1)).wt (Fin.cons a z) else 0) := by
  rw [first_cons, last_cons, wt_cons]
  by_cases ha : R.first a = u.val
  · by_cases he : R.wt a = 0
    · simp [he]
    let m : Occ S p := ⟨R.last a, (h a he).trans (by rw [ha]; exact u.2)⟩
    rw [sum_eq_single m]
    · change ((if R.first a = u.val ∧ R.last a = R.last a then _ else _) *
        (if (R.block n).first z = R.last a ∧ _ then _ else _)) = _
      simp [ha, eq_comm (a := R.last a), mul_ite, ite_and]
      split_ifs <;> simp_all
    · intro b _ hb
      have hf : R.last a ≠ b.val := fun he => hb (Subtype.ext he.symm)
      simp [hf]
    · simp
  · simp [ha]

theorem kernel_block {R : Record S A} (h : R.Preserves) (n p : ℕ) :
    (R.block n).kernel p = R.kernel p ^ (n + 1) := by
  induction n with
  | zero =>
    ext u v
    rw [pow_one, kernel, kernel, of_apply, of_apply]
    rw [← (Equiv.funUnique (Fin 1) A).symm.sum_comp]
    simp [block, Match]
  | succ n ih =>
    rw [pow_succ', ← ih]
    ext u v
    rw [Matrix.mul_apply, kernel, of_apply,
      ← (Fin.consEquiv (fun _ : Fin (n+2) => A)).sum_comp, Fintype.sum_prod_type]
    simp only [kernel, of_apply, sum_mul]
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Occ S p))) (t := (univ : Finset A))]
    refine sum_congr rfl fun a _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun z _ => (join_sum h u v a z).symm

end Record
end Mott
