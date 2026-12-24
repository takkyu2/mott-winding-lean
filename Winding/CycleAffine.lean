module

public import Winding.CycleDet

/-! # Multiaffinity extends the cycle determinant to arbitrary weights -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α R : Type} [Fintype α] [CommRing R] {f : Perm α} {w : α → R} {A : Finset α}

open Function

theorem det_affine (f : Perm α) (w : α → R) (x : α) :
    (transition f w).det =
      (1 - w x) * (transition f (update w x 0)).det +
        w x * (transition f (update w x 1)).det := by
  let P := fun r : R => transition f (update w x r)
  let M := transition f w
  have hm (r : R) : M.updateRow x (P r x) = P r := by
    ext u v
    by_cases hu : u = x
    · subst u
      rw [updateRow_self]
    rw [updateRow_ne hu]
    simp only [P,M,transition,of_apply,update_of_ne hu]
  have ht : (1 - w x) • P 0 x + w x • P 1 x = M x := by
    funext y
    simp only [P,M,transition,of_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,update_self]
    split_ifs <;> ring
  have he := det_updateRow_add M x ((1-w x) • P 0 x) (w x • P 1 x)
  rw [ht,updateRow_eq_self,det_updateRow_smul,det_updateRow_smul,hm,hm] at he
  exact he

theorem factors_update (f : Perm α) (w : α → R) (x : α) (r : R) :
    factors f (update w x r) = (1 - r * ∏ y ∈ (loop f x).erase x, w y) *
      ∏ A ∈ (loops f).erase (loop f x), (1 - ∏ y ∈ A, w y) := by
  rw [factors,← mul_prod_erase _ _ (listed f x),← mul_prod_erase _ _ (own f x),update_self]
  refine congrArg₂ (· * ·) (congrArg (1 - ·) (congrArg (r * ·) ?_)) ?_
  · exact prod_congr rfl fun _ hy => update_of_ne (mem_erase.mp hy).1 _ _
  refine prod_congr rfl fun A ha => congrArg (1 - ·) (prod_congr rfl fun y hy => ?_)
  have hn : y ≠ x := by
    rintro rfl
    exact (mem_erase.mp ha).1 (identify (mem_erase.mp ha).2 hy).symm
  rw [update_of_ne hn]

theorem factors_affine (f : Perm α) (w : α → R) (x : α) :
    factors f w = (1 - w x) * factors f (update w x 0) +
        w x * factors f (update w x 1) := by
  have he := factors_update f w x (w x)
  rw [update_eq_self] at he
  rw [he,factors_update,factors_update]
  ring

theorem det_transition (f : Perm α) (w : α → R) :
    (transition f w).det = factors f w := by
  suffices h : ∀ s : Finset α, ∀ v : α → R, (∀ y ∉ s, v y = 0 ∨ v y = 1) →
      (transition f v).det = factors f v from h univ w (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun v hv => det_boolean f fun y => hv y (notMem_empty y)
  | @insert x s _ ih =>
    intro v hv
    have hu (r : R) (hr : r = 0 ∨ r = 1) :=
      ih (update v x r) (by
        intro y hy
        by_cases hh : y = x
        · simpa only [hh,update_self] using hr
        rw [update_of_ne hh]
        exact hv y (by simp [hh,hy]))
    rw [det_affine f v x,factors_affine f v x,hu 0 (.inl rfl),hu 1 (.inr rfl)]

end Mott.Wind.Probe
