module

public import Mott.FluxEnergy

/-! # Independent switches on disjoint input pairs, followed by fixed wiring -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι α : Type}


structure Pairs (ι α : Type) where
  left : ι → α
  right : ι → α
  first : Function.Injective left
  second : Function.Injective right
  separate : ∀ i j, left i ≠ right j

namespace Pairs
variable (D : Pairs ι α) (x : Toss ι) (z : α)

def flip :=
  if hl : ∃ i, z = D.left i then
    if x hl.choose then D.right hl.choose else z
  else if hr : ∃ i, z = D.right i then
    if x hr.choose then D.left hr.choose else z
  else z

theorem flip_left (i : ι) : D.flip x (D.left i) = if x i then D.right i else D.left i := by
  have h : ∃ j, D.left i = D.left j := ⟨i,rfl⟩
  rw [flip,dite_eq_left h,D.first h.choose_spec.symm]

theorem flip_right (i : ι) : D.flip x (D.right i) = if x i then D.left i else D.right i := by
  have h : ∃ j, D.right i = D.right j := ⟨i,rfl⟩
  have hn : ¬∃ j, D.right i = D.left j := fun ⟨j,hj⟩ => D.separate j i hj.symm
  rw [flip,dite_eq_right hn,dite_eq_left h,D.second h.choose_spec.symm]

theorem flip_other (hl : ∀ i, z ≠ D.left i) (hr : ∀ i, z ≠ D.right i) :
    D.flip x z = z := by
  rw [flip,dite_eq_right (not_exists.mpr hl),dite_eq_right (not_exists.mpr hr)]

theorem cases_on {P : α → Prop}
    (hl : ∀ i, P (D.left i)) (hr : ∀ i, P (D.right i))
    (ho : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → P z) (z : α) : P z := by
  by_cases h : ∃ i, z = D.left i
  · obtain ⟨i,rfl⟩ := h; exact hl i
  by_cases h' : ∃ i, z = D.right i
  · obtain ⟨i,rfl⟩ := h'; exact hr i
  exact ho _ (not_exists.mp h) (not_exists.mp h')

theorem flip_invol : Function.Involutive (D.flip x) := by
  refine D.cases_on ?_ ?_ ?_
  · intro i
    cases h : x i <;> simp [D.flip_left,D.flip_right,h]
  · intro i
    cases h : x i <;> simp [D.flip_left,D.flip_right,h]
  intro z hl hr
  rw [D.flip_other x z hl hr,D.flip_other x z hl hr]

def swapSet : Perm α := ⟨D.flip x,D.flip x,D.flip_invol x,D.flip_invol x⟩

@[simp] theorem swapSet_apply : D.swapSet x z = D.flip x z := rfl

theorem flip_preserves {β : Type} {φ : α → β} (he : ∀ i, φ (D.left i) = φ (D.right i)) :
    φ (D.flip x z) = φ z := by
  revert z
  refine D.cases_on ?_ ?_ ?_
  · intro i; rw [D.flip_left]; split <;> simp [he]
  · intro i; rw [D.flip_right]; split <;> simp [he]
  intro z hl hr; rw [D.flip_other x z hl hr]

variable [DecidableEq ι] (g : Perm α)

omit [DecidableEq ι] in
theorem flip_away {i : ι} {x y : Toss ι} (he : Apart {i} x y) (z : α)
    (hl : z ≠ D.left i) (hr : z ≠ D.right i) : D.flip y z = D.flip x z := by
  revert z
  refine D.cases_on ?_ ?_ ?_
  · intro j hj _
    have h : j ≠ i := fun h => hj (congrArg _ h)
    rw [D.flip_left,D.flip_left,he _ (by simpa using h)]
  · intro j _ hj
    have h : j ≠ i := fun h => hj (congrArg _ h)
    rw [D.flip_right,D.flip_right,he _ (by simpa using h)]
  intro z hl hr _ _
  rw [D.flip_other y z hl hr,D.flip_other x z hl hr]

def network : Switches ι α where
  run x := g * D.swapSet x
  left := D.left
  right := D.right
  toggle i x y he hi := by
    constructor
    · cases hx : x i <;> cases hy : y i <;>
        simp_all only [Perm.mul_apply,swapSet_apply,flip_left,flip_right,Bool.false_eq_true,
          ite_false,ite_true,not_true_eq_false,ne_eq]
    · cases hx : x i <;> cases hy : y i <;>
        simp_all only [Perm.mul_apply,swapSet_apply,flip_left,flip_right,Bool.false_eq_true,
          ite_false,ite_true,not_true_eq_false,ne_eq]
    exact fun z hz hw => congrArg g (D.flip_away he z hz hw)

theorem built : (D.network g).Built := by
  refine ⟨D.first,D.second,D.separate,?_,?_⟩
  · intro i
    refine ⟨g (D.left i),g (D.right i),?_,?_⟩
    · intro x; cases h : x i <;> simp [h,network,Perm.mul_apply,swapSet_apply,D.flip_left]
    intro x; cases h : x i <;> simp [h,network,Perm.mul_apply,swapSet_apply,D.flip_right]
  intro z hl hr x y
  exact congrArg g ((D.flip_other x z hl hr).trans (D.flip_other y z hl hr).symm)

end Pairs
end Mott
