module

public import Mott.Opening
public import Mott.Constrained
public import Mott.SplitJoin

/-! # A local interchange of the outgoing labels at two singly occupied sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

def resident (u : Occ S p) (x : S) :=
  if h : 0 < number u x then (frame u).symm ⟨x,⟨0,h⟩⟩ else 0

omit [DecidableEq S] in
theorem place_resident (hx : number u x = 1) : place u (resident u x) = x := by
  have hp : 0 < number u x := by omega
  rw [resident,dite_eq_left hp,place]
  exact congrArg Sigma.fst ((frame u).apply_symm_apply ⟨x,⟨0,hp⟩⟩)

omit [DecidableEq S] in
theorem resident_place (hx : number u x = 1) {i : Fin p} :
    place u i = x ↔ i = resident u x := by
  refine ⟨?_,fun he => he ▸ place_resident hx⟩
  intro hi
  obtain ⟨⟨y,j⟩,rfl⟩ := (frame u).symm.surjective i
  simp only [place,apply_symm_apply] at hi
  subst y
  rw [resident,dite_eq_left (show 0 < number u x by omega)]
  congr 2
  exact Fin.ext (by simp; omega)

structure Parcel (S : Type) where
  region : Finset S
  left : S
  right : S
  first : left ∈ region
  second : right ∈ region

abbrev PathsIn (S : Type) (T : ℕ) := (Fin T → S) × (Fin T → S)

namespace Parcel
variable {D E : Parcel S} {d : PathsIn S T} {z : Strip S p T} {i : Fin p}

def Ends (D : Parcel S) (x : S) := x = D.left ∨ x = D.right
def Active (D : Parcel S) (u : Occ S p) :=
  number u D.left = 1 ∧ number u D.right = 1 ∧ D.left ≠ D.right

omit [Fintype S] [DecidableEq S] in
theorem contained (hx : D.Ends x) : x ∈ D.region := by
  rcases hx with rfl|rfl
  · exact D.first
  exact D.second

omit [DecidableEq S] in
theorem Active.ne (h : D.Active u) : resident u D.left ≠ resident u D.right := by
  intro e
  exact h.2.2 ((place_resident h.1).symm.trans
    ((congrArg (place u) e).trans (place_resident h.2.1)))

def op (D : Parcel S) (u : Occ S p) : Wiring p :=
  if D.Active u then swap (resident u D.left) (resident u D.right) else 1

def act (D : Parcel S) (q : Tip S p) : Tip S p := (q.1,q.2 * D.op q.1)

omit [DecidableEq S] in
theorem op_same (h : ¬D.Ends (place u i)) : D.op u i = i := by
  rw [op]
  split
  next ha =>
    exact swap_apply_of_ne_of_ne (fun he => h (.inl ((resident_place ha.1).mpr he)))
      (fun he => h (.inr ((resident_place ha.2.1).mpr he)))
  rfl

omit [DecidableEq S] in
theorem op_out (h : place u i ∉ D.region) : D.op u i = i :=
  op_same fun he => h (contained he)

omit [DecidableEq S] in
theorem op_in (h : place u i ∈ D.region) : place u (D.op u i) ∈ D.region := by
  by_contra he
  rw [(D.op u).injective (op_out he)] at he
  exact he h

omit [DecidableEq S] in
theorem act_rev (D : Parcel S) : Function.Involutive (D.act (p := p)) := by
  rintro ⟨u,σ⟩
  simp only [act,mul_assoc,op]
  split <;> simp

omit [DecidableEq S] in
theorem act_commute (h : Disjoint D.region E.region) :
    Function.Commute (D.act (p := p)) E.act := by
  rintro ⟨u,σ⟩
  simp only [act,mul_assoc]
  congr 2
  ext i
  simp only [Perm.mul_apply]
  by_cases hi : place u i ∈ D.region
  · rw [op_out (D := E) (disjoint_left.mp h hi),op_out (D := E) (disjoint_left.mp h (op_in hi))]
  rw [op_out hi]
  by_cases hj : place u i ∈ E.region
  · rw [op_out (D := D) (disjoint_right.mp h (op_in hj))]
  rw [op_out hj,op_out hi]

def menu (D : Parcel S) (T : ℕ) : Finset (PathsIn S T) :=
  Steps.tracks T D.region D.left D.right ×ˢ Steps.tracks T D.region D.right D.left

@[simp] theorem mem_menu :
    d ∈ D.menu T ↔ ((∀ j, d.1 j ∈ D.region) ∧ Steps.finish D.left d.1 = D.right) ∧
      ((∀ j, d.2 j ∈ D.region) ∧ Steps.finish D.right d.2 = D.left) := by
  simp [menu]

end Parcel
end Mott
