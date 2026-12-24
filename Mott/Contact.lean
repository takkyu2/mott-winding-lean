module

public import Mott.Chart
public import Mott.Pairs

/-! # Simultaneous exchange of arrival assignments
Any disjoint family of input pairs with the same time and destination gives
independent fair switches conditional on the draw and the remaining wiring. -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {p n m : ℕ}

variable {S : Type} [Fintype S] [DecidableEq S] {K : ℕ} {hp : p ≤ K}
  {z : Film S K n m} {π : Reel p n m}


variable {ι : Type} {D : Chart hp z}

structure Contacts (ι : Type) (D : Chart hp z) extends Pairs ι (Port p n m) where
  simultaneous : ∀ i, (left i).1 = (right i).1
  meeting : ∀ i, D.dest (left i) = D.dest (right i)

namespace Contacts
variable (G : Contacts ι D) (x : Toss ι)

theorem stamp (a : Port p n m) : (G.flip x a).1 = a.1 :=
  G.toPairs.flip_preserves x a (φ := Prod.fst) G.simultaneous

theorem arrival (a : Port p n m) : D.dest (G.flip x a) = D.dest a :=
  G.toPairs.flip_preserves x a G.meeting

def inside (t : Stamp n m) : Wiring p :=
  let f := fun a => (G.flip x (t,a)).2
  have h : Function.Involutive f := by
    intro a
    have he : (t,f a) = G.flip x (t,a) := Prod.ext (G.stamp x (t,a)).symm rfl
    change (G.flip x (t,f a)).2 = _
    rw [he,G.flip_invol x _]
  ⟨f,f,h,h⟩

def replace (π : Reel p n m) : Reel p n m :=
  fun j i => π j i * G.inside x (j,i)

theorem replace_twice : Function.Involutive (G.replace x) := by
  intro π
  funext j i
  ext a : 1
  exact congrArg (π j i) ((G.inside x (j,i)).symm_apply_apply a)

def relabel : Perm (Reel p n m) :=
  ⟨G.replace x,G.replace x,G.replace_twice x,G.replace_twice x⟩

theorem change_dial (π : Reel p n m) :
    dial (G.replace x π) = dial π * G.swapSet x := by
  ext a : 1
  obtain ⟨⟨j,i⟩,k⟩ := a
  let t := (j,i)
  have he : G.flip x (t,k) = (t,G.inside x t k) := Prod.ext (G.stamp x (t,k)) rfl
  rw [Perm.mul_apply,G.swapSet_apply,he]
  rfl

theorem change_follows (h : D.Follows π) : D.Follows (G.replace x π) := by
  intro a
  rw [G.change_dial,Perm.mul_apply,h,G.swapSet_apply,G.arrival]

theorem invariant (π : Reel p n m) : (spool hp z).w (G.replace x π) = (spool hp z).w π := by
  have he : D.Follows (G.replace x π) ↔ D.Follows π :=
    ⟨fun h => G.replace_twice x π ▸ G.change_follows x h,G.change_follows x⟩
  simp only [D.spool_weight,he]

theorem rewire (f : Reel p n m → ℝ) :
    (spool hp z).eval (fun π => f (G.replace x π)) = (spool hp z).eval f := by
  change (∑ π : Reel p n m, (spool hp z).w π * f (G.replace x π)) =
    ∑ π, (spool hp z).w π * f π
  conv_rhs => rw [← Equiv.sum_comp (G.relabel x)]
  exact sum_congr rfl fun π _ => congrArg (· * f (G.replace x π)) (G.invariant x π).symm

variable [DecidableEq ι]

def circuit (π : Reel p n m) := G.network (dial π)

theorem circuit_run (π : Reel p n m) :
    (G.circuit π).run x = dial (G.replace x π) := (G.change_dial x π).symm

theorem at_section (π : Reel p n m) :
    SectionOf ((G.circuit π).run x) (turn (G.replace x π)) (sectionAt (0,0)) := by
  rw [G.circuit_run]; exact dial_section _

theorem coin_law [Fintype ι] (C : Coins ι) (f : Reel p n m → ℝ) :
    (spool hp z).eval (fun π => C.law.eval (fun y => f (G.replace y π))) =
      (spool hp z).eval f := by
  rw [← C.law.eval_fixed C.total (f := fun y => (spool hp z).eval (fun π =>
    f (G.replace y π))) (fun y _ => G.rewire y f)]
  simp only [Weighted.eval,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun π _ => mul_left_comm _ _ _

end Contacts
end Mott
