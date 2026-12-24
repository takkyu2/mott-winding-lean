module

public import Mott.Winding

/-! # Inversion of the cubic torus with signed nearest-neighbour bonds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Tags
set_option synthInstance.maxSize 512

variable {L : ℕ}

theorem rot_rev (a : Fin L) : finRotate L (finRotate L a).rev = a.rev := by
  have h := rotate_lift a
  have h' := rotate_lift (finRotate L a).rev
  apply Fin.ext
  rw [Fin.val_rev] at h' ⊢
  split_ifs at * <;> omega

def spaceInv (L : ℕ) : Perm (Site L) :=
  Function.Involutive.toPerm (fun x i => (x i).rev)
    (fun x => funext fun i => (x i).rev_rev)

theorem inv_ahead (x : Site L) (i : Axis) :
    Mott.ahead (spaceInv L (Mott.ahead x i)) i = spaceInv L x := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Mott.ahead,Function.update_self]
    change finRotate L (Function.update x i (finRotate L (x i)) i).rev = (x i).rev
    rw [Function.update_self,rot_rev]
  rw [Mott.ahead,Function.update_of_ne h]
  change (Mott.ahead x i j).rev = (x j).rev
  rw [Mott.ahead,Function.update_of_ne h]

def invert (e : Edge L) : Edge L := (spaceInv L (Mott.ahead e.1 e.2.1), e.2.1, !e.2.2)

theorem inv_inv_edge : Function.Involutive (invert (L := L)) := by
  rintro ⟨x,i,w⟩
  simp only [invert,inv_ahead,Bool.not_not]
  have h : spaceInv L (spaceInv L x) = x := funext fun j => (x j).rev_rev
  rw [h]

def edgeInv (L : ℕ) := Function.Involutive.toPerm (invert (L := L)) inv_inv_edge

theorem inv_src (e : Edge L) : src (edgeInv L e) = spaceInv L (src e) := by
  change src (invert e) = _
  rcases e with ⟨x,i,w⟩
  cases w <;> simp [src,invert,inv_ahead]

theorem inv_dst (e : Edge L) : dst (edgeInv L e) = spaceInv L (dst e) := by
  change dst (invert e) = _
  rcases e with ⟨x,i,w⟩
  cases w <;> simp [dst,invert,inv_ahead]

theorem inv_step (e : Edge L) (i : Axis) : step (edgeInv L e) i = -step e i := by
  change step (invert e) i = _
  rcases e with ⟨x,j,w⟩
  by_cases h : j = i <;> cases w <;> simp [step,invert,h]

end Mott.Wind.Tags
