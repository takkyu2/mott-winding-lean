module

public import Mott.Names

/-! # Disjoint simultaneous switches at ordered clock ticks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}


def Pairs.lift (D : Pairs ι E) (e : E ↪ U) : Pairs ι U where
  left i := e (D.left i)
  right i := e (D.right i)
  first := e.injective.comp D.first
  second := e.injective.comp D.second
  separate i j := e.injective.ne (D.separate i j)

theorem Pairs.lift_flip (D : Pairs ι E) (e : E ↪ U) (c : Toss ι) :
    ∀ z, (D.lift e).flip c (e z) = e (D.flip c z) := by
  refine D.cases_on ?_ ?_ ?_
  · intro i
    rw [show e (D.left i) = (D.lift e).left i from rfl,flip_left,flip_left]
    split <;> rfl
  · intro i
    rw [show e (D.right i) = (D.lift e).right i from rfl,flip_right,flip_right]
    split <;> rfl
  intro z hl hr
  rw [flip_other _ _ _ (fun i => e.injective.ne (hl i)) (fun i => e.injective.ne (hr i)),
    flip_other _ _ _ hl hr]

structure Stage (ι τ : Type) (p : ℕ) extends Pairs ι (τ × Fin p) where
  together : ∀ i, (left i).1 = (right i).1

namespace Stage
variable (D : Stage ι τ p) (c : Toss ι)

theorem phase (z : τ × Fin p) : (D.flip c z).1 = z.1 :=
  D.toPairs.flip_preserves c z D.together

def stepAt (t : τ) : Wiring p :=
  let g := fun a => (D.flip c (t,a)).2
  have h : Function.Involutive g := by
    intro a
    change (D.flip c (t,g a)).2 = _
    have ht : (t,g a) = D.flip c (t,a) := Prod.ext (D.phase c (t,a)).symm rfl
    rw [ht,D.flip_invol]
  ⟨g,g,h,h⟩

theorem step_apply (t : τ) (a : Fin p) :
    (t,D.stepAt c t a) = D.flip c (t,a) := Prod.ext (D.phase c (t,a)).symm rfl

theorem twice (t : τ) (a : Fin p) : D.stepAt c t (D.stepAt c t a) = a :=
  (D.stepAt c t).symm_apply_apply _

theorem step_xor (x : Toss ι) (t : τ) (a : Fin p) :
    D.stepAt (xorBits c x) t a = D.stepAt c t (D.stepAt x t a) := by
  change (D.flip (xorBits c x) (t,a)).2 = (D.flip c (t,D.stepAt x t a)).2
  rw [D.step_apply,D.flip_xor]

def reindex (D : Stage ι τ p) (e : τ ↪ γ) : Stage ι γ p where
  toPairs := D.toPairs.lift (Function.Embedding.prodMap e (Function.Embedding.refl _))
  together i := congrArg e (D.together i)

theorem reindex_apply (e : τ ↪ γ) (t : τ) :
    (D.reindex e).stepAt c (e t) = D.stepAt c t := by
  ext a : 1
  exact congrArg Prod.snd (D.lift_flip (Function.Embedding.prodMap e
    (Function.Embedding.refl _)) c (t,a))

theorem reindex_idle (e : τ ↪ γ) (l : γ) (hl : ∀ t, l ≠ e t) :
    (D.reindex e).stepAt c l = 1 := by
  ext a : 1
  have hf : (D.reindex e).flip c (l,a) = (l,a) :=
    Pairs.flip_other _ _ _ (fun i h => hl (D.left i).1 (congrArg (@Prod.fst γ (Fin p)) h))
      (fun i h => hl (D.right i).1 (congrArg (@Prod.fst γ (Fin p)) h))
  exact congrArg Prod.snd hf

end Stage

end Mott
