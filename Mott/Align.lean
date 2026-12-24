module

public import Mott.Endpoints

/-! # Conditional reorientation to zero net exchange without reweighting -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]


variable {ι α : Type}

def xorBits (c x : Toss ι) : Toss ι := fun i => Bool.xor (c i) (x i)

theorem xor_twice (c : Toss ι) : Function.Involutive (xorBits c) := by
  intro x; funext i; unfold xorBits; cases c i <;> cases x i <;> rfl

theorem Pairs.flip_xor (D : Pairs ι α) (c x : Toss ι) :
    ∀ z, D.flip (xorBits c x) z = D.flip c (D.flip x z) := by
  refine D.cases_on ?_ ?_ ?_
  · intro i
    cases hc : c i <;> cases hx : x i <;> simp [D.flip_left,D.flip_right,xorBits,hc,hx]
  · intro i
    cases hc : c i <;> cases hx : x i <;> simp [D.flip_left,D.flip_right,xorBits,hc,hx]
  intro z hl hr; rw [D.flip_other _ z hl hr,D.flip_other _ z hl hr,D.flip_other _ z hl hr]

theorem fair_xor [DecidableEq ι] [Fintype ι] (c : Toss ι) (f : Toss ι → ℝ) :
    (fair ι).law.eval (fun x => f (xorBits c x)) = (fair ι).law.eval f := by
  let e : Perm (Toss ι) := ⟨xorBits c,xorBits c,xor_twice c,xor_twice c⟩
  exact Equiv.sum_comp e (fun x => (fair ι).law.w x * f x)

omit [NeZero K] in
theorem Contacts.replace_xor {S : Type} [Fintype S] [DecidableEq S] {hp : p ≤ K}
    {z : Film S K n m} {D : Chart hp z} (G : Contacts ι D) (c x : Toss ι) (π : Reel p n m) :
    G.replace (xorBits c x) π = G.replace x (G.replace c π) := by
  funext l k
  ext a : 1
  let t := (l,k)
  have he : (t,G.inside x t a) = G.flip x (t,a) := Prod.ext (G.stamp x (t,a)).symm rfl
  change π l k (G.flip (xorBits c x) (t,a)).2 = π l k (G.flip c (t,G.inside x t a)).2
  rw [G.flip_xor,he]

namespace Book
variable (B : Book τ L K n m p d) [NeZero p] {π : Reel p n m}

def orient (π : Reel p n m) : Toss B.Mark :=
  fun i => decide (B.exitAt π i (B.left i) ≠ (B.path i).x)

def straight (π : Reel p n m) := B.contacts.replace (B.orient π) π

structure Aligned (π : Reel p n m) : Prop where
  follows : B.chart.Follows π
  straight : ∀ i s, B.Input i s → B.exitAt π i s = B.chart.site s

theorem aligned (hπ : B.chart.Follows π) : B.Aligned (B.straight π) := by
  refine ⟨B.contacts.change_follows _ hπ,?_⟩
  intro i s hi
  rw [straight,B.exit_flip hπ _ hi]
  have hl : B.contacts.flip (B.orient π) (B.left i) =
      if B.orient π i then B.right i else B.left i :=
    B.contacts.flip_left _ i
  have hr : B.contacts.flip (B.orient π) (B.right i) =
      if B.orient π i then B.left i else B.right i :=
    B.contacts.flip_right _ i
  rcases B.exchange_dichotomy hπ i with h|h <;> rcases hi with h'|h' <;>
    rw [h'] <;> simp [hl,hr,orient,h.1,h.2,(B.valid i).diff.symm]

variable [Fintype τ] [DecidableEq τ]

theorem align_law (f : Reel p n m → ℝ) :
    (spool B.slots B.z).eval (fun π =>
      (fair B.Mark).law.eval (fun c => f (B.contacts.replace c (B.straight π)))) =
      (spool B.slots B.z).eval f := by
  refine Eq.trans ?_ (B.contacts.coin_law (fair B.Mark) f)
  refine Weighted.eval_congr _ fun π _ => ?_
  simp only [straight,← Contacts.replace_xor]
  exact fair_xor (B.orient π) (fun c => f (B.contacts.replace c π))

end Book
end Mott
