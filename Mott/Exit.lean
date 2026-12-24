module

public import Mott.Bootstrap

/-! # Strictly positive hitting times in the public formulation -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {α : Type} {f g : Perm α} {P T E : Finset α} {i j x y a b : α}


/-- First strictly positive visit, allowing return to the starting pin. -/
def hitsExit {α : Type} (f : Perm α) (P : Finset α) (j : α) (B : α → Prop) :=
  ∃ n : ℕ, (f^(n+1)) j ∈ P ∧ B ((f^(n+1)) j) ∧
    ∀ m : ℕ, m < n → (f^(m+1)) j ∉ P

def switchProb {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Bool → ℝ)
    (A : (ι → Bool) → Prop) : ℝ :=
  ∑ x : ι → Bool, (∏ i, p i (x i)) * (if A x then 1 else 0)

theorem Arc.length (h : Arc f P i x) :
    ∃ n : ℕ, (f^n) i = x ∧ ∀ m : ℕ, m < n → (f^(m+1)) i ∉ P := by
  induction h with
  | start hi => exact ⟨0,rfl,by simp⟩
  | @pass y _ hy ih =>
    obtain ⟨n,rfl,h⟩ := ih
    refine ⟨n+1, by rw [pow_succ',Perm.mul_apply],?_⟩
    intro m hm
    rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with h'|h'
    · rw [h',pow_succ',Perm.mul_apply]; exact hy
    exact h _ h'

theorem arc_power (hi : i ∈ P) (n : ℕ)
    (h : ∀ m : ℕ, m < n → (f^(m+1)) i ∉ P) : Arc f P i ((f^n) i) := by
  induction n with
  | zero => exact .start hi
  | succ n ih =>
    have he := h n (Nat.lt_succ_self n)
    rw [pow_succ',Perm.mul_apply] at he ⊢
    exact (ih fun m hm => h m (Nat.lt_succ_of_lt hm)).pass he

theorem hitsExit_iff [Finite α] (hi : i ∈ P) (f : Perm α) (B : α → Prop) :
    hitsExit f P i B ↔ B (nextPin f P i) := by
  have ha := next_arrival f hi
  constructor
  · rintro ⟨n,hp,hb,h⟩
    have har : Arrival f P i ((f^(n+1)) i) := by
      refine ⟨hp,?_⟩
      rw [pow_succ',Perm.mul_apply,symm_apply_apply]
      exact arc_power hi n h
    rwa [ha.unique har]
  intro h
  obtain ⟨n,he,hh⟩ := ha.2.length
  refine ⟨n,?_,?_,hh⟩ <;> rw [pow_succ',Perm.mul_apply,he,apply_symm_apply]
  · exact ha.1
  exact h

/-- Fixed wiring with possible feedback. Every pin may have a different exit set. -/
theorem joint_exits {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α]
    (p : ι → Bool → ℝ) (hp : ∀ i b, 0 < p i b) (h1 : ∀ i, p i false + p i true = 1)
    (f : (ι → Bool) → Perm α) (a b : ι → α)
    (hs : ∀ i (x y : ι → Bool), (∀ k, k ≠ i → x k = y k) → x i ≠ y i →
      f y (a i) = f x (b i) ∧ f y (b i) = f x (a i) ∧
        ∀ z, z ≠ a i → z ≠ b i → f y z = f x z)
    (P : Finset α) (B : α → α → Prop) :
    switchProb p (fun x => ∀ j ∈ P, hitsExit (f x) P j (B j)) ^ 4 ≤
      ∏ j ∈ P, switchProb p (fun x => hitsExit (f x) P j (B j)) := by
  let C : Coins ι := ⟨p,hp,fun i => by simpa only [Fintype.sum_bool,add_comm] using h1 i⟩
  let D : Switches ι α := ⟨f,a,b,fun i x y h hi => by
    obtain ⟨h₁,h₂,h₃⟩ := hs i x y (fun k hk => h k (by simpa using hk)) hi
    exact ⟨h₁,h₂,h₃⟩⟩
  have he (x) (j) (hj : j ∈ P) : hitsExit (f x) P j (B j) ↔
      B j (nextPin (D.run x) P j) := hitsExit_iff hj _ _
  have ha (x) : (∀ j ∈ P, hitsExit (f x) P j (B j)) ↔
      (∀ j ∈ P, B j (nextPin (D.run x) P j)) :=
    ⟨fun h j hj => (he x j hj).mp (h j hj), fun h j hj => (he x j hj).mpr (h j hj)⟩
  simp only [ha]
  refine (D.joint C P B).trans_eq (prod_congr rfl fun j hj => ?_)
  simp only [fun x => he x j hj]
  rfl

end Mott
