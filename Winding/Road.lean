module

public import Winding.Envelope

/-! # Minimum-cost walks with a terminal price and minimal length -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Road
open Probe
set_option synthInstance.maxSize 512

variable {α X : Type} [Fintype α] [Fintype X]
  {G : X → X → Prop} {q a : X → ℕ} {m n i j k : ℕ} {x y : X}
  {A T : Finset α} {f : Perm α} {u : ℕ → X}


inductive Visit (G : X → X → Prop) (q a : X → ℕ) (m : ℕ) : X → ℕ → ℕ → Prop
  | stop (x : X) : Visit G q a m x 0 (a x)
  | step {x y : X} {n b : ℕ} (he : G x y) (hv : Visit G q a m y n b) :
      Visit G q a m x (n+1) (m*q x + b)

omit [Fintype X] in
variable (G q a m x) in
theorem possible_stop : ∃ t n, Visit G q a m x n t := ⟨a x,0,.stop x⟩

def level (G : X → X → Prop) (q a : X → ℕ) (m : ℕ) (x : X) :=
  Nat.find (possible_stop G q a m x)

omit [Fintype X] in
variable (G q a m x) in
theorem attain : ∃ n, Visit G q a m x n (level G q a m x) :=
  Nat.find_spec (possible_stop G q a m x)

def length (G : X → X → Prop) (q a : X → ℕ) (m : ℕ) (x : X) :=
  Nat.find (attain G q a m x)

section
omit [Fintype X]
variable (G q a m x) in
theorem shortest : Visit G q a m x (length G q a m x) (level G q a m x) :=
  Nat.find_spec (attain G q a m x)

theorem Visit.lower {t : ℕ} (h : Visit G q a m x n t) : level G q a m x ≤ t :=
  Nat.find_min' (possible_stop G q a m x) ⟨_,h⟩

theorem Visit.longer {t : ℕ} (h : Visit G q a m x n t) (he : t = level G q a m x) :
    length G q a m x ≤ n :=
  Nat.find_min' (attain G q a m x) (he ▸ h)

variable (G q a m x) in
theorem ceiling : level G q a m x ≤ a x := (Visit.stop x).lower

variable (q a m) in
theorem one_step (he : G x y) : level G q a m x ≤ m*q x + level G q a m y :=
  (Visit.step he (shortest G q a m y)).lower

theorem along_shortest {t : ℕ} (hv : Visit G q a m x n t)
    (hl : n = length G q a m x) (ht : t = level G q a m x) :
    ∃ u : ℕ → X, u 0 = x ∧ a (u n) = level G q a m (u n) ∧
      ∀ i < n, G (u i) (u (i+1)) ∧
        level G q a m (u i) = m*q (u i) + level G q a m (u (i+1)) ∧
        length G q a m (u i) = length G q a m (u (i+1)) + 1 := by
  induction hv with
  | stop x => exact ⟨fun _ => x,rfl,ht,fun _ h => False.elim (by omega)⟩
  | @step x y n b he hv ih =>
    have hb : b = level G q a m y := by
      have := hv.lower
      have := one_step q a m he
      omega
    have hn : n = length G q a m y := by
      have := hv.longer hb
      have := (Visit.step he (shortest G q a m y)).longer (by rw [← hb,ht])
      omega
    obtain ⟨u,hu,ha,hw⟩ := ih hn hb
    let v := fun i : ℕ => Nat.casesOn (motive := fun _ => X) i x (fun j => u j)
    refine ⟨v,rfl,ha,?_⟩
    rintro (_|i) hi
    · change G x (u 0) ∧ level G q a m x = m*q x + level G q a m (u 0) ∧
        length G q a m x = length G q a m (u 0) + 1
      rw [hu,← hb,ht,← hn,hl]
      exact ⟨he,rfl,rfl⟩
    exact hw i (by omega)

structure Reduced (G : X → X → Prop) (u : ℕ → X) (n : ℕ) : Prop where
  moves : ∀ i < n, G (u i) (u (i+1))
  skips : ∀ i j, i+1 < j → j ≤ n → ¬ G (u i) (u j)

def toll (q : X → ℕ) (u : ℕ → X) (n : ℕ) := ∑ i ∈ range n, q (u i)

theorem route (G : X → X → Prop) (q a : X → ℕ) (m : ℕ) (x : X) :
    ∃ (u : ℕ → X) (n : ℕ), u 0 = x ∧ Reduced G u n ∧
      level G q a m x = m*toll q u n + a (u n) := by
  obtain ⟨u,hu,hx,hw⟩ := along_shortest (shortest G q a m x) rfl rfl
  let n := length G q a m x
  let H := fun i => level G q a m (u i)
  let D := fun i => length G q a m (u i)
  have hi (i j : ℕ) (hh : i ≤ j) (hj : j ≤ n) :
      H j ≤ H i ∧ D i + i = D j + j := by
    induction j, hh using Nat.le_induction with
    | base => exact ⟨le_rfl,rfl⟩
    | succ j hj' ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have ha : H j = m*q (u j) + H (j+1) := (hw j hj).2.1
      have hb : D j = D (j+1) + 1 := (hw j hj).2.2
      omega
  refine ⟨u,n,hu,⟨fun i h => (hw i h).1,?_⟩,?_⟩
  · intro i j hij hj he
    have hh := hi (i+1) j hij.le hj
    have ha : H i = m*q (u i) + H (i+1) := (hw i (by omega)).2.1
    have hb : D i = D (i+1) + 1 := (hw i (by omega)).2.2
    have hc : H i ≤ m*q (u i) + H j := one_step q a m he
    have h₀ : m*q (u i) + H j = H i := by omega
    have h' : D i ≤ D j + 1 := (Visit.step he (shortest G q a m (u j))).longer h₀
    omega
  have hs (j) (hj : j ≤ n) : level G q a m x = m * toll q u j + H j := by
    induction j with
    | zero => simp [toll,H,hu]
    | succ j ih =>
      have ha : H j = m*q (u j) + H (j+1) := (hw j hj).2.1
      rw [ih (by omega),ha,toll,toll,sum_range_succ,mul_add,add_assoc]
  rw [hs n le_rfl,hx]

end
end Mott.Wind.Road
