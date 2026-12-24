module

public import Mott.Picker

/-! # Exact independence for disjoint sets of inspected bits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M T a : ℕ} [DecidableEq ι]


def Localized (S : ι → Prop) (A : Toss ι → Prop) :=
  ∀ x y, (∀ i, S i → x i = y i) → A x → A y

omit [DecidableEq ι] in
theorem Localized.equiv {A : Toss ι → Prop} {S : ι → Prop} (h : Localized S A)
    {x y} (he : ∀ i, S i → x i = y i) : A x ↔ A y :=
  ⟨h x y he,h y x (fun i hi => (he i hi).symm)⟩

omit [DecidableEq ι] in
theorem Picker.localized (P : Picker ι τ) (e : γ → τ) (good : Toss γ → Prop) :
    Localized P.sees (fun c => ¬P.Extends e good c) :=
  fun _ _ h hn he => hn (P.extends_of he h)

namespace Coins
variable [Fintype ι] (C : Coins ι)

theorem independent_pair {A B : Toss ι → Prop} {S : ι → Prop}
    (ha : Localized S A) (hb : Localized (fun i => ¬S i) B) :
    C.law.event (fun x => A x ∧ B x) = C.law.event A * C.law.event B := by
  let U := univ.filter S
  have ha' (x) : C.avg U (fun z => flag (A z)) x = C.law.event A := by
    rw [avg,Weighted.event_flag]
    exact C.law.eval_congr fun y _ => congrArg flag (propext
      (ha.equiv (fun i hi => by simp [mix,U,hi])))
  have hb' : Ignores U (fun z => flag (B z)) := fun x y he =>
    congrArg flag (propext (hb.equiv fun i hi => he i (by simp [U,hi])))
  rw [Weighted.event_flag,Weighted.event_flag C.law B,← Weighted.eval_mul]
  have hf := C.avg_test U (fun z => flag (A z)) hb'
  simp only [ha'] at hf
  rw [hf]
  exact C.law.eval_congr fun x _ => by by_cases h : A x <;> simp [flag,h]

theorem independent_set (I : Finset γ) {S : γ → ι → Prop} {A : γ → Toss ι → Prop}
    (ha : ∀ j ∈ I, Localized (S j) (A j))
    (hb : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ∀ i, S j i → ¬S k i) :
    C.law.event (fun x => ∀ j ∈ I, A j x) = ∏ j ∈ I, C.law.event (A j) := by
  induction I using Finset.induction_on with
  | empty => simp [Weighted.event,Weighted.eval_const]
  | @insert j I hj ih =>
    have hs := subset_insert j I
    have hm := mem_insert_self j I
    have hl : Localized (fun i => ¬S j i) (fun x => ∀ k ∈ I, A k x) := by
      intro x y he h k hk
      apply ha k (hs hk) x y _ (h k hk)
      exact fun i hi => he i (fun hh => hb j hm k (hs hk) (by rintro rfl; contradiction) i hh hi)
    simp only [forall_mem_insert,prod_insert hj]
    rw [C.independent_pair (ha j hm) hl,ih (fun _ h => ha _ (hs h))
      (fun _ h _ g => hb _ (hs h) _ (hs g))]

theorem independent_upper {I : Finset γ} {S : γ → ι → Prop} {A : γ → Toss ι → Prop}
    (ha : ∀ j ∈ I, Localized (S j) (A j))
    (hb : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ∀ i, S j i → ¬S k i)
    {θ : ℝ} (ht : ∀ j ∈ I, C.law.event (A j) ≤ θ) :
    C.law.event (fun x => ∀ j ∈ I, A j x) ≤ θ^I.card := by
  rw [C.independent_set I ha hb,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Weighted.event_nonneg _ _) ht

end Coins
end Mott
