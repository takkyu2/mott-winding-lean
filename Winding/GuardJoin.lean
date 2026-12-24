module

public import Winding.GuardPass

/-! # A single weight combining all chart tests with the section mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots Shell Probe
variable {H L b k m : ℕ} {ℓ : Layout H} {X Y x y : Point} {A E : Point → Prop}
  {U : Finset Point} {C : ℝ} {anchor : Prop}
variable {α : Type} [Fintype α] {K : Point → Finset α} {F : Finset α → Point → Prop}
  {T V : Finset α}
variable {As : Bridge.Index ℓ.b → Point → Prop}
  {Es : Bridge.Index ℓ.b → Finset α → Point → Prop}
  {loc : Bridge.Index ℓ.b → Point} {Ks : Bridge.Index ℓ.b → Point → Finset α}
  {t : Bridge.Index ℓ.b}
  {ρ : α → ℝ} {δ : ℝ} {v : Finset α → ℝ}

variable {P : Prop}

inductive Entry (ℓ : Layout H) (m : ℕ) (P : Prop) (loc : Bridge.Index ℓ.b → Point)
    (Es : Bridge.Index ℓ.b → Finset α → Point → Prop) (δ : ℝ) (ρ : α → ℝ) :
    (Finset α → ℝ) → Prop
  | fixed : Entry ℓ m P loc Es δ ρ (fun _ => flag P)
  | mass : Entry ℓ m P loc Es δ ρ (withMass δ ρ)
  | chart (t : Bridge.Index ℓ.b) {f : (Point → Prop) → ℝ}
      (ht : Test ℓ m (loc t) (t = 0) f) : Entry ℓ m P loc Es δ ρ (fun T => f (Es t T))

def weight (ℓ : Layout H) (m : ℕ) (P : Prop) (loc : Bridge.Index ℓ.b → Point)
    (Es : Bridge.Index ℓ.b → Finset α → Point → Prop) (δ : ℝ) (ρ : α → ℝ) :=
  envelope {v | Entry ℓ m P loc Es δ ρ v}

omit [Fintype α] in
theorem entries (ℓ : Layout H) (m : ℕ) (P : Prop) (loc : Bridge.Index ℓ.b → Point)
    (Es : Bridge.Index ℓ.b → Finset α → Point → Prop) (δ : ℝ) (ρ : α → ℝ) :
    {v | Entry ℓ m P loc Es δ ρ v}.Nonempty := ⟨_,Entry.fixed⟩

omit [Fintype α] in
theorem entry_pos : ∀ v ∈ {v | Entry ℓ m P loc Es δ ρ v}, ∀ T, 0 ≤ v T := by
  intro v hv T
  change Entry ℓ m P loc Es δ ρ v at hv
  cases hv with
  | fixed => exact flag_nonneg _
  | mass => exact ramp_pos _ _
  | chart _ h => exact h.nonneg _

omit [Fintype α] in
theorem nonneg (T : Finset α) : 0 ≤ weight ℓ m P loc Es δ ρ T :=
  le_envelope (entries _ _ _ _ _ _ _) fun _ h => entry_pos _ h _

omit [Fintype α] in
theorem upper (hv : Entry ℓ m P loc Es δ ρ v) (T : Finset α) :
    weight ℓ m P loc Es δ ρ T ≤ v T :=
  envelope_le entry_pos hv _

omit [Fintype α] in
theorem high (T : Finset α) : weight ℓ m P loc Es δ ρ T ≤ 1 :=
  (upper .fixed T).trans (flag_unit _).2

omit [Fintype α] in
theorem active (h : weight ℓ m P loc Es δ ρ T ≠ 0) :
    P ∧ ∀ t, pass ℓ m (loc t) (t = 0) (Es t T) := by
  have hf (v) (hv : Entry ℓ m P loc Es δ ρ v) := lt_of_lt_of_le
    (lt_of_le_of_ne (nonneg T) (Ne.symm h)) (upper hv T)
  refine ⟨?_,fun t => pass_of (fun f ht => (hf _ (.chart t ht)).ne')⟩
  by_contra hn
  have := hf _ .fixed
  rw [flag_zero hn] at this
  exact lt_irrefl _ this

end Mott.Wind.Guard
