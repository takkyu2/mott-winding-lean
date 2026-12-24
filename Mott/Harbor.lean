module

public import Mott.Avoidance

/-! # A fixed small reservoir and a second one containing an entire node -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

variable {ε q δ : ℝ}

variable {V : Finset Point}


def Layout.occupied (ℓ : Layout H) (A : Point → Prop) := ∃ X, ℓ.useful A X

def hub (ℓ : Layout H) (A : Point → Prop) : Point :=
  if h : ℓ.occupied A then parent (ℓ.b^ℓ.n) h.choose else ℓ.o

def basin (ℓ : Layout H) (A : Point → Prop) :=
  tiles (ℓ.b^ℓ.n) (hub ℓ A)

theorem Layout.occupied.active (h : ℓ.occupied A) :
    spine ℓ.b ℓ.d ℓ.o (ready ℓ.b A) ℓ.n (hub ℓ A) := by
  rw [hub,dite_eq_left h]
  have hh := (spine_zero.mpr h.choose_spec).up ℓ.base_pos
    (show ℓ.n ≤ ℓ.d - 0 by simpa using ℓ.height)
  simpa using hh

theorem Layout.occupied.choice (h : ℓ.occupied A) :
    ∃ U, Seed ℓ A U ∧ U ⊆ basin ℓ A := by
  let G := ready ℓ.b A
  have hg : Layered ℓ.b ℓ.d G :=
    fun _ _ _ h => (one_hole h).trans (by decide)
  obtain ⟨U,hU,he,hv,ha⟩ := (hg.spine ℓ.base_pos ℓ.o).binary ℓ.scale.wide ℓ.height h.active
  exact ⟨U,⟨hU,he,fun X hX => spine_zero.mp (ha X hX)⟩,hv⟩

def reservoir (ℓ : Layout H) (A : Point → Prop) :=
  if h : ℓ.occupied A then h.choice.choose else ∅

theorem Layout.occupied.seed (h : ℓ.occupied A) : Seed ℓ A (reservoir ℓ A) := by
  rw [reservoir,dite_eq_left h]; exact h.choice.choose_spec.1

theorem reservoir_sub (ℓ : Layout H) (A : Point → Prop) :
    reservoir ℓ A ⊆ basin ℓ A := by
  rw [reservoir]; split
  next h => exact h.choice.choose_spec.2
  exact empty_subset _

theorem reservoir_le (ℓ : Layout H) (A : Point → Prop) :
    (reservoir ℓ A).card ≤ ℓ.capacity := by
  by_cases h : ℓ.occupied A
  · exact h.seed.size.le
  simp [reservoir,h]

def smallPins (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) :=
  F.pins (reservoir ℓ A)

def largePins (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) :=
  F.pins (basin ℓ A)

theorem pins_sub (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) :
    F.smallPins ℓ A ⊆ F.largePins ℓ A := pin_mono (reservoir_sub _ _)

theorem small_size (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) :
    (F.smallPins ℓ A).card ≤ (M+1)*H^3*ℓ.capacity :=
  (F.pins_size _).trans (Nat.mul_le_mul_left _ (reservoir_le _ _))

theorem large_size (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) :
    (F.largePins ℓ A).card ≤ (M+1)*H^3*(ℓ.b^ℓ.n)^3 := by
  unfold largePins basin
  exact (F.pins_size _).trans_eq (by rw [tiles_card])

theorem Layout.occupied.reselect {A' : Point → Prop} (h : ℓ.occupied A)
    (ht : topClear ℓ.b ℓ.d ℓ.n ℓ.o A') :
    ∃ Z, Spread ℓ.b ℓ.n 1 Z ∧ Z.card = ℓ.capacity ∧ Z ⊆ basin ℓ A ∧
      ∀ X ∈ Z, ℓ.trace (ℓ.jointTree A A') X := by
  have hs : ℓ.jointTree A A' ℓ.n (hub ℓ A) :=
    h.active.and (ht.chain ℓ.base_pos le_rfl ℓ.height h.active.1)
  obtain ⟨Z,hZ,he,hv,ha⟩ := (ℓ.layer _ _).binary ℓ.scale.wide ℓ.height hs
  refine ⟨Z,hZ,he,hv,?_⟩
  intro X hX
  exact (spine_zero.mp (ha X hX)).spine ℓ.base_pos

end Atlas
end Mott
