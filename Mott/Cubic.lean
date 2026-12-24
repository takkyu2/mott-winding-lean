module

public import Mott.Projection
public import Mathlib.Data.Nat.Dist
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Single-orbital cubic Bose–Hubbard model in units U = 1
Each positive bond occurs with its two orientations. The matrix convention throughout
is initial row, final column. -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace

namespace Mott

abbrev Axis := Fin 3
abbrev Site (L : ℕ) := Axis → Fin L
abbrev Edge (L : ℕ) := Site L × Axis × Bool
abbrev States (L : ℕ) := Occ (Site L) (L ^ 3)
abbrev Named (L : ℕ) := Config (Site L) (L ^ 3)

variable {L : ℕ}

def ahead (x : Site L) (i : Axis) : Site L := Function.update x i (finRotate L (x i))

def src (e : Edge L) : Site L := if e.2.2 then e.1 else ahead e.1 e.2.1

def dst (e : Edge L) : Site L := if e.2.2 then ahead e.1 e.2.1 else e.1

def step (e : Edge L) (i : Axis) : ℤ :=
  if e.2.1 = i then (if e.2.2 then 1 else -1) else 0

def separation (x y : Site L) : ℕ :=
  ∑ i, min (Nat.dist (x i).val (y i).val) (L - Nat.dist (x i).val (y i).val)

def potential {S : Type} [Fintype S] {N : ℕ} (u : Occ S N) : ℝ :=
  ∑ a, (number u a : ℝ) * ((number u a : ℝ) - 1) / 2

def H (L : ℕ) (r : ℝ) : Matrix (States L) (States L) ℝ :=
  diagonal potential - r • ∑ e : Edge L, boson (L ^ 3) (src e) (dst e)

def labelledH (L : ℕ) (r : ℝ) : Matrix (Named L) (Named L) ℝ :=
  diagonal (fun x => potential (occupation x)) -
    r • ∑ e : Edge L, move (L ^ 3) (src e) (dst e)

def thermal (L : ℕ) (r β : ℝ) : Matrix (States L) (States L) ℝ := exp (-β • H L r)

def labelledThermal (L : ℕ) (r β : ℝ) : Matrix (Named L) (Named L) ℝ :=
  exp (-β • labelledH L r)

def Z (L : ℕ) (r β : ℝ) : ℝ := trace (thermal L r β)

/-- G(x,y) = ⟨b†_x b_y⟩. -/
def G (r β : ℝ) (x y : Site L) : ℝ :=
  trace (thermal L r β * boson (L ^ 3) y x) / Z L r β

def prob (L : ℕ) (r β : ℝ) (σ : Wiring (L ^ 3)) : ℝ :=
  insertedTrace (labelledThermal L r β) σ / (Nat.factorial (L ^ 3) * Z L r β)

def P₂ (L : ℕ) (r β : ℝ) : ℝ := average (prob L r β) pair

def beta (s r : ℝ) : ℝ := s / (2 * r ^ 2)

theorem site_card (L : ℕ) : Fintype.card (Site L) = L ^ 3 := by simp [Site, Axis]

theorem edge_card (L : ℕ) : Fintype.card (Edge L) = 6 * L ^ 3 := by
  rw [Fintype.card_prod, site_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- One label at each site supplies a sector witness even for the empty torus. -/
def unitState (L : ℕ) : States L :=
  ⟨fun _ => 1, by simp⟩

theorem energy_unit (L : ℕ) : potential (unitState L) = 0 := by
  simp [potential, unitState, number]

theorem potential_le {S : Type} [Fintype S] {N : ℕ} (u : Occ S N) :
    potential u ≤ (N : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ a, (number u a : ℝ) * N := by
      apply sum_le_sum
      intro a _
      have ht : (number u a : ℝ) ≤ N := by exact_mod_cast number_le u a
      have hn : (0 : ℝ) ≤ number u a := Nat.cast_nonneg _
      nlinarith
    _ = _ := by rw [← sum_mul, ← Nat.cast_sum, number_sum, sq]

theorem H_intertwines (L : ℕ) (r : ℝ) :
    labelledH L r * inclusion (Site L) (L ^ 3) = inclusion (Site L) (L ^ 3) * H L r := by
  have d : diagonal (fun x : Named L => potential (occupation x)) * inclusion (Site L) (L ^ 3) =
      inclusion (Site L) (L ^ 3) * diagonal potential := by
    ext x u
    rw [diagonal_mul, mul_diagonal, inclusion, of_apply]
    split
    · subst u; exact mul_comm _ _
    · simp
  unfold labelledH H
  rw [Matrix.sub_mul, Matrix.mul_sub, d, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sum_mul, Matrix.mul_sum]
  simp_rw [move_intertwines]

end Mott
