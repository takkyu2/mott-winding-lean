module

public import Mott.Clocked

/-! # Charging dissipation to the two particles at the start of their interval -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

open Chime
variable {T : ℕ} [DecidableEq ι] {D : Switches ι (Port p N M)}
  {f : Site T → Fin p} {x : Stamp N M → Chime T} {P : Picker ι (Stamp N M)}
  {c : Toss ι} {t : Stamp N M} {u : Site T}

variable {W : ℕ} {i : Fin (M+1)}

open scoped Fin.NatCast
variable {P₀ : Finset (Port p N M)} {Y : Survey (Port p N M)} {z v : Port p N M}

variable [Fintype ι] {I : Current Y D P₀ c}


def origin (g : Perm (Port p N M)) (z : Port p N M) := back g z z.1.2.val

namespace Current
variable (I : Current Y D P₀ c)

def tollAt (A : ι → Port p N M) (z : Port p N M) : ℝ :=
  ∑ i, if origin (D.run c) (A i) = z then I.cost i else 0

def debit (z : Port p N M) := I.tollAt D.left z + I.tollAt D.right z

theorem toll_nonneg (A : ι → Port p N M) (z : Port p N M) : 0 ≤ I.tollAt A z :=
  sum_nonneg fun _ _ => by split; exact I.positive _; exact le_rfl

theorem debit_nonneg (z : Port p N M) : 0 ≤ I.debit z := add_nonneg
  (I.toll_nonneg _ _) (I.toll_nonneg _ _)

theorem debit_sum : ∑ z, I.debit z ≤ 2*(Y.starts.card:ℝ) := by
  have he (A : ι → Port p N M) : ∑ z, I.tollAt A z = ∑ i, I.cost i := by
    unfold tollAt; rw [sum_comm]; simp
  simp only [debit,sum_add_distrib,he,two_mul]; exact add_le_add I.total I.total

theorem toll_le (A : ι → Port p N M) (i : ι) :
    I.cost i ≤ I.tollAt A (origin (D.run c) (A i)) := by
  rw [tollAt]
  exact (ite_eq_left rfl : (if origin (D.run c) (A i) =
    origin (D.run c) (A i) then I.cost i else 0) = _).symm.trans_le
    (single_le_sum (f := fun j => if origin (D.run c) (A j) =
      origin (D.run c) (A i) then I.cost j else 0)
      (fun _ _ => by split; exact I.positive _; exact le_rfl) (mem_univ i))

theorem debit_ge {r : ι} (h : InputOf D r z) :
    I.cost r ≤ I.debit (origin (D.run c) z) := by
  rcases h with rfl|rfl
  · exact (I.toll_le _ _).trans (le_add_of_nonneg_right (I.toll_nonneg _ _))
  exact (I.toll_le _ _).trans (le_add_of_nonneg_left (I.toll_nonneg _ _))

theorem contact {r : ι} (hz : Kept Y (D.run c) P₀ z) (hv : Kept Y (D.run c) P₀ v)
    (ha : InputOf D r z) (hb : InputOf D r v) :
    (I.outflow z - I.outflow v)^2 ≤ 2 * I.debit (origin (D.run c) z) := by
  have he := mul_le_mul_of_nonneg_left (I.debit_ge ha) zero_le_two
  refine le_trans ?_ he
  have hn : 0 ≤ 2 * I.cost r := mul_nonneg zero_le_two (I.positive r)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simpa using hn
  · exact I.gap r (by rintro w (rfl|rfl); exact hz; exact hv)
  · rw [sub_sq_comm]; exact I.gap r (by rintro w (rfl|rfl); exact hv; exact hz)
  simpa using hn

end Current
end Mott
