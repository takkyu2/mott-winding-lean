module

public import Mott.Quiet

/-! # Charging every routed debit to at most one address on one cut -/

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

variable [Fintype ι] (I : Current Y F.machine P c)


def value (F : Atlas ι p N M H) (I : Current Y F.machine P c)
    (i : Fin (M+1)) (x : Point) := I.outflow (F.mark i x)

def bill (F : Atlas ι p N M H) (I : Current Y F.machine P c)
    (i : Fin (M+1)) (x : Point) :=
  if F.home (F.name x) = x then I.debit (F.mark i x) else 0

def rowDebit {D : Switches ι (Port p N M)} (I : Current Y D P c)
    (i : Fin (M+1)) := ∑ u, I.debit (cut N i,u)

theorem bill_pos (i : Fin (M+1)) (x : Point) : 0 ≤ F.bill I i x := by
  rw [bill]; split
  · exact I.debit_nonneg _
  exact le_rfl

theorem bill_sum (i : Fin (M+1)) (U : Finset Point) :
    ∑ x ∈ U, F.bill I i x ≤ rowDebit I i := by
  unfold bill rowDebit
  rw [← sum_filter]
  let V := U.filter fun x => F.home (F.name x) = x
  have hin : Set.InjOn F.name V := by
    intro x hx y hy he
    exact (mem_filter.mp hx).2.symm.trans ((congrArg F.home he).trans (mem_filter.mp hy).2)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (V.image F.name))
    (f := fun u => I.debit (cut N i,u)) (fun _ _ _ => I.debit_nonneg _))
  rw [sum_image hin]; exact le_rfl

theorem total_rows : ∑ i, rowDebit I i ≤ 2*(Y.starts.card:ℝ) := by
  let f : Fin (M+1) × Fin p → Port p N M := fun v => (cut N v.1,v.2)
  have hin : Function.Injective f := fun _ _ he =>
    Prod.ext (congrArg (fun z : Port p N M => z.1.1) he) (congrArg (fun z : Port p N M => z.2) he)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
    (f := I.debit) (fun _ _ _ => I.debit_nonneg _)).trans I.debit_sum)
  rw [sum_image hin.injOn,Fintype.sum_prod_type]; exact le_rfl

end Atlas
end Mott
