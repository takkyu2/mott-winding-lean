module

public import Winding.FockCuts

/-! # Separating coefficient vectors using genuine two-cycle cuts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {a b c : Toss ι} {i j : ι} {A B T : Finset α} {p : α}

def coord (i : ι) (j : ι) : ℝ := if i = j then 1 else 0

omit [Fintype α] in
theorem flow_coord (ht : gates D T = univ) (i : ι) (A : Finset α) :
    flow D T (coord i) A = signAt D A i := by
  rw [flow,ht]
  simp [coord,mul_ite]

theorem flow_injective (hb : D.Built) (hc : loop (D.run c) p = T)
    (ht : gates D T = univ) {v w : ι → ℝ}
    (he : ∀ a, Twin (D.run a) T p → flow D T v (off D T p a) = flow D T w (off D T p a)) :
    v = w := by
  ext i
  have hi : twins D T p (fun A => flow D T (coord i) A * flow D T v A) =
      twins D T p (fun A => flow D T (coord i) A * flow D T w A) :=
    twins_congr D fun a ha => congrArg (flow D T (coord i) (off D T p a) * ·) (he a ha)
  rw [polarized D hb hc,polarized D hb hc,ht] at hi
  simpa [coord,ite_mul] using mul_left_cancel₀ (chance_pos D hc).ne' hi

omit [Fintype α] in
theorem flow_diff (p q : α) (A : Finset α) :
    ∑ z ∈ A, (flag (z = q) - flag (z = p)) = flag (q ∈ A) - flag (p ∈ A) := by
  by_cases hl : p ∈ A <;> by_cases hr : q ∈ A <;> simp [sum_sub_distrib,flag,hl,hr]

end Mott.Wind.Fock
