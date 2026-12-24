module

public import Winding.MobileWire

/-! # The voltage in a closed subcircuit agrees on internal gates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
omit [Fintype α] in
theorem gates_sum (M : Finset ι) (a : Toss ι) (U : Finset α) (g : ι → ℝ) :
    ∑ j ∈ gates (circuit D M a) U, g j.val = ∑ i ∈ M ∩ gates D U, g i := by
  rw [← filter_mem_eq_inter,sum_filter,← sum_attach M]
  simp only [gates,sum_filter,mem_univ,true_and,mem_filter]
  rfl

theorem coef_flow (M : Finset ι) (a : Toss ι) (U B : Finset α) (p : α) :
    flow (circuit D M a) U (rooted (circuit D M a) q p U) B =
    ∑ i ∈ M ∩ gates D U, signAt D B i * coef D q U p M a i := by
  rw [← gates_sum D M a U]
  exact sum_congr rfl fun i _ => by rw [coef,dite_eq_left i.property]; rfl

theorem restrict_coef (hb : D.Built) (hs : sealed (D.run a) U)
    (hl : live D U p M a) {i : ι} (hi : i ∈ M ∩ gates D U) :
    coef D q U p (M ∩ gates D U) a i = coef D q U p M a i := by
  let S := M ∩ gates D U
  let E := circuit D S a
  have hu := (live_inside D hb hs).mp hl
  obtain ⟨c,hc⟩ := hu
  obtain ⟨x,hx⟩ := hl
  have he : rooted E q p U = fun j => coef D q U p M a j.val := by
    refine Fock.flow_injective E (circuit_built D hb _ _) hc
      (circuit_gates D inter_subset_right a) ?_
    intro b ht
    have hw : off E U p b ∈ loops ((circuit D M a).run (Freeze.slice M (pad S a b))) := by
      rw [← pad_inner D (show S ⊆ M from inter_subset_left) a b]
      exact ht.2
    have hn : p ∉ off E U p b := fun h => (mem_sdiff.mp h).2 (own _ _)
    refine (rooted_closed E q (circuit_built D hb _ _) hc ht.2 sdiff_subset hn).trans ?_
    refine Eq.trans (rooted_closed _ q (circuit_built D hb _ _) hx hw sdiff_subset hn).symm ?_
    exact (coef_flow D q M a U (off E U p b) p).trans
      (cut_flow D inter_subset_right a (coef D q U p M a) (off E U p b)).symm
  exact (dite_eq_left hi).trans (congrFun he ⟨i,hi⟩)

theorem inside_power (M : Finset ι) (a : Toss ι) (U : Finset α) (p : α) :
    powerAt (circuit D M a) q p U =
      ∑ i ∈ M ∩ gates D U, coef D q U p M a i ^ 2 := by
  rw [powerAt,voltageGap,extend_norm,← gates_sum D M a U]
  exact sum_congr rfl fun i _ => by rw [coef,dite_eq_left i.property]

theorem heat_power (hb : D.Built) (hs : sealed (D.run a) U)
    (hl : live D U p M a) :
    heat D q U p (M ∩ gates D U) a = powerAt (circuit D M a) q p U := by
  rw [inside_power,heat]
  exact sum_congr rfl fun i hi => by rw [restrict_coef D q hb hs hl hi]

end Mott.Wind.Mobile
