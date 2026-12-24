module

public import Winding.MobileVoltage

/-! # The bridge across a split reads a conditional pulse -/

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
def beat (U : Finset α) (p : α) (d : ℝ) (M : Finset ι) (a : Toss ι) :=
  Freeze.pulse (fair ι) (Freeze.single D U p) (power D q U p) d M a

theorem pulse_eq (hb : D.Built) (hs : sealed (D.run a) U)
    (ρ : α → ℝ) (p : α) (δ d : ℝ) (M : Finset ι) :
    let E := circuit D M a
    selected E p ρ δ U * amp d (powerAt E q p U) =
      withMass δ ρ U * beat D q U p d (M ∩ gates D U) a := by
  dsimp only [selected,beat,Freeze.pulse]
  have h := (live_inside D (M := M) (p := p) hb hs).trans (live_iff D)
  by_cases hl : live D U p M a
  · rw [ite_eq_left (show ∃ c, loop ((circuit D M a).run c) p = U from hl),ite_eq_left (h.mp hl),energy_eq D q hb inter_subset_right
      ((live_inside D hb hs).mp hl),heat_power D q hb hs hl]
  rw [ite_eq_right (show ¬∃ c, loop ((circuit D M a).run c) p = U from hl),ite_eq_right (mt h.mpr hl),zero_mul,mul_zero]

theorem ray_between (hb : D.Built) (ρ : α → ℝ) (hδ : 0 < δ)
    (ha : p ∈ A) (hm : A ∈ loops (D.run a))
    (hn : B ∈ loops (D.run a)) (hd : Disjoint A B) (d : ℝ) (M : Finset ι) :
    let E := circuit D M a
    between E (ray E q ρ p δ d) A B =
      -(withMass δ ρ (A ∪ B) * beat D q (A ∪ B) p d (M ∩ gates D (A ∪ B)) a *
        netCharge q B) := by
  have hs : sealed (D.run a) (A ∪ B) := by
    intro x
    rw [mem_union,mem_union,loop_closed hm,loop_closed hn]
  have hc : B ∈ loops ((circuit D M a).run (Freeze.slice M a)) := by
    rw [at_setting]; exact hn
  dsimp only [ray]
  rw [beam_between _ q (circuit_built D hb _ _) (selection _ ρ p hδ) ha hc hd,
    ← mul_assoc]
  exact congrArg (fun x => -(x * netCharge q B)) (pulse_eq D q hb hs ρ p δ d M)

theorem scan_between (hb : D.Built) (hr : Rule D J) (ρ : α → ℝ) (hδ : 0 < δ)
    (ha : p ∈ A) (hm : A ∈ loops (D.run a))
    (hn : B ∈ loops (D.run a)) (hd : Disjoint A B) (d : ℝ) :
    between D (scan D q J ρ p δ d a) A B =
      -(withMass δ ρ (A ∪ B) * beat D q (A ∪ B) p d (J (A ∪ B)) a *
        netCharge q B) := by
  rw [between,scan,fill_bridge D _ a]
  have he := ray_between D q hb ρ hδ ha hm hn hd d (J (A ∪ B))
  dsimp only at he
  rw [inter_eq_left.mpr (hr.inside _)] at he
  exact he

end Mott.Wind.Mobile
