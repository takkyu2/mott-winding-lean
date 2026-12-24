module

public import Winding.ProbeContact

/-! # Expansion of the replacement test with two external cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (h : ι → ℝ)
  {C₀ E : Finset α}

def pairTest (r : α → ℝ) (U : Finset (Finset α)) :=
  if U.card = 2 then ∏ A ∈ U, netCharge r A else 0

def offset (U : Finset (Finset α)) :=
  parts U (replaced D h (pairTest (signed D univ h)))

theorem offset_zero (h3 : U.card ≠ 3) (h4 : U.card ≠ 4) : offset D h U = 0 := by
  refine sum_eq_zero fun V hv => ?_
  have hn := card_sdiff_add_card_eq_card (mem_powerset.mp hv)
  unfold replaced pairTest oneShare twoShare
  by_cases h2 : (U \ V).card = 2
  · rw [ite_eq_right (show V.card ≠ 1 by omega),ite_eq_right (show V.card ≠ 2 by omega),
       sub_self,zero_mul]
  rw [ite_eq_right h2,mul_zero]

omit [Fintype α] in
theorem two_value (hne : A ≠ B) (hd : Disjoint A B) :
    (∑ C ∈ ({A,B} : Finset (Finset α)), flow D (joinSet {A,B}) h C ^ 2) / 2 =
      bridge D h A B ^ 2 := by
  rw [sum_pair hne,joinSet,biUnion_insert,singleton_biUnion,id_eq,id_eq,bridge_flow D h hd,
    union_comm,bridge_flow D h hd.symm,bridge_swap D h A B]
  ring

omit [Fintype α] in
theorem parts_singleton (A : Finset α) (F : Finset (Finset α) → Finset (Finset α) → ℝ) :
    parts {A} F = F ∅ {A} + F {A} ∅ := by
  change parts (insert A ∅) F = _
  rw [parts_insert (notMem_empty A),parts_empty]
  simp

theorem offset_triple (ha : A ∉ ({B,C₀} : Finset (Finset α))) (hb : B ≠ C₀) :
    let q := netCharge (signed D univ h)
    offset D h {A,B,C₀} =
      halfNorm D h A * q B * q C₀ + halfNorm D h B * q A * q C₀ +
      halfNorm D h C₀ * q A * q B := by
  obtain ⟨hab,hac⟩ : A ≠ B ∧ A ≠ C₀ := by simpa using ha
  have hbc : B ∉ ({C₀} : Finset (Finset α)) := by simpa using hb
  simp only [offset,parts_insert ha,parts_insert hbc,parts_singleton]
  simp [replaced,oneShare,twoShare,pairTest,hab,hac,hb,joinSet]
  ring

set_option maxHeartbeats 800000 in
theorem offset_quad (ha : A ∉ ({B,C₀,E} : Finset (Finset α)))
    (hb : B ∉ ({C₀,E} : Finset (Finset α))) (hc : C₀ ≠ E)
    (dab : Disjoint A B) (dac : Disjoint A C₀) (dae : Disjoint A E)
    (dbc : Disjoint B C₀) (dbe : Disjoint B E) (dce : Disjoint C₀ E) :
    let q := netCharge (signed D univ h)
    let y := bridge D h
    offset D h {A,B,C₀,E} =
      -(y A B ^ 2 * q C₀ * q E + y A C₀ ^ 2 * q B * q E + y A E ^ 2 * q B * q C₀ +
        y B C₀ ^ 2 * q A * q E + y B E ^ 2 * q A * q C₀ + y C₀ E ^ 2 * q A * q B) := by
  obtain ⟨hab,hac,hae⟩ : A ≠ B ∧ A ≠ C₀ ∧ A ≠ E := by simpa using ha
  obtain ⟨hbc,hbe⟩ : B ≠ C₀ ∧ B ≠ E := by simpa using hb
  have hce : C₀ ∉ ({E} : Finset (Finset α)) := by simpa using hc
  simp only [offset,parts_insert ha,parts_insert hb,parts_insert hce,
    parts_singleton]
  simp only [replaced,oneShare,twoShare,pairTest,Finset.insert_empty,two_value D h hab dab,
    two_value D h hac dac,two_value D h hae dae,two_value D h hbc dbc,
    two_value D h hbe dbe,two_value D h hc dce]
  simp [hab,hac,hae,hbc,hbe,hc]
  ring

end Mott.Wind.Probe
