module

public import Winding.ProbeIsometry

/-! # Exact charges for every closed subcycle and the dual identity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {A T : Finset α} {e x : α} {c : Toss ι} {h : ι → ℝ}

variable {a : Toss ι} {q : α → ℝ}

omit [Fintype α] [Fintype ι] in
theorem inputs (hb : D.Built) (i : ι) (a c : Toss ι) :
    (D.run a (D.left i) = D.run c (D.left i) ∧ D.run a (D.right i) = D.run c (D.right i)) ∨
    (D.run a (D.left i) = D.run c (D.right i) ∧ D.run a (D.right i) = D.run c (D.left i)) := by
  obtain ⟨_,_,hp⟩ := hb.pair i
  rw [hp.left,hp.right,hp.left,hp.right]
  split_ifs <;> simp

theorem edge_current (hb : D.Built) (hc : loop (D.run c) e = T)
    (hq : ∑ z ∈ T, q z = 0) (hx : x ∈ T) (hx' : D.run a x ∈ T) :
    signed D T (gap D T e q) x =
      entering D T e q x - field D T e q (D.run a x) := by
  have ht : T ∈ loops (D.run c) := hc ▸ listed _ _
  by_cases hi : ∃ i, x = D.left i ∨ x = D.right i
  · obtain ⟨i,hx₀⟩ := hi
    have hf := inputs D hb i a c
    by_cases hg : i ∈ gates D T
    · obtain ⟨hl,hr⟩ := (mem_gates D).mp hg
      obtain ⟨h₁,h₂⟩ := switch_law D hb hc hl hr hq
      rcases hx₀ with rfl|rfl
      · rw [signed_left D hb,ite_eq_left hg]
        rcases hf with h|h
        · rw [h.1,h₁]; unfold gap entering; ring
        · rw [h.1,h₂]; unfold gap entering; ring
      rw [signed_right D hb,ite_eq_left hg]
      rcases hf with h|h
      · rw [h.2,h₂]; unfold gap entering; ring
      · rw [h.2,h₁]; unfold gap entering; ring
    have hn := mt (mem_gates D).mpr hg
    have hf' : D.run a x = D.run c x := by
      rcases hf with h|h
      · rcases hx₀ with rfl|rfl
        · exact h.1
        exact h.2
      exfalso
      apply hn
      rcases hx₀ with rfl|rfl
      · exact ⟨hx,(loop_closed ht _).mp (h.1 ▸ hx')⟩
      exact ⟨(loop_closed ht _).mp (h.2 ▸ hx'),hx⟩
    rw [hf',idle_gate D hb hc hq hx hx₀ hn,sub_self]
    rcases hx₀ with rfl|rfl
    · rw [signed_left D hb,ite_eq_right hg]
    rw [signed_right D hb,ite_eq_right hg]
  have hl (i : ι) : x ≠ D.left i := fun h => hi ⟨i,.inl h⟩
  have hr (i : ι) : x ≠ D.right i := fun h => hi ⟨i,.inr h⟩
  rw [signed_other D _ _ hl hr,hb.other x hl hr a c,
    unbranched D hc hq hx (fun b _ => hb.other x hl hr b c),entering,sub_self]

theorem closed_charge (hb : D.Built) (hc : loop (D.run c) e = T)
    (hq : ∑ z ∈ T, q z = 0) (ha : A ∈ loops (D.run a)) (ht : A ⊆ T) :
    flow D T (gap D T e q) A = ∑ x ∈ A, q x := by
  have hh (x : α) (hx : x ∈ A) := edge_current D hb hc hq (ht hx)
    (ht ((loop_closed ha x).mpr hx))
  rw [← signed_sum,sum_congr rfl hh,sum_sub_distrib,loop_sum ha (field D T e q)]
  unfold entering
  rw [sum_add_distrib]
  ring

theorem dual (hb : D.Built) (hc : loop (D.run c) e = T)
    (hq : ∑ z ∈ T, q z = 0) (h : ι → ℝ) :
    twins D T e (fun A => flow D T h A * ∑ x ∈ A, q x) =
      chance D T e * ∑ j ∈ gates D T, h j * gap D T e q j := by
  refine Eq.trans ?_ (polarized D hb hc h (gap D T e q))
  refine twins_congr D fun a ha => ?_
  exact congrArg (flow D T h (off D T e a) * ·) (closed_charge D hb hc hq ha.2 sdiff_subset).symm

theorem pinned_dual (hb : D.Built) (hc : loop (D.run c) e = T) (d : α → ℝ) (h : ι → ℝ) :
    twins D T e (fun A => flow D T h A * ∑ x ∈ A, d x) =
      chance D T e * ∑ j ∈ gates D T, h j * gap D T e (centered T e d) j := by
  have he : e ∈ T := hc ▸ own _ _
  refine Eq.trans ?_ (dual D hb hc (centered_sum he d) h)
  refine twins_congr D fun a _ => ?_
  have ha : e ∉ off D T e a := fun hx => (mem_sdiff.mp hx).2 (own _ _)
  rw [centered_off ha]

end Mott.Wind.Probe
