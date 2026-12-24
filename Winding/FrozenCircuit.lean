module

public import Winding.FrozenPad

/-! # The circuit with all settings but J fixed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K F : Finset ι} {x y : Toss ι}
open Probe
variable {α : Type} [Fintype α] (D : Switches ι α) (q : α → ℝ)
  {T : Finset α} {p : α} {a : Toss ι} {d L : ℝ}

def circuit (J : Finset ι) (a : Toss ι) : Switches J α where
  left j := D.left j.val
  right j := D.right j.val
  run b := D.run (pad J a b)
  toggle i b c he hn := by
    apply D.toggle i.val
    · intro j hj
      by_cases hi : j ∈ J
      · rw [pad_in _ _ hi,pad_in _ _ hi]
        apply he
        intro hx
        exact hj (mem_singleton.mpr (congrArg Subtype.val (mem_singleton.mp hx)))
      rw [pad_out _ _ hi,pad_out _ _ hi]
    rw [pad_in _ _ i.property,pad_in _ _ i.property]
    exact hn

omit [Fintype ι] [Fintype α] in
theorem circuit_built (hb : D.Built) (J : Finset ι) (a : Toss ι) :
    (circuit D J a).Built where
  first _ _ he := Subtype.ext (hb.first he)
  second _ _ he := Subtype.ext (hb.second he)
  separate i j := hb.separate i.val j.val
  pair i := by
    obtain ⟨x,y,h⟩ := hb.pair i.val
    refine ⟨x,y,⟨?_,?_⟩⟩
    · intro b
      change D.run (pad J a b) (D.left i.val) = _
      rw [h.left,pad_in _ _ i.property]
    intro b
    change D.run (pad J a b) (D.right i.val) = _
    rw [h.right,pad_in _ _ i.property]
  other z hl hr b c := by
    change D.run (pad J a b) z = D.run (pad J a c) z
    by_cases h : ∃ i, z = D.left i ∨ z = D.right i
    · obtain ⟨i,h⟩ := h
      obtain ⟨_,_,hi⟩ := hb.pair i
      have hn : i ∉ J := by
        intro hJ
        rcases h with h|h
        · exact hl ⟨i,hJ⟩ h
        exact hr ⟨i,hJ⟩ h
      rcases h with rfl|rfl
      · rw [hi.left,hi.left,pad_out _ _ hn,pad_out _ _ hn]
      rw [hi.right,hi.right,pad_out _ _ hn,pad_out _ _ hn]
    exact hb.other z (fun _ he => h ⟨_,.inl he⟩) (fun _ he => h ⟨_,.inr he⟩) _ _

omit [Fintype ι] in
theorem realized (hc : loop (D.run a) p = T) (J : Finset ι) :
    loop ((circuit D J a).run (slice J a)) p = T := by
  change loop (D.run (pad J a (slice J a))) p = T
  rwa [pad_slice]

omit [Fintype α] in
theorem circuit_gates (ha : J ⊆ gates D T) (a : Toss ι) :
    gates (circuit D J a) T = univ := by
  ext j
  exact iff_of_true ((mem_gates _).mpr ((mem_gates D).mp (ha j.property))) (mem_univ _)

end Mott.Wind.Freeze
