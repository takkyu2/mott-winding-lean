module

public import Winding.CircuitMask

/-! # Arbitrary external data, independent of the unexposed internal gates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}

variable (D : Switches ι α) {a b : Toss ι}

omit [Fintype α] in
theorem unchanged (hb : D.Built) (ha : Apart (gates D T) a b) (hx : x ∉ T) :
    D.run a x = D.run b x := by
  by_cases h : ∃ i, x = D.left i ∨ x = D.right i
  · obtain ⟨i,h⟩ := h
    obtain ⟨_,_,hg⟩ := hb.pair i
    have hn : i ∉ gates D T := by
      intro he
      obtain ⟨hl,hr⟩ := (mem_gates D).mp he
      rcases h with rfl|rfl <;> contradiction
    rcases h with rfl|rfl
    · rw [hg.left,hg.left,ha _ hn]
    rw [hg.right,hg.right,ha _ hn]
  exact hb.other x (fun _ he => h ⟨_,.inl he⟩) (fun _ he => h ⟨_,.inr he⟩) a b

theorem outer_fixed (hb : D.Built) (ha : Apart (gates D T) a b) :
    outside (D.run a) T = outside (D.run b) T := by
  ext A
  simp only [outside,mem_filter]
  refine ⟨fun h => ⟨same_loop h.1 ?_,h.2⟩,fun h => ⟨same_loop h.1 ?_,h.2⟩⟩
  · exact fun _ hz => unchanged D hb ha (disjoint_left.mp h.2 hz)
  exact fun _ hz => unchanged D hb ha.symm (disjoint_left.mp h.2 hz)

omit [Fintype α] in
theorem sealed_of_outside (he : ∀ z ∉ T, f z = g z) (hf : sealed f T) : sealed g T := by
  intro z
  by_cases hz : z ∈ T
  · have ht : g z ∈ T := by
      by_contra hn
      let y := f.symm (g z)
      have hy : y ∉ T := fun hx => hn (by simpa [y] using (hf y).mpr hx)
      have he' : g y = g z := (he y hy).symm.trans (f.apply_symm_apply _)
      exact hy ((g.injective he').symm ▸ hz)
    exact iff_of_true ht hz
  rw [← he z hz,hf]

omit [Fintype α] in
theorem mask_sealed (hb : D.Built) (ha : Apart (gates D T) a b) :
    sealed (D.run a) T ↔ sealed (D.run b) T :=
  ⟨sealed_of_outside (fun _ hz => unchanged D hb ha hz),
    sealed_of_outside (fun _ hz => unchanged D hb ha.symm hz)⟩

theorem inside_fixed (hb : D.Built) (ha : sealed (D.run a) T) (hb' : sealed (D.run b) T)
    (v : Toss ι) : inside (D.run (mix (gates D T) a v)) T =
      inside (D.run (mix (gates D T) b v)) T := by
  refine inside_eq fun x hx => ?_
  by_cases h : ∃ i, x = D.left i ∨ x = D.right i
  · obtain ⟨i,h⟩ := h
    obtain ⟨_,_,hg⟩ := hb.pair i
    have ht : mix (gates D T) a v i = mix (gates D T) b v i := by
      by_cases hi : i ∈ gates D T
      · simp [mix,hi]
      have hn := mt (mem_gates D).mpr hi
      have he : a i = b i := by
        by_contra hh
        have hf : D.run a (D.left i) = D.run b (D.right i) ∧
            D.run a (D.right i) = D.run b (D.left i) := by
          rw [hg.left,hg.right,hg.right,hg.left]
          cases h₁ : a i <;> cases h₂ : b i <;> simp [h₁,h₂] at hh ⊢
        apply hn
        rcases h with rfl|rfl
        · exact ⟨hx,(hb' _).mp (hf.1 ▸ (ha _).mpr hx)⟩
        exact ⟨(hb' _).mp (hf.2 ▸ (ha _).mpr hx),hx⟩
      simp [mix,hi,he]
    rcases h with rfl|rfl
    · rw [hg.left,hg.left,ht]
    rw [hg.right,hg.right,ht]
  exact hb.other x (fun _ he => h ⟨_,.inl he⟩) (fun _ he => h ⟨_,.inr he⟩) _ _

end Mott.Wind.Probe
