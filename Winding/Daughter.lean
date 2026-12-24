module

public import Winding.Primitive

/-! # The switching identity with one marked wire

An observable on single circuits extends to pairs by the displacement
of the daughter not containing the mark. Its two outgoing values have
a difference independent of the setting of the switch.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {B : Finset α} {q d : α → ℝ}

/-- The part outside the marked loop is exactly one more loop. -/
def Twin (f : Perm α) (B : Finset α) (e : α) : Prop :=
  loop f e ⊆ B ∧ B \ loop f e ∈ loops f

def voltage (f : Perm α) (B : Finset α) (e : α) (q : α → ℝ) (z : α) :=
  if loop f e = B then primitive f B e q z
  else if Twin f B e ∧ z ∈ B \ loop f e then ∑ u ∈ B \ loop f e, q u else 0

def output (f : Perm α) (B : Finset α) (e : α) (q : α → ℝ) (z : α) :=
  voltage f B e q (f z)

theorem Twin.different (h : Twin f B e) : loop f e ≠ B := by
  intro he
  obtain ⟨u,_,hu⟩ := mem_image.mp h.2
  have := own f u
  rw [hu,he,sdiff_self] at this
  exact notMem_empty _ this

theorem Twin.closed (h : Twin f B e) (z : α) : f z ∈ B ↔ z ∈ B := by
  have he : loop f e ∪ (B \ loop f e) = B := union_sdiff_of_subset h.1
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  rw [mem_union,mem_union,loop_closed (listed f e),loop_closed h.2]

theorem output_pair (h : Twin f B e) (q : α → ℝ) (z : α) :
    output f B e q z = if z ∈ B \ loop f e then ∑ u ∈ B \ loop f e, q u else 0 := by
  rw [output,voltage,ite_eq_right h.different]
  simp only [h,true_and,loop_closed h.2]

theorem output_step (hq : ∑ u ∈ B, q u = 0) (hz : z ∈ B) (f : Perm α) (e : α) :
    output f B e q z = voltage f B e q z + flag (loop f e = B) * q z := by
  by_cases h : loop f e = B
  · rw [output,voltage,voltage,ite_eq_left h,ite_eq_left h,flag_one h,one_mul]
    exact primitive_step h hq hz
  by_cases ht : Twin f B e
  · rw [output_pair ht,voltage,ite_eq_right h,flag_zero h,zero_mul,add_zero]
    simp only [ht,true_and]
  simp [output,voltage,h,ht,flag]

theorem twin_join (hf : FlipAt f g x y) (h : Twin f B e)
    (hx : x ∈ loop f e) (hy : y ∈ B \ loop f e) : loop g e = B := by
  have hn : ¬f.SameCycle x y := fun hxy =>
    (mem_sdiff.mp hy).2 (mem_loop.mpr ((mem_loop.mp hx).trans hxy))
  have he : loop g x = B := by
    rw [loop_join hf hn,identify (listed f e) hx,identify h.2 hy,union_sdiff_of_subset h.1]
  have hi : e ∈ loop g x := he.symm ▸ h.1 (own f e)
  exact (loop_eq (mem_loop.mp hi).symm).trans he

theorem off_contrast (hf : FlipAt f g x y) (hx : x ∈ B) (hy : y ∈ B)
    (h : loop f e ≠ B) (h' : loop g e ≠ B) (q : α → ℝ) :
    output f B e q x = output f B e q y := by
  by_cases ht : Twin f B e
  · have he : x ∈ B \ loop f e ↔ y ∈ B \ loop f e := by
      constructor
      · intro hx'
        exact mem_sdiff.mpr ⟨hy,fun hy' => h' (twin_join hf.swap ht hy' hx')⟩
      intro hy'
      exact mem_sdiff.mpr ⟨hx,fun hx' => h' (twin_join hf ht hx' hy')⟩
    rw [output_pair ht,output_pair ht,if_congr he rfl rfl]
  simp [output,voltage,h,ht]

theorem after_split (hf : FlipAt f g x y) (hn : ¬g.SameCycle x y)
    (hx : x ∈ B) (_hy : y ∈ B) (he : loop f e = B) (h' : e ∈ loop g y)
    (hq : ∑ u ∈ B, q u = 0) :
    output f B e q x - output f B e q y = output g B e q x - output g B e q y := by
  have hu : B = loop g x ∪ loop g y := by
    have hi : B ∈ loops f := he ▸ listed f e
    exact (identify hi hx).symm.trans (loop_join hf.symm hn)
  have hx' : loop g x ⊆ B := hu ▸ subset_union_left
  have hv : loop g e = loop g y := identify (listed _ _) h'
  have hd : B \ loop g e = loop g x := by
    have ha := disjoint_left.mp (loops_disjoint hn)
    rw [hu,hv]
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h,ha h⟩⟩
  have ht : Twin g B e := ⟨by rw [hu,hv]; exact subset_union_right, by rw [hd]; exact listed _ _⟩
  rw [output_pair ht,output_pair ht,hd,ite_eq_left (own _ _),
    ite_eq_right (mt mem_loop.mp hn),sub_zero,output,output,voltage,voltage,
    ite_eq_left he,ite_eq_left he]
  exact primitive_jump hf hn _ (fun _ hz => primitive_step he hq (hx' hz))

theorem contrast_flip (hf : FlipAt f g x y) (hne : x ≠ y) (hx : x ∈ B) (hy : y ∈ B)
    (e : α) (hq : ∑ u ∈ B, q u = 0) :
    output f B e q x - output f B e q y = output g B e q x - output g B e q y := by
  have hs {f g : Perm α} (h : FlipAt f g x y) (he : loop f e = B) :
      output f B e q x - output f B e q y = output g B e q x - output g B e q y := by
    have hi : B ∈ loops f := he ▸ listed f e
    have hen : e ∈ B := he ▸ own f e
    have hn := separate_flip h hne (mem_loop.mp (by rw [identify hi hx]; exact hy))
    have hu : B = loop g x ∪ loop g y := (identify hi hx).symm.trans (loop_join h.symm hn)
    rcases mem_union.mp (hu ▸ hen) with hx'|hy'
    · exact sub_eq_sub_iff_add_eq_add.mpr (by
        linarith only [after_split h.swap (fun he => hn he.symm) hy hx he hx' hq])
    exact after_split h hn hx hy he hy' hq
  by_cases he : loop f e = B
  · exact hs hf he
  by_cases he' : loop g e = B
  · exact (hs hf.symm he').symm
  rw [off_contrast hf hx hy he he' q,off_contrast hf.symm hx hy he' he q,sub_self,sub_self]

end Mott.Wind
