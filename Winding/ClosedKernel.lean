module

public import Winding.RootAverage

/-! # Irreducibility of the transition kernel conditional on closing a union of lines -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {A B S : Finset α} {q d : α → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def closes (B : Finset α) (c : Toss ι) := ∀ x ∈ B, D.run c x ∈ B

def closedKernel (B : Finset α) (x y : α) :=
  (fair ι).law.event (fun c => closes D B c ∧ D.run c x = y) /
    (fair ι).law.event (closes D B)

/-- The conditional transition kernel has no nonempty proper closed subset of B. -/
def irreducibleOn (B : Finset α) :=
  B.Nonempty ∧ ∀ S ⊆ B, S.Nonempty →
    (∀ x ∈ S, ∀ y ∈ B, 0 < closedKernel D B x y → y ∈ S) → S = B

theorem fair_event_pos {P : Toss ι → Prop} :
    0 < (fair ι).law.event P ↔ ∃ a, P a := by
  rw [Weighted.event_flag]
  constructor
  · intro h
    by_contra! he
    have hm := (fair ι).law.eval_const 0
    simp only [flag_zero (he _),hm,zero_mul,lt_self_iff_false] at h
  rintro ⟨a,ha⟩
  exact (fair ι).eval_pos (fun _ => flag_nonneg _) (x := a) (by rw [flag_one ha]; norm_num)

omit [Fintype α] in
theorem kernel_support (h : closes D B c) :
    0 < closedKernel D B x y ↔ ∃ a, closes D B a ∧ D.run a x = y := by
  have hh := fair_event_pos.mpr (show ∃ a, closes D B a from ⟨c,h⟩)
  rw [closedKernel,lt_div_iff₀ hh,zero_mul,fair_event_pos]

theorem admitted_irreducible (ha : admitted D B) : irreducibleOn D B := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨e,_,he⟩ := mem_image.mp hc
  have hi : e ∈ B := he ▸ own _ _
  refine ⟨⟨e,hi⟩,fun S hS hn hclosed => Subset.antisymm hS ?_⟩
  obtain ⟨z,hz⟩ := hn
  have ht : closes D B c := fun x hx => (loop_closed hc _).mpr hx
  intro y hy
  have hyz : (D.run c).SameCycle z y := by
    rw [← mem_loop,identify hc (hS hz)]
    exact hy
  exact follow (A := fun a => a ∈ S) hz hyz fun x hx =>
    hclosed x hx _ (ht x (hS hx)) ((kernel_support D ht).mpr ⟨c,ht,rfl⟩)

omit [Fintype α] in
theorem actual_gate (hb : D.Built) (a : Toss ι) (hx : D.run c x ≠ D.run a x) :
    ∃ y b, FlipAt (D.run c) (D.run b) x y ∧ D.run c y = D.run a x := by
  have he : ∃ i, x = D.left i ∨ x = D.right i := by
    by_contra! hn
    exact hx (hb.other x (fun i => (hn i).1) (fun i => (hn i).2) c a)
  obtain ⟨i,hi⟩ := he
  obtain ⟨u,v,hg⟩ := hb.pair i
  have hn : c i ≠ a i := by
    intro h
    apply hx
    rcases hi with rfl|rfl
    · rw [hg.left,hg.left,h]
    rw [hg.right,hg.right,h]
  let b := Function.update c i (a i)
  have hf : Apart {i} c b := by
    intro j hj
    rw [mem_singleton] at hj
    exact (Function.update_of_ne hj _ _).symm
  have he' : b i = a i := Function.update_self _ _ _
  have h := D.toggle i c b hf (he'.symm ▸ hn)
  rcases hi with rfl|rfl
  · exact ⟨_,_,h,by rw [← h.first,hg.left,hg.left,he']⟩
  exact ⟨_,_,h.swap,by rw [← h.second,hg.right,hg.right,he']⟩

theorem pair_irreducible (hb : D.Built)
    (hA : A ∈ loops (D.run c)) (hB : B ∈ loops (D.run c)) :
    admitted D (A ∪ B) ↔ irreducibleOn D (A ∪ B) := by
  refine ⟨admitted_irreducible D,fun hi => ?_⟩
  by_contra hn
  have hc : closes D (A ∪ B) c := by
    intro x hx
    rwa [mem_union,loop_closed hA,loop_closed hB,← mem_union]
  have ha : A.Nonempty := by
    obtain ⟨a,_,he⟩ := mem_image.mp hA
    exact ⟨a,he ▸ own _ _⟩
  have he : A = A ∪ B := by
    apply hi.2 A subset_union_left ha
    intro x hx y hy hxy
    by_contra h
    have hby := (mem_union.mp hy).resolve_left h
    obtain ⟨a,_,rfl⟩ := (kernel_support D hc).mp hxy
    have hx' : D.run c x ≠ D.run a x := fun h' =>
      h (h' ▸ (loop_closed hA x).mpr hx)
    obtain ⟨z,b,hf,hz⟩ := actual_gate D hb a hx'
    have hz' : z ∈ B := (loop_closed hB z).mp (hz.symm ▸ hby)
    have hne : ¬(D.run c).SameCycle x z := by
      intro hw
      have ha' : z ∈ A := (identify hA hx) ▸ mem_loop.mpr hw
      exact h (hz ▸ (loop_closed hA _).mpr ha')
    have hj := loop_join hf hne
    rw [identify hA hx,identify hB hz'] at hj
    exact hn ⟨b,hj ▸ listed (D.run b) x⟩
  exact hn ⟨c,he ▸ hA⟩

/-- Two-cycle energy identity before division by the section size. Each unordered pair gives
the two terms with the roles of A and B interchanged. -/
theorem w34 (hb : D.Built) (E : Finset α) (d : α → ℝ) :
    (fair ι).law.eval (sectionEnergy D E d) =
      2 * (fair ι).law.eval (fun c => ∑ A ∈ loops (D.run c),
        ((E ∩ A).card : ℝ) * ∑ B ∈ (loops (D.run c)).erase A
          with irreducibleOn D (A ∪ B), cost d B) := by
  rw [section_identity D hb]
  refine congrArg (2 * ·) (Weighted.eval_congr _ fun c _ =>
    sum_congr rfl fun A hA => congrArg (((E ∩ A).card : ℝ) * ·) ?_)
  rw [partnerCost,sum_filter,sum_filter]
  refine sum_congr rfl (fun B hB => ?_)
  simp only [pair_irreducible D hb hA (mem_of_mem_erase hB)]

end Mott.Wind
