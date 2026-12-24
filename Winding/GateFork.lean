module

public import Winding.GateMeet
public import Winding.ProbeRemainder

/-! # Geometry of two joining switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}


variable {C₀ E : Finset α} (n : Finset α → Finset α → ℝ)

structure Three (f : Perm α) (A B C₀ : Finset α) : Prop where
  a : A ∈ loops f
  b : B ∈ loops f
  c : C₀ ∈ loops f
  ab : A ≠ B
  ac : A ≠ C₀
  bc : B ≠ C₀

theorem Three.swap (h : Three f A B C₀) : Three f A C₀ B :=
  ⟨h.a,h.c,h.b,h.ac,h.ab,h.bc.symm⟩

theorem Three.left (h : Three f A B C₀) : Disjoint A B := distinct_loops h.a h.b h.ab

theorem Three.right (h : Three f A B C₀) : Disjoint A C₀ := h.swap.left

theorem Three.outer (h : Three f A B C₀) : Disjoint B C₀ := distinct_loops h.b h.c h.bc

theorem listed_nonempty (h : A ∈ loops f) : A.Nonempty := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact ⟨x,own _ _⟩

theorem different_of_disjoint (h : A ∈ loops f) (hd : Disjoint A B) : A ≠ B := by
  rintro rfl
  obtain ⟨x,hx⟩ := listed_nonempty h
  exact disjoint_left.mp hd hx hx

theorem Three.joint (h : Three f A B C₀) : Disjoint (A ∪ C₀) B :=
  disjoint_union_left.mpr ⟨h.left,h.outer.symm⟩

theorem Three.ne (h : Three f A B C₀) : A ∪ C₀ ≠ B :=
  (different_of_disjoint h.b h.joint.symm).symm

theorem Three.small (h : Three f A B C₀) : A ∪ B ∪ C₀ ∉ loops f := by
  intro ht
  obtain ⟨x,hx⟩ := listed_nonempty h.a
  obtain ⟨y,hy⟩ := listed_nonempty h.b
  have ha := (identify h.a hx).symm.trans (identify ht (mem_union_left _ (mem_union_left _ hx)))
  have hb := (identify h.b hy).symm.trans (identify ht (mem_union_left _ (mem_union_right _ hy)))
  exact h.ab (ha.trans hb.symm)

omit [Fintype ι] in
theorem avoids_turn (ha : A ∈ loops (D.run a)) (hl : D.left i ∉ A) (hr : D.right i ∉ A) :
    A ∈ loops (D.run (turn i a)) :=
  same_loop ha fun _ hx => ((turn_at D i a).other _
    (fun h => hl (h ▸ hx)) (fun h => hr (h ▸ hx))).symm

omit [Fintype ι] in
theorem Three.kept (h : Three (D.run a) A B C₀) (hj : Meets D j A C₀) :
    B ∈ loops (D.run (turn j a)) := by
  apply avoids_turn D h.b
  · rcases hj with ⟨hl,_⟩|⟨_,hl⟩
    · exact disjoint_left.mp h.left hl
    exact disjoint_left.mp h.outer.symm hl
  rcases hj with ⟨_,hr⟩|⟨hr,_⟩
  · exact disjoint_left.mp h.outer.symm hr
  exact disjoint_left.mp h.left hr

omit [Fintype ι] [Fintype α] in
theorem meet_more (hi : Meets D i A B) (C₀ : Finset α) : Meets D i (A ∪ C₀) B :=
  hi.elim (fun h => .inl ⟨mem_union_left _ h.1,h.2⟩) (fun h => .inr ⟨mem_union_left _ h.1,h.2⟩)

omit [Fintype ι] in
theorem Three.gather (h : Three (D.run a) A B C₀) (hi : Meets D i A B) (hj : Meets D j A C₀) :
    A ∪ B ∪ C₀ ∈ loops (D.run (turn i (turn j a))) := by
  rw [union_right_comm]
  exact contact_join D (contact_join D h.a h.c h.ac hj) (h.kept D hj) h.ne (meet_more D hi _)

omit [Fintype ι] in
theorem Three.orient (h : Three f A B C₀) (hi : Meets D i A B) :
    skewAt D i (A ∪ C₀) B = skewAt D i A B := by
  rcases hi with ⟨hl,hr⟩|⟨hr,hl⟩
  · rw [skew_left D h.left hl hr,skew_left D h.joint (mem_union_left _ hl) hr]
  rw [skew_right D h.left hr hl,skew_right D h.joint (mem_union_left _ hr) hl]

theorem Three.increment (h : Three (D.run a) A B C₀) (hb : D.Built) (hn : Skew n)
    (hi : Meets D i A B) (hj : Meets D j A C₀) :
    increment D n (A ∪ B ∪ C₀) (turn i (turn j a)) i =
      skewAt D i A B * n (A ∪ C₀) B := by
  rw [union_right_comm,contact_increment D n hb hn (contact_join D h.a h.c h.ac hj)
    (h.kept D hj) h.ne (meet_more D hi _),h.orient D hi]

end Mott.Wind.Probe
