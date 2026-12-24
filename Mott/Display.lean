module

public import Mott.Recognize

/-! # The observed part of an accepted test is exactly the physical register -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

variable {T J R b k₀ j a N M : ℕ} {θ : ℝ} [NeZero L] [NeZero T]
namespace Book
variable (B : Book τ L K n m p d) {F : Frame T L} {x : τ → Chime T}


def edge (i : B.Mark) : Edge L := i.val.2.1

def Shows (B : Book τ L K n m p d) (F : Frame T L) (x : τ → Chime T) :=
  (∀ z ∈ F.window, B.Regular z) ∧
  ∀ t (e : ↥(touches F.window)), x t = some (F.lens e) ↔
    ∃ i, B.trial i = t ∧ B.edge i = e.val

def watches (F : Frame T L) (i : B.Mark) := B.edge i ∈ touches F.window

omit [NeZero T] [NeZero L] in
theorem visible_mark {t : τ} {e : ↥(touches F.window)} {u : Detail n d} [Fintype τ] :
    visible F.window ((B.cal.grid B.two B.large n F.window).build t e u) :=
  B.cal.launch_visible B.two B.large (mem_launches.mpr
    ⟨_,B.cal.mem_layers.mpr ⟨t,rfl⟩,_,e.property,u,rfl⟩)

variable [Fintype τ]

theorem display (G : Programme τ J R b k₀ j)
    (h : B.cal.pass B.two B.large F.window (G.passes F.lens k a θ) B.bag) :
    ∃ x, G.Test k a θ x ∧ B.Shows F x := by
  obtain ⟨z,hz,x,hx,hc⟩ := h
  let D := B.cal.grid B.two B.large n F.window
  refine ⟨x,hx,?_,?_⟩
  · intro y hy l hl
    rw [← cover_pieces B.routed] at hl
    obtain ⟨u,hu,hl⟩ := mem_biUnion.mp hl
    have hv : u ∈ B.bag.filter (visible F.window) :=
      mem_filter.mpr ⟨hu,y,hy,l,hl⟩
    rw [← hz] at hv
    obtain ⟨t,e,v,_,rfl⟩ := D.mem_draw.mp hv
    let i : B.Mark := ⟨(t,e.val,v),hu⟩
    exact ⟨i,(B.covers_iff i).mpr hl⟩
  intro t e
  rw [← select_some,hc,MarkGrid.forget]
  constructor
  · intro he
    obtain ⟨⟨f,u⟩,h₁,h₂⟩ := Option.map_eq_some_iff.mp he
    change f = e at h₂
    subst f
    have hv := D.installed.mpr h₁
    change _ ∈ (B.cal.grid B.two B.large n F.window).draw z at hv
    rw [hz,mem_filter] at hv
    exact ⟨⟨(t,e.val,u),hv.1⟩,rfl,rfl⟩
  rintro ⟨⟨⟨s,f,u⟩,hi⟩,h₁,h₂⟩
  change s = t at h₁
  change f = e.val at h₂
  subst s f
  have hv : D.build t e u ∈ B.bag.filter (visible F.window) :=
    mem_filter.mpr ⟨hi,B.visible_mark⟩
  rw [← hz] at hv
  rw [D.installed.mp hv]; rfl

omit [NeZero T] [NeZero L] [Fintype τ] in
theorem at_trial (i : B.Mark) :
    B.Covers i (B.cal.layer (B.trial i)) (src (B.edge i)) := B.covers_at i (.inl rfl)

omit [Fintype τ] in
theorem watches_unique (H : B.Shows F x) {i i' : B.Mark}
    (hi : B.watches F i) (hi' : B.watches F i') (he : B.trial i = B.trial i') : i = i' := by
  have h₁ := (H.2 (B.trial i') ⟨_,hi⟩).mpr ⟨i,he,rfl⟩
  have h₂ := (H.2 (B.trial i') ⟨_,hi'⟩).mpr ⟨i',rfl,rfl⟩
  have hu : B.edge i = B.edge i' :=
    congrArg Subtype.val (F.lens.injective (Option.some.inj (h₁.symm.trans h₂)))
  have hh := B.at_trial i
  rw [he,hu] at hh
  exact B.exclusive hh (B.at_trial i')

end Book
end Mott
