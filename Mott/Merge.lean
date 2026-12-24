module

public import Mott.Factor
public import Mott.Gas

/-! # The hard-core exclusion rule for films. -/

@[expose] public section
noncomputable section
open Classical Matrix Finset

namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {h t : ℝ} {p q u z : Film S K n m} {G : Vicinity S}
  {A D : Finset (Cell S m)}

def catalog (G : Vicinity S) (K : ℕ) [NeZero K] (n m : ℕ) :
    Catalogue (Cell S m) (Film S K n m) := ⟨G.cylinder m, support⟩

def joinFilm (p u : Film S K n m) := splice (support p) p u

theorem ban_seals (hd : Disjoint ((G.cylinder m).near (support p)) (support u)) :
    (G.cylinder m).Sealed (support p ∪ support u) (support p) := by
  intro a ha b hb e
  exact (mem_union.mp hb).resolve_right fun hu =>
    disjoint_left.mp hd ((G.cylinder m).mem_near.mpr ⟨a,ha,e⟩) hu

theorem joinFilm_left (p u : Film S K n m) :
    restrictTo (support p) (joinFilm p u) = p := by
  rw [joinFilm, restrict_splice_left, restrict_id (Subset.refl _)]

theorem ban_disjoint (hd : Disjoint ((G.cylinder m).near (support p)) (support u)) :
    Disjoint (support p) (support u) := hd.mono_left ((G.cylinder m).subset_near _)

theorem joinFilm_right (hd : Disjoint ((G.cylinder m).near (support p)) (support u)) :
    restrictTo (support p)ᶜ (joinFilm p u) = u := by
  rw [joinFilm, restrict_splice_right]
  exact restrict_id fun x hx => mem_compl.mpr fun e => disjoint_left.mp (ban_disjoint hd) e hx

theorem joinFilm_excess (hd : Disjoint ((G.cylinder m).near (support p)) (support u)) :
    excess (joinFilm p u) = excess p + excess u := by
  rw [← excess_split (support p) (joinFilm p u), joinFilm_left, joinFilm_right hd]

theorem joinFilm_support (hd : Disjoint ((G.cylinder m).near (support p)) (support u))
    (rp : Routed G p) (ru : Routed G u) :
    support (joinFilm p u) = support p ∪ support u := by
  rw [joinFilm, splice_support
    (isolated_of_sealed rp subset_union_left (ban_seals hd))
    (isolated_of_sealed ru subset_union_right (ban_seals hd)),
    inter_self, sdiff_eq_self_of_disjoint (ban_disjoint hd).symm]

theorem joinFilm_weight (hs : Supported G B) (hb : ∀ x, B x x = 0)
    (hd : Disjoint ((G.cylinder m).near (support p)) (support u))
    (hp : closedW B h t p ≠ 0) (hu : closedW B h t u ≠ 0) :
    closedW B h t (joinFilm p u) = closedW B h t p * closedW B h t u := by
  have hz := splice_closed subset_union_left subset_union_right (film_routed hs hp)
    (film_routed hs hu) (ban_seals hd) (closed_of_ne hp) (closed_of_ne hu)
  change Closed (joinFilm p u) at hz
  rw [closedW_eq hz, closedW_eq (closed_of_ne hp), closedW_eq (closed_of_ne hu)]
  have he := localWeight_split (h := h) (t := t) hb (support p) (joinFilm p u)
  rw [joinFilm_left, joinFilm_right hd] at he
  exact he.symm

def pieces (G : Vicinity S) (z : Film S K n m) :=
  (support z).image fun x => restrictTo ((G.cylinder m).component (support z) x) z

theorem split_support (rz : Routed G z) (hs : (G.cylinder m).Sealed (support z) A)
    (ha : A ⊆ support z) : support (restrictTo A z) = A := by
  rw [support_restrict (isolated_of_sealed rz (Subset.refl _) hs), inter_eq_right.mpr ha]

theorem split_rest (rz : Routed G z) (hs : (G.cylinder m).Sealed (support z) A) :
    support (restrictTo Aᶜ z) = support z \ A := by
  have hi := isolated_of_sealed rz (Subset.refl _) hs
  have hi' : Isolated Aᶜ z := fun j i x k => by simp only [mem_compl, hi j i x k]
  rw [support_restrict hi']
  ext; simp

theorem mem_pieces (rz : Routed G z) : p ∈ pieces G z ↔
    support p ⊆ support z ∧ (G.cylinder m).Connected (support p) ∧
    (G.cylinder m).Sealed (support z) (support p) ∧ restrictTo (support p) z = p := by
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [split_support rz ((G.cylinder m).comp_sealed _ _) ((G.cylinder m).comp_subset _ _)]
    exact ⟨(G.cylinder m).comp_subset _ _, (G.cylinder m).comp_connected hx,
      (G.cylinder m).comp_sealed _ _,rfl⟩
  · rintro ⟨hs,hc,he,hp⟩
    obtain ⟨x,hx⟩ := hc.1
    exact mem_image.mpr ⟨x,hs hx,by rw [(G.cylinder m).comp_unique hs hc he hx,hp]⟩

theorem cover_pieces (rz : Routed G z) :
    (pieces G z).biUnion support = support z := by
  ext x; rw [mem_biUnion]
  constructor
  · rintro ⟨p,hp,hx⟩
    exact ((mem_pieces rz).mp hp).1 hx
  · intro hx
    exact ⟨_,mem_image.mpr ⟨x,hx,rfl⟩, by
      rw [split_support rz ((G.cylinder m).comp_sealed _ _) ((G.cylinder m).comp_subset _ _)]
      exact (G.cylinder m).comp_self hx⟩

theorem pieces_inj (rz : Routed G z) (ru : Routed G u) (he : pieces G z = pieces G u) :
    z = u := by
  funext j i x
  by_cases hx : (j,x) ∈ support z
  · rw [← cover_pieces rz] at hx
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp hx
    have eq1 := ((mem_pieces rz).mp hp).2.2.2
    have eq2 := ((mem_pieces ru).mp (he ▸ hp)).2.2.2
    have hv := congrArg (fun w => w j i x) (eq1.trans eq2.symm)
    change restrictTo _ z j i x = restrictTo _ u j i x at hv
    rwa [restrictTo, restrictTo, splice_in ha, splice_in ha] at hv
  · have hu : (j,x) ∉ support u := by rwa [← cover_pieces ru,← he, cover_pieces rz]
    rw [vacant_row hx i, vacant_row hu i]

theorem pieces_join (hd : Disjoint ((G.cylinder m).near (support p)) (support u))
    (rp : Routed G p) (ru : Routed G u) (hc : (G.cylinder m).Connected (support p)) :
    pieces G (joinFilm p u) = insert p (pieces G u) := by
  have hd' : Disjoint ((G.cylinder m).near (support u)) (support p) :=
    (catalog G K n m).ban_symm (p := p) (q := u) hd
  have he : (G.cylinder m).Sealed (support p ∪ support u) (support u) := by
    rw [union_comm]; exact ban_seals hd'
  have hl (x) (hx : x ∈ support p) :
      restrictTo ((G.cylinder m).component (support p ∪ support u) x) (joinFilm p u) = p := by
    rw [(G.cylinder m).comp_unique subset_union_left hc (ban_seals hd) hx, joinFilm_left]
  have hr (x) (hx : x ∈ support u) :
      restrictTo ((G.cylinder m).component (support p ∪ support u) x) (joinFilm p u) =
      restrictTo ((G.cylinder m).component (support u) x) u := by
    have hs := (G.cylinder m).comp_subset (support u) x
    rw [(G.cylinder m).comp_unique (hs.trans subset_union_right)
      ((G.cylinder m).comp_connected hx)
      ((G.cylinder m).sealed_trans he ((G.cylinder m).comp_sealed _ _) hs)
      ((G.cylinder m).comp_self hx)]
    funext j i y
    by_cases hy : (j,y) ∈ (G.cylinder m).component (support u) x
    · rw [restrictTo,restrictTo,splice_in hy,splice_in hy,joinFilm,
        splice_out (fun e => disjoint_left.mp (ban_disjoint hd) e (hs hy))]
    rw [restrictTo,restrictTo,splice_out hy,splice_out hy]
  unfold pieces
  rw [joinFilm_support hd rp ru]
  ext a; rw [mem_insert,mem_image,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases mem_union.mp hx with h|h
    · exact .inl (hl x h)
    exact .inr ⟨_,h,(hr _ h).symm⟩
  · rintro (rfl|⟨x,hx,rfl⟩)
    · obtain ⟨x,hx⟩ := hc.1
      exact ⟨x,mem_union_left _ hx,hl _ hx⟩
    exact ⟨x,mem_union_right _ hx,hr _ hx⟩

end Mott
