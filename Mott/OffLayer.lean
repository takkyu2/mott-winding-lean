module

public import Mott.TripCover

/-! # A deterministic alternative for any connected object seen in a window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}


theorem sum_cover {α ι : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (b : Finset ι) (g : ι → Finset α)
    (hc : ∀ x ∈ s, f x ≠ 0 → ∃ i ∈ b, x ∈ g i) :
    ∑ x ∈ s, f x ≤ ∑ i ∈ b, ∑ x ∈ g i, f x := by
  calc
    _ ≤ ∑ x ∈ s, ∑ i ∈ b, if x ∈ g i then f x else 0 := by
      refine sum_le_sum fun x hx => ?_
      by_cases h : f x = 0
      · simp [h]
      obtain ⟨i,hi,he⟩ := hc x hx h
      have h' := single_le_sum (s := b) (f := fun i => if x ∈ g i then f x else 0)
        (fun _ _ => ite_nonneg (hf _) le_rfl) hi
      rwa [ite_eq_left he] at h'
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2) (fun x _ _ => hf _)

theorem union_bound_fin {α : Type*} [DecidableEq α] {s t u : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x ∈ s, f x ≠ 0 → x ∈ t ∨ x ∈ u) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x + ∑ x ∈ u, f x := by
  have he := sum_cover (s := s) hf univ (fun i : Bool => if i then t else u) (by
    intro x hx hn
    rcases h x hx hn with ht|hu
    · exact ⟨true,mem_univ _,ht⟩
    · exact ⟨false,mem_univ _,hu⟩)
  simpa [Fintype.sum_bool,add_comm] using he

def touches (X : Finset (Site L)) : Finset (Edge L) :=
  univ.filter fun e => src e ∈ X ∨ dst e ∈ X

@[simp] theorem mem_touches {X : Finset (Site L)} :
    e ∈ touches X ↔ src e ∈ X ∨ dst e ∈ X := by simp [touches]

theorem touches_card (X : Finset (Site L)) : (touches X).card ≤ X.card * 12 := by
  let a := fun x => univ.filter fun e : Edge L => src e = x
  let b := fun x => univ.filter fun e : Edge L => dst e = x
  have hs : touches X ⊆ X.biUnion (fun x => a x ∪ b x) := by
    intro e he
    rcases mem_touches.mp he with h|h
    · exact mem_biUnion.mpr ⟨_,h,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
    · exact mem_biUnion.mpr ⟨_,h,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  refine (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ ?_)
  exact fun x _ => (card_union_le _ _).trans (Nat.add_le_add (src_six L x) (dst_six L x))

def blinkFilm (hk : 2 ≤ K) (e : Edge L) (a : Stamp n m) := (Trip.blink e a).film hk

def launches (hk : 2 ≤ K) (n d : ℕ) (J : Finset (Fin (m+1))) (E : Finset (Edge L)) :=
  (J ×ˢ E ×ˢ (univ : Finset (Detail n d))).image fun p => ringFilm hk p.2.1 p.1 p.2.2

omit [NeZero K] in
theorem mem_launches {hk : 2 ≤ K} {J : Finset (Fin (m+1))} {E : Finset (Edge L)}
    {z : Film (Site L) K n m} :
    z ∈ launches hk n d J E ↔ ∃ j ∈ J, ∃ e ∈ E, ∃ u : Detail n d, ringFilm hk e j u = z := by
  rw [launches,mem_image]
  constructor
  · rintro ⟨⟨j,e,u⟩,ha,he⟩
    obtain ⟨hj,hu⟩ := mem_product.mp ha
    exact ⟨j,hj,e,(mem_product.mp hu).1,u,he⟩
  rintro ⟨j,hj,e,he,u,hu⟩
  exact ⟨(j,e,u),mem_product.mpr ⟨hj,mem_product.mpr ⟨he,mem_univ _⟩⟩,hu⟩

def visible (X : Finset (Site L)) (z : Film (Site L) K n m) :=
  ∃ x ∈ X, ∃ j, (j,x) ∈ support z

def strays (hk : 2 ≤ K) (n d : ℕ) (J : Finset (Fin (m+1))) (X : Finset (Site L)) :=
  ((particles L K n m).objects univ).filter fun z =>
    visible X z ∧ z ∉ launches hk n d J (touches X)

def blinks (hk : 2 ≤ K) (n m : ℕ) (X : Finset (Site L)) :=
  (touches X ×ˢ (univ : Finset (Stamp n m))).image fun p => blinkFilm hk p.1 p.2

theorem stray_cover (hk : 2 ≤ K) (hL : 3 ≤ L) (hd : d ≤ m+1)
    {J : Finset (Fin (m+1))} (hJ : 0 ∉ J) {X : Finset (Site L)}
    {z : Film (Site L) K n m} (hz : z ∈ strays hk n d J X) (hw : localRate r w h z ≠ 0) :
    (visible X z ∧ Thin.rare d z) ∨
    (∃ c ∈ Jᶜ ×ˢ (cubicGraph L).near X, c ∈ support z) ∨ z ∈ blinks hk n m X := by
  obtain ⟨_,hv,hn⟩ := mem_filter.mp hz
  by_cases he : Thin.rare d z
  · exact Or.inl ⟨hv,he⟩
  right
  by_cases hf : ∃ c ∈ Jᶜ ×ˢ (cubicGraph L).near X, c ∈ support z
  · exact Or.inl hf
  right
  obtain ⟨x,hx,j,hj⟩ := hv
  have hn' (l : Fin (m+1)) (v : Site L) (hv : v ∈ (cubicGraph L).hood x)
      (ht : (l,v) ∈ support z) : l ∈ J := by
    by_contra hl
    exact hf ⟨(l,v),mem_product.mpr ⟨mem_compl.mpr hl,
      (cubicGraph L).mem_near.mpr ⟨x,hx,hv⟩⟩,ht⟩
  have hc := closed_of_ne hw
  have hr : Routed (cubicGraph L) z := film_routed (supported_traffic _) hw
  unfold Thin.rare at he
  push Not at he
  have hi := unit_around_two hc hr (he.2.trans_le hd) he.1 hj
    (fun v hv ht => hJ (hn' _ v hv ht))
  obtain ⟨P,hp,hfit⟩ := Trip.extract hc hi he.1
  obtain ⟨e,hs,ht⟩ := hfit.neighbor hp hL hw
  rw [hfit.support_eq hp,Trip.mem_area] at hj
  have hv : e ∈ touches X := by
    rw [mem_touches,hs,ht]
    rcases hj.2 with rfl|rfl <;> tauto
  have ha : P.a.1 ∈ J := hn' _ x ((cubicGraph L).self x)
    (by rw [hfit.support_eq hp,Trip.mem_area]; exact ⟨⟨le_rfl,hj.1.1.trans hj.1.2⟩,hj.2⟩)
  have hsz : P.area.card < d := by rw [← hfit.support_eq hp]; exact he.2
  have hfilm := hfit.eq_film hp hk
  rcases Trip.reconstruct hp hs ht hsz with hb|⟨u,hb⟩
  · exact mem_image.mpr ⟨(e,P.a),mem_product.mpr ⟨hv,mem_univ _⟩,
      (congrArg (fun R : Trip (Site L) n m => R.film hk) hb).symm.trans hfilm.symm⟩
  exact (hn (mem_launches.mpr ⟨_,ha,e,hv,u,
    (congrArg (fun R : Trip (Site L) n m => R.film hk) hb).symm.trans hfilm.symm⟩)).elim

end Mott
