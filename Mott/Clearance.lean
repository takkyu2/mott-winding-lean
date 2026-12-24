module

public import Mott.WindowBound
public import Mott.StrayRate
public import Mott.DistanceFilm

/-! # Disjoint spatial neighborhoods pay for multiple hits by one object -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}

variable {ι : Type} {I : Finset ι} {X Y : Finset (Site L)} {W : ι → Finset (Site L)}
  {R : ℕ} {s : ℝ}


theorem ringSep_triangle (x y z : Fin L) : ringSep x z ≤ ringSep x y + ringSep y z := by
  unfold ringSep Nat.dist; omega

theorem sep_triangle (x y z : Site L) :
    separation x z ≤ separation x y + separation y z := by
  unfold separation
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => ringSep_triangle (x i) (y i) (z i)

theorem cylinder_sep (x : Site L) {c d : Cell (Site L) m}
    (he : d ∈ ((cubicGraph L).cylinder m).hood c) :
    separation x d.2 ≤ separation x c.2 + 1 := by
  rcases mem_insert.mp he with rfl|he
  · exact Nat.le_succ _
  rcases mem_insert.mp he with rfl|he
  · exact Nat.le_succ _
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  exact (cubic_sep x hv).2

theorem connected_level {A : Finset (Cell (Site L) m)}
    (ha : ((cubicGraph L).cylinder m).Connected A)
    {x y : Site L} {j l : Fin (m+1)} (hx : (j,x) ∈ A) (hy : (l,y) ∈ A)
    (h : R ≤ separation x y) : ∃ c ∈ A, separation x c.2 = R := by
  by_contra hn
  let B := A.filter fun c => separation x c.2 < R
  have hn' (c) (hc : c ∈ A) : separation x c.2 ≠ R := fun e => hn ⟨c,hc,e⟩
  have hs : ((cubicGraph L).cylinder m).Sealed A B := by
    intro c hc d hd he
    have ht := (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨hd,lt_of_le_of_ne
      ((cylinder_sep x he).trans (Nat.succ_le_of_lt ht)) (hn' d hd)⟩
  have hp : 0 < R := Nat.pos_of_ne_zero (fun e => hn' _ hx ((sep_self x).trans e.symm))
  have hc : (j,x) ∈ B := mem_filter.mpr ⟨hx,(sep_self x).trans_lt hp⟩
  have hh := ha.2 _ hx B hs (fun v _ hv => (mem_singleton.mp hv).symm ▸ hc) hy
  exact not_lt.mpr h (mem_filter.mp hh).2

def halo (A : Finset (Cell (Site L) m)) (R : ℕ) (X : Finset (Site L)) :=
  A.filter fun c => ∃ x ∈ X, separation x c.2 < R

def far (R : ℕ) (X Y : Finset (Site L)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, 2*R ≤ separation x y

def spaced (R : ℕ) (I : Finset ι) (W : ι → Finset (Site L)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → far R (W i) (W j)

theorem far.disjoint (h : far R X Y) (A : Finset (Cell (Site L) m)) :
    Disjoint (halo A R X) (halo A R Y) := by
  refine disjoint_left.mpr fun c hc hd => ?_
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hc).2
  obtain ⟨y,hy,hf⟩ := (mem_filter.mp hd).2
  have hh := h x hx y hy
  have hs := sep_triangle x c.2 y
  rw [sep_symm c.2] at hs
  omega

theorem far.edges (h : far R X Y) (hr : 1 ≤ R) : Disjoint (touches X) (touches Y) := by
  refine disjoint_left.mpr fun e he hf => ?_
  have hs := (cubic_sep (src e) (cubicGraph_edge e)).2
  rw [sep_self] at hs
  rcases mem_touches.mp he with hx|hx <;> rcases mem_touches.mp hf with hy|hy <;>
    have hh := h _ hx _ hy
  · rw [sep_self] at hh; omega
  · omega
  · rw [sep_symm] at hh; omega
  · rw [sep_self] at hh; omega

theorem far.card {A : Finset (Cell (Site L) m)} (h : far R X Y)
    (ha : ((cubicGraph L).cylinder m).Connected A)
    (hx : ∃ x ∈ X, ∃ j, (j,x) ∈ A) (hy : ∃ y ∈ Y, ∃ l, (l,y) ∈ A) :
    R ≤ (halo A R X).card := by
  obtain ⟨x,hx,j,hj⟩ := hx
  obtain ⟨y,hy,l,hl⟩ := hy
  have he : range R ⊆ (halo A R X).image (fun c => separation x c.2) := by
    intro r hr
    have hh := h x hx y hy
    have ht := mem_range.mp hr
    obtain ⟨c,hc,hk⟩ := connected_level ha hj hl (R := r) (by omega)
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,x,hx,by rw [hk]; exact ht⟩,hk⟩
  simpa only [card_range] using (card_le_card he).trans card_image_le

open Catalogue

theorem spaced.budget {A : Finset (Cell (Site L) m)}
    (h : spaced R I W) (ha : ((cubicGraph L).cylinder m).Connected A)
    (f : ι → Prop) (hf : ∀ i ∈ I, f i → ∃ x ∈ W i, ∃ j, (j,x) ∈ A)
    (hs : 0 ≤ s) (hr : s ≤ R) :
    s * ∑ i ∈ I, flag (f i) ≤ s + A.card := by
  classical
  let T := I.filter f
  have he : ∑ i ∈ I, flag (f i) = T.card := by
    unfold flag; rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  by_cases hh : T.card ≤ 1
  · have ht : (T.card:ℝ) ≤ 1 := by exact_mod_cast hh
    exact (mul_le_of_le_one_right hs ht).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hd : ∀ i ∈ T, R ≤ (halo A R (W i)).card := by
    intro i hi
    obtain ⟨j,hj,hne⟩ := exists_mem_ne (s := T) (by omega) i
    obtain ⟨hi,fi⟩ := mem_filter.mp hi
    obtain ⟨hj,fj⟩ := mem_filter.mp hj
    exact (h i hi j hj hne.symm).card ha (hf i hi fi) (hf j hj fj)
  have hc : R*T.card ≤ A.card := by
    have hsub : T.biUnion (fun i => halo A R (W i)) ⊆ A := by
      intro c hc
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
      exact (mem_filter.mp hi).1
    have hg := card_le_card hsub
    rw [card_biUnion (fun i hi j hj hne =>
      (h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne).disjoint A)] at hg
    simpa [Nat.mul_comm] using (sum_le_sum hd).trans hg
  exact ((mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) T.card)).trans
    (by exact_mod_cast hc : (R:ℝ)*T.card ≤ A.card)).trans (le_add_of_nonneg_left hs)

end Mott
