module

public import Mott.Lottery
public import Mott.WindowGas

/-! # Giving each usable layer one categorical trial -/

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

variable {τ : Type} [Fintype τ] [DecidableEq τ]


structure Calendar (τ : Type) (m d : ℕ) where
  layer : τ ↪ Fin (m+1)
  start : ∀ i, layer i ≠ 0
  room : ∀ i, Mott.room d (layer i)

namespace Calendar
variable (B : Calendar τ m d) {hk : 2 ≤ K} {hL : 3 ≤ L}

def layers := univ.map B.layer

omit [DecidableEq τ] in
theorem mem_layers : j ∈ B.layers ↔ ∃ i, B.layer i = j := by simp [layers]

omit [DecidableEq τ] in
theorem layers_card : B.layers.card = Fintype.card τ := by simp [layers]

omit [DecidableEq τ] in
theorem zero_out : 0 ∉ B.layers := by
  rw [mem_layers]; exact fun ⟨i,hi⟩ => B.start i hi

omit [DecidableEq τ] in
theorem safe (hj : j ∈ B.layers) : Mott.room d j := by
  obtain ⟨i,rfl⟩ := B.mem_layers.mp hj
  exact B.room _

def grid (hk : 2 ≤ K) (hL : 3 ≤ L) (n : ℕ) (X : Finset (Site L)) :
    MarkGrid τ (touches X) (Detail n d) (Film (Site L) K n m) where
  build i e := ringFilm hk e.val (B.layer i)
  inj := by
    intro i j e f u v he
    obtain ⟨h₁,h₂,h₃⟩ := ring_inj hk hL (B.room i) (B.room j) he
    exact ⟨B.layer.injective h₂,Subtype.ext h₁,h₃⟩

omit [NeZero K] [DecidableEq τ] in
theorem grid_pool (hk : 2 ≤ K) (hL : 3 ≤ L) (n : ℕ) (X : Finset (Site L)) :
    (B.grid hk hL n X).pool = launches hk n d B.layers (touches X) := by
  ext z
  rw [MarkGrid.pool,mem_image,mem_launches]
  constructor
  · rintro ⟨⟨i,e,u⟩,_,rfl⟩
    exact ⟨_,B.mem_layers.mpr ⟨i,rfl⟩,e.val,e.property,u,rfl⟩
  rintro ⟨j,hj,e,he,u,rfl⟩
  obtain ⟨i,rfl⟩ := B.mem_layers.mp hj
  exact ⟨(i,⟨e,he⟩,u),mem_univ _,rfl⟩

omit [NeZero K] [Fintype τ] [DecidableEq τ] in
theorem grid_level (hk : 2 ≤ K) (hL : 3 ≤ L) (n : ℕ) (X : Finset (Site L)) (r w h : ℝ) :
    (B.grid hk hL n X).Level (localRate r w h) (bellRate n d r w) :=
  fun i e => ring_rate_sum hk hL e.val (B.room i) n r w h

abbrev Clock (τ : Type) (X : Finset (Site L)) := τ → Option ↥(touches X)

def pass (hk : 2 ≤ K) (hL : 3 ≤ L) (X : Finset (Site L)) (test : Clock τ X → Prop)
    (A : Finset (Film (Site L) K n m)) :=
  (B.grid hk hL n X).accepts test (A.filter (visible X))

omit [DecidableEq τ] in
theorem launch_visible (hk : 2 ≤ K) (hL : 3 ≤ L) {z : Film (Site L) K n m}
    (hz : z ∈ launches hk n d B.layers (touches X)) : visible X z := by
  obtain ⟨j,hj,e,he,u,rfl⟩ := mem_launches.mp hz
  have hl := layer_le_of_serial (bell_later e (B.safe hj) u).le
  have hh : j ∈ Icc j (bell e j u).b.1 := mem_Icc.mpr ⟨le_rfl,hl⟩
  rcases mem_touches.mp he with he|he
  · refine ⟨src e,he,j,?_⟩
    rw [ring_support hk hL e (B.safe hj)]
    exact mem_product.mpr ⟨hh,mem_insert_self _ _⟩
  refine ⟨dst e,he,j,?_⟩
  rw [ring_support hk hL e (B.safe hj)]
  exact mem_product.mpr ⟨hh,mem_insert_of_mem (mem_singleton_self _)⟩

omit [DecidableEq τ] in
theorem fail (hk : 2 ≤ K) (hL : 3 ≤ L) {X : Finset (Site L)} {test : Clock τ X → Prop}
    {A : Finset (Film (Site L) K n m)} (hA : A ∈ (particles L K n m).bags univ)
    (hf : ¬ B.pass hk hL X test A) :
    ¬ (B.grid hk hL n X).accepts test (A ∩ launches hk n d B.layers (touches X)) ∨
      ∃ z ∈ A, z ∈ strays hk n d B.layers X := by
  by_cases hh : ∃ z ∈ A, z ∈ strays hk n d B.layers X
  · exact Or.inr hh
  left
  have he : A.filter (visible X) = A ∩ launches hk n d B.layers (touches X) := by
    ext z; rw [mem_filter,mem_inter]
    refine and_congr_right fun hz => ⟨fun hv => ?_,B.launch_visible hk hL⟩
    exact by_contra fun hn => hh ⟨z,hz,mem_filter.mpr
      ⟨((Catalogue.mem_bags _).mp hA).1 hz,hv,hn⟩⟩
  unfold pass at hf
  rwa [he] at hf

omit [NeZero K] in
theorem proposal_bound (hk : 2 ≤ K) (H : Thin L r w h)
    (ha : 0 ≤ bellRate n d r w) (test : Clock τ X → Prop) :
    let G := B.grid hk H.large n X
    let b := load ↥(touches X) (bellRate n d r w)
    let P := ((lottery (touches X) ha).rows τ).law
    Catalogue.proposal (localRate r w h) (launches hk n d B.layers (touches X))
        (fun A => flag (¬G.accepts test A)) ≤
      (Fintype.card τ * b^2 + P.event (fun x => ¬test x)) *
        Catalogue.freeZ (localRate r w h) (launches hk n d B.layers (touches X)) := by
  intro G b P
  rw [← B.grid_pool hk H.large]
  exact G.lost H.nonneg ha (B.grid_level _ _ _ _ _ _ _) test

end Calendar
end Mott
