module

public import Mott.Frame

/-! # The physical register of isolated exchanges in a closed history -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]


structure Book (τ : Type) (L K n m p d : ℕ) [NeZero K] where
  large : 3 ≤ L
  two : 2 ≤ K
  slots : p ≤ K
  z : Film (Site L) K n m
  closed : Closed z
  routed : Routed (cubicGraph L) z
  packed : pieces (cubicGraph L) z ∈ (particles L K n m).bags univ
  chart : Chart slots z
  cal : Calendar τ m d

namespace Book
variable (B : Book τ L K n m p d) {x y : Site L} {t u : Stamp n m}
  {l : Fin (m+1)} {π : Reel p n m}

def bag := pieces (cubicGraph L) B.z

abbrev Mark (B : Book τ L K n m p d) :=
  {q : τ × Edge L × Detail n d //
    ringFilm B.two q.2.1 (B.cal.layer q.1) q.2.2 ∈ B.bag}

def path (i : B.Mark) := bell i.val.2.1 (B.cal.layer i.val.1) i.val.2.2
def piece (i : B.Mark) := (B.path i).film B.two

theorem in_bag (i : B.Mark) : B.piece i ∈ B.bag := i.property

theorem valid (i : B.Mark) : (B.path i).Valid :=
  bell_valid B.large _ (B.cal.room _) _

theorem later (i : B.Mark) : serial (B.path i).a < serial (B.path i).b :=
  bell_later _ (B.cal.room _) _

theorem start (i : B.Mark) : (B.path i).a.1 ≠ 0 := B.cal.start i.val.1

theorem injective : Function.Injective B.piece := by
  rintro ⟨⟨a,e,u⟩,ha⟩ ⟨⟨b,f,v⟩,hb⟩ h
  have he : ringFilm B.two e (B.cal.layer a) u = ringFilm B.two f (B.cal.layer b) v := h
  obtain ⟨rfl,h₁,rfl⟩ := ring_inj B.two B.large (B.cal.room a) (B.cal.room b) he
  exact Subtype.ext (Prod.ext (B.cal.layer.injective h₁) rfl)

def Covers (i : B.Mark) (l : Fin (m+1)) (x : Site L) :=
  (B.path i).a.1 ≤ l ∧ l ≤ (B.path i).b.1 ∧ (x = (B.path i).x ∨ x = (B.path i).y)

theorem covers_iff (i : B.Mark) :
    B.Covers i l x ↔ (l,x) ∈ support (B.piece i) := by
  have he := (Trip.film_fits (B.valid i) B.two).support_eq (B.valid i)
  rw [Covers,piece,he,Trip.area,mem_product,mem_Icc,mem_insert,mem_singleton,and_assoc]

theorem covers_of_serial (i : B.Mark) (h₁ : serial (B.path i).a ≤ serial t)
    (h₂ : serial t ≤ serial (B.path i).b) (hx : x = (B.path i).x ∨ x = (B.path i).y) :
    B.Covers i t.1 x := ⟨layer_le_of_serial h₁,layer_le_of_serial h₂,hx⟩

theorem covers_at (i : B.Mark) (hx : x = (B.path i).x ∨ x = (B.path i).y) :
    B.Covers i (B.path i).a.1 x := B.covers_of_serial i le_rfl (B.valid i).order hx

theorem exclusive {i j : B.Mark} (hi : B.Covers i l x) (hj : B.Covers j l x) :
    i = j := by
  apply B.injective
  by_contra h
  have he := ((particles L K n m).mem_bags.mp B.packed).2 _ (B.in_bag i) _ (B.in_bag j) h
  exact disjoint_left.mp he ((particles L K n m).graph.subset_near _ ((B.covers_iff i).mp hi))
    ((B.covers_iff j).mp hj)

theorem at_row (i : B.Mark) (hi : B.Covers i t.1 x) :
    atTime B.z t x = atTime (B.piece i) t x := by
  have he := ((mem_pieces B.routed).mp (B.in_bag i)).2.2.2
  exact (splice_in (u := blank) ((B.covers_iff i).mp hi) t.2).symm.trans
    (congrArg (fun z => atTime z t x) he)

def Regular (x : Site L) := ∀ l, (l,x) ∈ support B.z → ∃ i, B.Covers i l x

theorem quiet (h : B.Regular x) (hv : ∀ i, ¬ B.Covers i t.1 x) :
    atTime B.z t x = idle x := by
  apply vacant_row
  intro hx
  obtain ⟨i,hi⟩ := h _ hx
  exact hv i hi

theorem quiet_zero (h : B.Regular x) :
    atTime B.z (0,0) x = idle x := by
  apply B.quiet h
  intro i hi
  exact B.start i (le_antisymm hi.1 (Fin.zero_le _))

end Book
end Mott
