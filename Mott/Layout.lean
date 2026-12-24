module

public import Mott.FitRow

/-! # Geometric data and simultaneous use of the spatial estimate on every row -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}


structure Layout (H : ℕ) where
  b : ℕ
  d : ℕ
  h : ℕ
  n : ℕ
  B : ℕ
  K : ℕ
  a : ℕ
  σ : ℝ
  o : Point
  side : H = b^h
  scale : BoxGrid.Regime b σ
  growth : 2 ≤ σ
  height : n ≤ d
  positive : 0 < K
  speed : 16 ≤ B
  room : 54*K ≤ B/16
  gap : 32*B < H

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}


namespace Layout
variable (ℓ : Layout H)
def capacity := (2:ℕ)^ℓ.n
def cost := spatialCost ℓ.b ℓ.σ ℓ.B (travelCost ℓ.B ℓ.a)
def trace (G : ℕ → Point → Prop) := Inside ℓ.b ℓ.d ℓ.o G
def light {α : Type} (K : ℝ) (T : Finset α) (f : α → Point) :=
  Sparse ℓ.b ℓ.d ℓ.σ K T f
def blocks := tiles (ℓ.b^ℓ.d) ℓ.o

theorem base_pos : 0 < ℓ.b := lt_of_lt_of_le (by decide) ℓ.scale.wide

include ℓ in
theorem width : 0 < H := by have := ℓ.gap; omega

theorem nonneg : 0 ≤ ℓ.cost :=
  spatialCost_nonneg _ _ _ (travelCost_nonneg _ _)

theorem cap : 0 < ℓ.capacity := by unfold capacity; positivity

end Layout

def pins (F : Atlas ι p N M H) (U : Finset Point) :=
  (univ ×ˢ U.biUnion (tiles H)).image (fun w => F.mark w.1 w.2)

theorem mem_pins (hx : parent H x ∈ U) (hh : 0 < H) :
    F.mark i x ∈ F.pins U := mem_image.mpr ⟨(i,x),mem_product.mpr
      ⟨mem_univ _,mem_biUnion.mpr ⟨_,hx,(mem_tiles hh).mpr rfl⟩⟩,rfl⟩

theorem cutoff : OnCuts (F.pins U) := by
  intro z hz
  obtain ⟨w,_,rfl⟩ := mem_image.mp hz
  rfl

theorem pins_size (F : Atlas ι p N M H) (U : Finset Point) :
    (F.pins U).card ≤ (M+1)*H^3*U.card := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_fin,mul_assoc,mul_comm (H^3)]
  exact Nat.mul_le_mul_left _ (card_biUnion_le.trans_eq
    (by simp only [tiles_card,sum_const,smul_eq_mul]))

structure Ground (F : Atlas ι p N M H) (ℓ : Layout H) (Y : Survey (Port p N M))
    (P : Finset (Port p N M)) (c : Toss ι) (G : ℕ → Point → Prop) : Prop where
  inspect : F.Inspects ℓ.B ℓ.K Y
  range : Y.limit*ℓ.B+8*ℓ.B ≤ H
  cuts : OnCuts P
  layers : Layered ℓ.b ℓ.d G
  fit : ∀ i X, G 0 X → F.FitRow ℓ.B ℓ.K ℓ.a P c i X
  absorb : ∃ Z : Finset Point, ℓ.light 1 Z id ∧ (∀ X ∈ Z, ℓ.trace G X) ∧
    ℓ.capacity ≤ 2*Z.card ∧ F.pins Z ⊆ P ∧ Disjoint Y.starts (F.pins Z)

def sampleAt (F : Atlas ι p N M H) (ℓ : Layout H) (Y : Survey (Port p N M))
    (P : Finset (Port p N M)) (c : Toss ι) (G : ℕ → Point → Prop) (i : Fin (M+1))
    (x : Point) :=
  ℓ.trace G (parent H x) ∧ Safe H (32*ℓ.B) (G 0) x ∧ F.stays Y P c i x

namespace Ground
variable (h : F.Ground ℓ Y P c G)
include h

theorem place : Room H ℓ.B ℓ.K Y := ⟨ℓ.speed,ℓ.room,ℓ.gap,h.range⟩

variable [Fintype ι] (I : Current Y F.machine P c)
  {V : Finset E} {f : E → Point} {D : ℝ}

theorem row (hd : 0 ≤ D) (hs : ℓ.light D V (parent H ∘ f))
    (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hf : ∀ v ∈ V, F.sampleAt ℓ Y P c G i (f v)) :
    ∑ v ∈ V, F.value I i (f v)^2 ≤ ℓ.cost * D * rowDebit I i := by
  obtain ⟨Z,hz,ha,hm,hp,he⟩ := h.absorb
  have hw (x : Point) (hx : parent H x ∈ Z) (_ : F.stays Y P c i x) :
      F.value I i x = 0 := by
    have hh : F.mark i x ∈ F.pins Z := mem_pins hx ℓ.width
    rw [value,I.pin (hp hh),flag_zero (disjoint_right.mp he hh)]
  exact (h.inspect.terrain h.place (h.fit i) I h.cuts).sample ℓ.side ℓ.scale ℓ.growth h.layers
    hd hs hf hz ha hw (by exact_mod_cast hm) hn (bill_sum I i)

end Ground
end Atlas
end Mott
