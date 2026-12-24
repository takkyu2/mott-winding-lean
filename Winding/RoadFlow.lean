module

public import Winding.RoadTiles

/-! # The two components of the dual flow on the band -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Road
open Probe BoxGrid Chime Atlas Passage
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι]
  {L H g c z n k : ℕ} [NeZero L] {ℓ : Layout H} {i : Axis}
  {x y s t : Site L} {Q : Finset α → Site L → ℕ} {J C K : ℝ}
  {T A : Finset α} {u : ℕ → Site L}
variable {E : Site L → Site L → Finset α → ι → ℝ} {b : Site L → ι → ℝ}
  {W : ι → ℝ} {U : Site L → ℝ}


def fieldFor (ℓ : Layout H) (i : Axis) (Q : Finset α → Site L → ℕ) (K : ℝ)
    (E : Site L → Site L → Finset α → ι → ℝ) :=
  bundle (tiles ℓ L) (duty ℓ i Q K) (profile ℓ i Q) (corner ℓ i false true)
    (corner ℓ i false false) (fun t => E (corner ℓ i false false t) (corner ℓ i true false t)) +
  bundle (tiles ℓ L) (duty ℓ i Q K) (profile ℓ i Q) (corner ℓ i false true)
    (corner ℓ i true true) (fun t => E (corner ℓ i true false t) (corner ℓ i true true t))

def congestion (H : ℕ) (C : ℝ) := 2*((scale H:ℝ)*C)
def deviation (H : ℕ) (C K : ℝ) := 2*travel (scale H) C K

omit [NeZero L] in
theorem congestion_pos (h : 0 < H) (hc : 0 < C) : 0 < congestion H C := by
  unfold congestion scale
  positivity

theorem field_charge (h : Climb ℓ g c z L) (i : Axis) (hq : Rates Q C)
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hq' : ∀ T s, Q T s ≤ 1)
    (he : ∀ s t, separation s t ≤ 1 → ∀ T j, |E s t T j| ≤ b s j)
    (hn : ∀ s j, 0 ≤ b s j)
    (hrow : ∀ s, ∑ j, b s j ≤ C) (hcol : ∀ j, ∑ s, b s j ≤ C)
    (hvar : ∀ s t, separation s t ≤ 1 → Changes (E s t) C) :
    charge (congestion H C) (congestion H C * (L:ℝ)^3)
      (deviation H C K * (L:ℝ)^3) (fieldFor ℓ i Q K E) := by
  have hm : 0 < scale H := by have := ℓ.width; unfold scale; positivity
  have hv {a d e F : Bool}
      (had : ∀ v : Tile L, separation (corner ℓ i a false v) (corner ℓ i d e v) ≤ 1)
      (hde : ∀ v : Tile L, separation (corner ℓ i false true v) (corner ℓ i F F v) ≤ 1) :
      charge ((scale H:ℝ)*C) (scale H*C*Fintype.card (Site L))
        (travel (scale H) C K * Fintype.card (Site L))
      (bundle (tiles ℓ L) (duty ℓ i Q K) (profile ℓ i Q) (corner ℓ i false true)
        (corner ℓ i F F) (fun v => E (corner ℓ i a false v) (corner ℓ i d e v))) := by
    exact bundle_charge (b := fun v => b (corner ℓ i a false v)) hq hc (allowed ℓ) hk
      (target_mild h i) hm (corner_inj h i _ _) (corner_inj h i _ _)
      (fun t _ => he _ _ (had t)) (fun _ _ => hrow _)
      (fun j => (inject_sum (corner_inj h i a false) (fun s => b s j) (fun _ => hn _ j)).trans
        (hcol j))
      (fun v _ => hvar _ _ (had v))
      (fun v ht _ => height_bound hq' (corner_strip h ht _ _ _) (corner_strip h ht _ _ _) (hde v))
  have h₁ := hv (a := false) (d := true) (e := false) (F := false)
    (horizontal ℓ i false) (fun v => (sep_symm _ _).trans_le (vertical ℓ i false v))
  have h₂ := hv (a := true) (d := true) (e := true) (F := true)
    (vertical ℓ i true) (horizontal ℓ i true)
  simpa only [site_card,Nat.cast_pow,congestion,deviation,mul_assoc,fieldFor] using h₁.add h₂

end Mott.Wind.Road
