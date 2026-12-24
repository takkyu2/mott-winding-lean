module

public import Winding.LinePrice

/-! # Bounded overlap globally and within each window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Atlas Shell
variable {H R V a k b : ℕ} {ℓ : Layout H} {x y z p X : Point}
  {A E : Point → Prop} {f e : Point → ℝ} {σ C w : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point} {w₀ : β → ℝ} {Z : Finset Point}

def slots (H : ℕ) : ℝ := ((2*65+1:ℕ):ℝ)^3 * (H:ℝ)^3

theorem slots_nonneg (H : ℕ) : 0 ≤ slots H := by unfold slots; positivity

theorem slots_count (hh : 0 < H) (Z : Finset Point) (y : Point) (r : ℕ) :
    ∑ x ∈ Z, flag (Near r (parent H x) y) ≤ ((2*r+1:ℕ):ℝ)^3 * (H:ℝ)^3 := by
  let U := Z.filter (fun x => Near r (parent H x) y)
  have hp (x) (hx : x ∈ U) : parent H x ∈ ball r y := by
    rw [mem_ball]
    exact Near.symm (mem_filter.mp hx).2
  have hq (z) (_ : z ∈ ball r y) : (U.filter fun x => parent H x = z).card ≤ H^3 := by
    rw [← tiles_card H z]
    exact card_le_card fun _ h => (mem_tiles hh).mpr (mem_filter.mp h).2
  have hc := (count_by hp hq).trans (Nat.mul_le_mul_right _ (ball_card _ _))
  rw [flag_count]
  exact_mod_cast hc

def footprint (ℓ : Layout H) (C : ℝ) := markup ℓ C * slots H

theorem footprint_nonneg (ℓ : Layout H) (C : ℝ) : 0 ≤ footprint ℓ C :=
  mul_nonneg (markup_pos _ _) (slots_nonneg _)

theorem price_total (ℓ : Layout H) (C : ℝ) (J : Finset β)
    (a₀ : β → Point) (w₀ : β → ℝ) (Z : Finset Point) :
    ∑ x ∈ Z, priceAt ℓ C J a₀ w₀ x ≤ footprint ℓ C * ∑ j ∈ J, w₀ j ^ 2 := by
  unfold priceAt footprint fuel
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (markup_pos _ _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (slots_count ℓ.width _ _ 65) (sq_nonneg _)

theorem price_restrict (hz : ∀ x ∈ Z, Near R p (parent H x))
    {S : ℕ} (hr : R+65 ≤ S) (ℓ : Layout H) (C : ℝ) (J : Finset β)
    (a₀ : β → Point) (w₀ : β → ℝ) :
    ∑ x ∈ Z, priceAt ℓ C J a₀ w₀ x ≤ footprint ℓ C * fuel J a₀ w₀ S p := by
  let I := J.filter fun j => Near S p (a₀ j)
  have he : fuel J a₀ w₀ S p = ∑ j ∈ I, w₀ j ^ 2 := by
    unfold fuel I
    rw [sum_filter]
    simp [flag,ite_mul]
  have hm (x) (hx : x ∈ Z) : priceAt ℓ C J a₀ w₀ x = priceAt ℓ C I a₀ w₀ x := by
    unfold priceAt fuel
    congr 1
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro j hj hn
    rw [flag_zero (show ¬Near 65 (parent H x) (a₀ j) from fun h =>
      hn (mem_filter.mpr ⟨hj,((hz x hx).trans h).mono hr⟩)),zero_mul]
  rw [he,sum_congr rfl hm]
  exact price_total _ _ _ _ _ _

theorem localized (hb : 1024 ≤ ℓ.b) (hk : 0 < k) (p : Point)
    (C : ℝ) (J : Finset β) (a₀ : β → Point) (w₀ : β → ℝ) :
    localExpense ℓ ℓ.h (priceAt ℓ C J a₀ w₀) p k
      (footprint ℓ C * fuel J a₀ w₀ (window ℓ.b 32 k) p) := by
  intro y hy
  apply price_restrict (R := 2*ℓ.b^(460*k))
  · intro x hx
    rw [pow_add,← ℓ.side] at hx
    apply RoomAt.upper_tile hy
    rw [mem_tiles (pow_pos ℓ.base_pos _),← parent_mul]
    exact (mem_tiles (Nat.mul_pos ℓ.width (pow_pos ℓ.base_pos _))).mp hx
  have ht := pow_pos ℓ.base_pos (460*k)
  apply le_trans _ (Nat.pow_le_pow_right ℓ.base_pos
    (by omega : 460*k+1 ≤ 15*32*k))
  rw [pow_succ]
  have := Nat.mul_le_mul_left (ℓ.b^(460*k)) hb
  omega

end Mott.Wind.Lines
