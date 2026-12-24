module

public import Winding.PlotAdd

/-! # Averaging over possible centres without any independence assumption -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V W : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}

def failures (ℓ : Layout H) (k : ℕ) (A : Point → Prop) :=
  ℓ.blocks.filter fun X => unsafeHere ℓ.b k X A

def excess (ℓ : Layout H) (k : ℕ) (A : Point → Prop) :=
  ((ℓ.blocks.card : ℝ) * density ℓ.b k) * 2 < (failures ℓ k A).card

def room (ℓ : Layout H) (U : Finset Point) (X : Point) :=
  X ∉ exclude ℓ.b ℓ.n U

theorem still_many (h : Climb ℓ g u z L) (hk : k ≤ ℓ.n) (hu : U.card ≤ ℓ.capacity)
    (he : excess ℓ k A) :
    (ℓ.blocks.card:ℝ) * density ℓ.b k ≤
      ((ℓ.blocks.filter fun X => room ℓ U X ∧ unsafeHere ℓ.b k X A).card:ℝ) := by
  have hi : failures ℓ k A ⊆ exclude ℓ.b ℓ.n U ∪
      ℓ.blocks.filter (fun X => room ℓ U X ∧ unsafeHere ℓ.b k X A) := by
    intro X hX
    by_cases hh : X ∈ exclude ℓ.b ℓ.n U
    · exact mem_union_left _ hh
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    exact mem_union_right _ (mem_filter.mpr ⟨h₁,hh,h₂⟩)
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hi).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  unfold excess at he
  linarith only [he,hh,exclude_paid h hk hu]

def already (ℓ : Layout H) (k : ℕ) (test : Ω → Point → Prop) (U : Finset Point) (ω : Ω) :=
  excess ℓ k (test ω) ∧ misses test U ω

def trial (ℓ : Layout H) (k : ℕ) (test : Ω → Point → Prop) (U : Finset Point)
    (X : Point) (ω : Ω) :=
  already ℓ k test U ω ∧ room ℓ U X ∧ unsafeHere ℓ.b k X (test ω)

theorem charged (h : Climb ℓ g u z L) (hk : k ≤ ℓ.n) (hu : U.card ≤ ℓ.capacity)
    (P : Weighted Ω) (test : Ω → Point → Prop) :
    (ℓ.blocks.card:ℝ) * density ℓ.b k * P.event (already ℓ k test U) ≤
      ∑ X ∈ ℓ.blocks, P.event (trial ℓ k test U X) := by
  simp only [Weighted.event_flag]
  rw [← P.eval_sum ℓ.blocks (fun X ω => flag (trial ℓ k test U X ω)),← P.eval_mul]
  refine P.eval_mono fun ω _ => ?_
  by_cases he : already ℓ k test U ω
  · rw [flag_one he,mul_one]
    simp only [trial,he,true_and]
    rw [flag_count]
    exact still_many h hk hu he.1
  rw [flag_zero he,mul_zero]
  exact sum_nonneg fun _ _ => flag_nonneg _

theorem charged_bound (h : Climb ℓ g u z L) (hk : k ≤ ℓ.n) (hu : U.card ≤ ℓ.capacity)
    (hc : ∀ X, P.event (trial ℓ k test U X) ≤ density ℓ.b k * D) :
    P.event (already ℓ k test U) ≤ D := by
  have hh := (charged h hk hu P test).trans (sum_le_sum fun X _ => hc X)
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hh
  have hb : 0 < ℓ.blocks.card := by rw [Layout.blocks,tiles_card]; exact pow_pos (pow_pos ℓ.base_pos _) _
  exact le_of_mul_le_mul_left hh (mul_pos (Nat.cast_pos.mpr hb) (density_pos ℓ.base_pos _))

end Mott.Wind.Plots
