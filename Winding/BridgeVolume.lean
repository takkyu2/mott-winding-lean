module

public import Winding.BridgeBill

/-! # Positive volume of eligible time-zero blocks in the initial chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Bridge
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G A' E' : Point → Prop}
open Shell
variable {f f' : ℕ → Point} {J : Finset ℕ} {i : Axis}

def good (ℓ : Layout H) (A E : Point → Prop) :=
  ℓ.blocks.filter (clean ℓ A E)

theorem good_iff : X ∈ good ℓ A E ↔ clean ℓ A E X :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(h.1 _ (.refl _ _)).1,h⟩⟩

theorem majority (hb : 32768 ≤ ℓ.b) (ha : calm ℓ A) (he : calm ℓ E)
    (hf : Segment ℓ f p) :
    chunk ℓ.b ℓ.n ≤ 2*∑ i ∈ range (chunk ℓ.b ℓ.n), if clean ℓ A E (f i) then 1 else 0 := by
  let I := range (chunk ℓ.b ℓ.n)
  have h₁ := half hb ha he hf (filter_subset (fun i => ¬clean ℓ A E (f i)) I)
    (fun i hi => (mem_filter.mp hi).2)
  have h₂ := card_filter_add_card_filter_not (s := I) (fun i => clean ℓ A E (f i))
  have h₃ : I.card = chunk ℓ.b ℓ.n := card_range _
  change chunk ℓ.b ℓ.n ≤ 2*∑ i ∈ I, if clean ℓ A E (f i) then 1 else 0
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  omega

theorem volume (hc : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2)
    (ha : calm ℓ A) (he : calm ℓ E) : stride ℓ ^ 3 ≤ 2*(good ℓ A E).card := by
  let V := cube (start ℓ) (stride ℓ)
  have h₁ (p) (hp : p ∈ V) : Segment ℓ (diagonal p) p :=
    segment hc ho fun j => by
      have := cube_mem.mp hp j
      simp only [start] at this
      omega
  have h₂ (i : ℕ) :
      (∑ p ∈ V, if clean ℓ A E (diagonal p i) then (1:ℕ) else 0) ≤ (good ℓ A E).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    refine card_le_card_of_injOn (fun p => diagonal p i)
      (fun _ h => good_iff.mpr (mem_filter.mp h).2) ?_
    exact fun p _ q _ h => funext fun j => Nat.add_right_cancel (congrFun h j)
  have h₃ := sum_le_sum (fun p hp => majority (plenty hc) ha he (h₁ p hp))
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at h₃
  have h₄ := h₃.trans (Nat.mul_le_mul_left 2 (sum_le_sum (fun i _ => h₂ i)))
  rw [sum_const,smul_eq_mul,card_range,show V.card = stride ℓ ^ 3 from cube_size _ _] at h₄
  apply Nat.le_of_mul_le_mul_right _ (chunk_pos ℓ.base_pos ℓ.n)
  exact h₄.trans_eq (by ring)

end Mott.Wind.Bridge
