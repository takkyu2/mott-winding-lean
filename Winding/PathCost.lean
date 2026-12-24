module

public import Winding.PathCount

/-! # Uniform covering cost for all starting sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L g u z b k n r m a l : ℕ} {ℓ : Layout H} {X Y Z x y : Point}
  {U V W : Finset Point} {I I' : Finset ℕ} {f : ℕ → Point} {A E : Point → Prop}
  {i j : ℕ} {θ : ℝ}

open Chime Passage Road
variable [NeZero L] {v : ℕ → Site L} {q : Site L → ℕ} {d₀ : Axis} {δ s t₀ : Site L}
variable {A₀ E₀ : ℕ → Point → Prop}


omit [NeZero L] in
theorem sites_paid (h : Climb ℓ g u z L) :
    (ℓ.blocks.card:ℝ) * (H:ℝ)^3 ≤ Fintype.card (Site L) := by
  have ht := h.volume
  rw [Layout.space,Layout.sideAt,Nat.cast_mul,mul_pow,mul_comm] at ht
  simpa only [Layout.blocks,tiles_card,Nat.cast_pow,site_card] using ht

theorem scale_cost (h : Climb ℓ g u z L) (ha : Tame ℓ A) (he : Tame ℓ E) (hj : j < ℓ.n)
    (δ : Site L) :
    ∑ s, ∑ X ∈ failures ℓ j A ∪ failures ℓ j E, fee H (chunk ℓ.b (j+1)) δ X s ≤
      (4 * 23^3 * (Fintype.card (Site L):ℝ)) * (1/2:ℝ)^j := by
  let R := (chunk ℓ.b (j+1):ℝ)
  let V := (Fintype.card (Site L):ℝ)
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ failures ℓ j A ∪ failures ℓ j E, (23:ℝ)^3 * R^4 * H^3 :=
      sum_le_sum fun _ _ => count_fee ℓ.width (chunk_pos ℓ.base_pos _) _ _
    _ ≤ (4*ℓ.blocks.card*density ℓ.b j)*(23^3 * R^4 * H^3) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (failed_count ha he hj) (by positivity)
    _ = (4*23^3 * ((ℓ.blocks.card:ℝ)*H^3)) * (density ℓ.b j * R^4) := by ring
    _ ≤ 4*23^3 * V * (1/2:ℝ)^j :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sites_paid h) (by positivity))
        (fee_density (by have := ℓ.scale.wide; omega) j)
        (mul_nonneg (density_pos ℓ.base_pos j).le (by positivity)) (by unfold V; positivity)

omit [NeZero L] in
theorem scale_series (n : ℕ) : ∑ j ∈ range n, (1/2:ℝ)^j ≤ 2 := by
  suffices ∑ j ∈ range n, (1/2:ℝ)^j + 2*(1/2:ℝ)^n = 2 by
    exact (le_add_of_nonneg_right (show (0:ℝ) ≤ 2*(1/2:ℝ)^n by positivity)).trans this.le
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih]

def budget (b : ℕ) := ((chartCount b:ℝ)+1) * (8*23^3)

omit [NeZero L] in
theorem budget_nonneg (b : ℕ) : 0 ≤ budget b := by unfold budget; positivity

theorem all_fees (h : Climb ℓ g u z L) (hw : Sight ℓ d₀ q A₀ E₀) :
    ∑ s : Site L, totalFee ℓ d₀ A₀ E₀ s ≤ budget ℓ.b * Fintype.card (Site L) := by
  unfold totalFee
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range (chartCount ℓ.b+1), (4*23^3*(Fintype.card (Site L):ℝ))*2 := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ha,he,_⟩ := hw t (Nat.le_of_lt_succ (mem_range.mp ht))
      rw [sum_comm]
      refine le_trans (sum_le_sum fun j hj => scale_cost h ha he (mem_range.mp hj)
        (sh L ℓ d₀ t)) ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (scale_series _) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,budget]; ring

theorem Watched.full {α : Type} [Fintype α] {Q : Finset α → Site L → ℕ} {T : Finset α}
    (h : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2) (hw : Watched ℓ d₀ (Q T)) :
    Road.duty ℓ d₀ Q (budget ℓ.b) T = 1 := by
  obtain ⟨A₀,E₀,hs⟩ := hw.pick
  exact Road.full (E := fun s => min (Road.allowance ℓ) (totalFee ℓ d₀ A₀ E₀ s))
    (fun _ => min_le_left _ _) ((sum_le_sum fun _ _ => min_le_right _ _).trans (all_fees h hs))
    (fun _ _ hv => fee_bound h ho hs hv)

end Mott.Wind.Plots
