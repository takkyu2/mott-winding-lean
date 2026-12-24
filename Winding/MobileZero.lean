module

public import Winding.MobilePairs

/-! # An impossible joint parent gives no mixed term -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
theorem shrink_bridge (hr : Rule D J) (ρ : α → ℝ) (p : α) (δ d : ℝ)
    (hu : T ⊆ C) (hn : ¬∃ j, Meets (circuit D (J C) a) j A B) :
    bridge D (scan D q J ρ p δ d a T) A B = 0 := by
  rw [scan,fill_bridge D _ a]
  apply Detect.no_bridge
  rintro ⟨j,hj⟩
  exact hn ⟨⟨j.val,hr.grows hu j.property⟩,hj⟩

omit [Fintype α] [Fintype ι] in
theorem at_setting (S : Finset ι) (a : Toss ι) :
    (circuit D S a).run (Freeze.slice S a) = D.run a :=
  congrArg D.run (pad_slice S a)

theorem cross_zero (hr : Rule D J) (ρ : α → ℝ) (p : α) (δ d : ℝ)
    (ht : Probe.Three (D.run a) A B C)
    (hn : ¬ admitted (circuit D (J (A ∪ B ∪ C)) a) (A ∪ B ∪ C)) :
    crossValue D (spend δ ρ) (scan D q J ρ p δ d a) (fraction δ ρ) A B C = 0 := by
  rw [cross_scalar D _ δ ρ ht]
  let S := J (A ∪ B ∪ C)
  let E := circuit D S a
  have he : Probe.Three (E.run (Freeze.slice S a)) A B C := by
    rw [at_setting]; exact ht
  by_cases hm : ∃ i, Meets E i A B
  · obtain ⟨i,hi⟩ := hm
    have hx : ¬∃ j, Meets E j A C := by
      rintro ⟨j,hj⟩
      exact hn ⟨_,he.gather E hi hj⟩
    have hsub : A ∪ C ⊆ A ∪ B ∪ C := union_subset_union subset_union_left Subset.rfl
    simp only [compound,between,shrink_bridge D q J hr ρ p δ d hsub hx,
      shrink_bridge D q J hr ρ p δ d Subset.rfl hx,mul_zero,zero_mul,sub_zero,add_zero]
  have hsub : A ∪ B ⊆ A ∪ B ∪ C := subset_union_left
  simp only [compound,between,shrink_bridge D q J hr ρ p δ d hsub hm,
    shrink_bridge D q J hr ρ p δ d Subset.rfl hm,mul_zero,zero_mul,sub_zero,add_zero]

theorem diff_price {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (x y t : ℝ) :
    (x-t)^2*r + t^2*s ≤ 2 * (((y-t)^2*r + t^2*s) + (x-y)^2) := by
  linarith only [mul_nonneg (sq_nonneg t) hs,
    mul_nonneg (sq_nonneg (x-2*y+t)) hr,mul_le_of_le_one_right (sq_nonneg (x-y)) hr']

end Mott.Wind.Mobile
