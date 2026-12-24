module

public import Winding.PlotRate

/-! # Pigeonhole extraction for a dense subset of an arbitrary segment -/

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

def Span (I : Finset ℕ) (l : ℕ) := ∃ a, ∀ i ∈ I, a ≤ i ∧ i < a+l

theorem Span.mono (hi : Span I l) (hh : I' ⊆ I) : Span I' l :=
  let ⟨a,ha⟩ := hi
  ⟨a,fun _ h => ha _ (hh h)⟩

theorem Span.le (hs : Span I l) (hi : i ∈ I) (hj : j ∈ I) : i ≤ j+l := by
  obtain ⟨a,ha⟩ := hs
  have := ha _ hi
  have := ha _ hj
  omega

theorem span_piece (hm : 0 < m) (hr : 0 < r) (hs : Span I (r*m))
    (hi : θ*(r*m:ℝ) ≤ I.card) :
    ∃ I' ⊆ I, Span I' m ∧ θ * m ≤ I'.card := by
  obtain ⟨a,ha⟩ := hs
  let g := fun i : ℕ => (i-a)/m
  let F := fun t => I.filter fun i => g i = t
  have hg (i) (h : i ∈ I) : g i ∈ range r := by
    rw [mem_range,Nat.div_lt_iff_lt_mul hm]
    have := ha _ h
    omega
  have he : ∑ t ∈ range r, ((F t).card:ℝ) = I.card := by
    simpa only [F,sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to hg (fun _ => (1:ℝ))
  have ht : ∃ t ∈ range r, θ * m ≤ (F t).card := by
    by_contra hn
    push Not at hn
    have hh := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hr.ne') hn
    rw [sum_const,nsmul_eq_mul,card_range,he,mul_left_comm] at hh
    exact not_lt_of_ge hi hh
  obtain ⟨t,ht,hf⟩ := ht
  refine ⟨F t,filter_subset _ _,⟨a+t*m,fun i hi => ?_⟩,hf⟩
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have := ha _ hi
  have hn := (Nat.le_div_iff_mul_le hm).mp he.ge
  have hl := (Nat.div_lt_iff_lt_mul hm).mp (lt_of_eq_of_lt he (Nat.lt_succ_self t))
  rw [Nat.succ_mul] at hl
  omega

theorem span_factor (hl : 0 < l) (hm : 0 < m) (hd : m ∣ l) (hs : Span I l)
    (hi : θ*l ≤ I.card) :
    ∃ I' ⊆ I, Span I' m ∧ θ * m ≤ I'.card := by
  obtain ⟨r,rfl⟩ := hd
  rw [Nat.mul_comm m r] at hs hi
  rw [Nat.cast_mul] at hi
  exact span_piece hm (Nat.pos_of_ne_zero (by intro he; simp [he] at hl)) hs hi

end Mott.Wind.Plots
