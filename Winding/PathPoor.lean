module

public import Winding.PathExtract
public import Winding.Road

/-! # Extracting a dense segment, including the final partial piece -/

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

variable {X₀ : Type} {q : X₀ → ℕ} {v : ℕ → X₀}

def zeros (q : X₀ → ℕ) (v : ℕ → X₀) (n : ℕ) := (range n).filter fun i => q (v i) = 0

theorem zeros_count (q : X₀ → ℕ) (v : ℕ → X₀) (n : ℕ) :
    n ≤ (zeros q v n).card + Road.toll q v n := by
  have he := card_filter_add_card_filter_not (s := range n) (fun i => q (v i) = 0)
  rw [card_range] at he
  refine Eq.trans_le he.symm (Nat.add_le_add_left ?_ _)
  let J := (range n).filter fun i => ¬q (v i) = 0
  calc
    _ = ∑ _ ∈ J, (1:ℕ) := by simp [J]
    _ ≤ ∑ i ∈ J, q (v i) := sum_le_sum fun _ hi => Nat.pos_of_ne_zero (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem poor_piece (hb : 0 < b) (hm : chunk b k ≤ n) (ht : 8 * Road.toll q v n < n) :
    ∃ I, (∀ i ∈ I, i < n ∧ q (v i) = 0) ∧ Span I (chunk b k) ∧
      threshold k * chunk b k ≤ I.card := by
  let m := chunk b k
  let r := n/m+1
  have hp : 0 < m := chunk_pos hb k
  have hr : 0 < r := Nat.succ_pos _
  have hl : n < r*m := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hu : r*m ≤ 2*n := by
    unfold r
    rw [Nat.succ_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hm
  have hs : Span (zeros q v n) (r*m) := ⟨0,fun i hi =>
    ⟨Nat.zero_le _,by rw [zero_add]; exact (mem_range.mp (mem_filter.mp hi).1).trans hl⟩⟩
  have hd : threshold k * ((r:ℝ)*m) ≤ (zeros q v n).card := by
    refine (mul_le_mul_of_nonneg_right (threshold_le k) (by positivity)).trans ?_
    have he : r*m ≤ 4*(zeros q v n).card := by have := zeros_count q v n; omega
    have hh : (r:ℝ)*m ≤ 4*((zeros q v n).card:ℝ) := by exact_mod_cast he
    linarith only [hh]
  obtain ⟨I,hi,h₁,h₂⟩ := span_piece hp hr hs hd
  exact ⟨I,fun _ h => ⟨mem_range.mp (mem_filter.mp (hi h)).1,(mem_filter.mp (hi h)).2⟩,h₁,h₂⟩

theorem Span.start (hs : Span I l) (hn : ∀ i ∈ I, i < n) (hi : 0 < I.card) :
    ∃ a < n, ∀ i ∈ I, a ≤ i ∧ i < a+l := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨i,hi⟩ := card_pos.mp hi
  exact ⟨a,lt_of_le_of_lt (ha i hi).1 (hn i hi),ha⟩

end Mott.Wind.Plots
