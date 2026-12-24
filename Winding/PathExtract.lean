module

public import Winding.PathSeed

/-! # Extracting a binary witness from a dense set of marked positions -/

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

variable {G : Point → Prop}

theorem extract (hb : 32768 ≤ b) (hs : Span I (chunk b k)) (hf : Trace f I)
    (hd : threshold k * chunk b k ≤ I.card)
    (he : ∀ i ∈ I, Seed b k G A (f i)) : Found b k G A f I := by
  have hp : 0 < b := by omega
  induction k generalizing I A with
  | zero =>
    have hh := (mul_pos (threshold_pos 0) (Nat.cast_pos.mpr (chunk_pos hp 0) : (0:ℝ) < chunk b 0)).trans_le hd
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hh)
    exact (he i hi).zero hi
  | succ k ih =>
    by_contra hn
    have hu (i) (hi : i ∈ I) := (he i hi).down hi hn
    have hd' : threshold k * chunk b (k+1) ≤ I.card := by
      rw [threshold_step] at hd
      exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (show (0:ℝ) ≤ 1/(32*2^k) by positivity)) (Nat.cast_nonneg _)) hd
    have h₁ := chunk_pos hp (k+1)
    have h₂ := chunk_pos hp k
    obtain ⟨I₁,hi₁,hs₁,hd₁⟩ := span_factor h₁ h₂ (chunk_dvd b k) hs hd'
    obtain ⟨i,hi,X,hx,hnx,W,hw,h₃⟩ :=
      ih hs₁ (hf.mono hi₁) hd₁ (fun i hi => hu i (hi₁ hi))
    let J := I \ erased b k f I W
    have hj₀ : J ⊆ I := sdiff_subset
    have hh := hf.remain hw hb hd
    obtain ⟨I₂,hi₂,hs₂,hd₂⟩ := span_factor h₁ h₂ (chunk_dvd b k) (hs.mono hj₀) hh
    have ht := hi₂.trans hj₀
    obtain ⟨j,hj,Y,_,hny,V,hv,h₄⟩ := ih hs₂ (hf.mono ht) hd₂
      (fun j hj => (hu _ (ht hj)).avoid hp (hi₂ hj))
    have hn' := join_nearby hb hs hf (hi₁ hi) (ht hj) hnx hny
    have ht' := arena_join (Near.refl _ X) hn' hw hv (fun w hw y hy => (h₄ y hy).2 w hw)
    exact hn ⟨i,hi₁ hi,X,hx,hnx,W ∪ V,ht',fun y hy =>
      (mem_union.mp hy).elim (h₃ y) (fun h => (h₄ _ h).1)⟩

theorem extract_at_least (hb : 32768 ≤ b) (hk : k ≤ n) (hs : Span I (chunk b k))
    (hf : Trace f I) (hd : threshold k * chunk b k ≤ I.card)
    (he : ∀ i ∈ I, Seed b n G A (f i)) :
    ∃ j, k ≤ j ∧ j ≤ n ∧ Found b j G A f I := by
  by_contra hn
  refine hn ⟨k,le_rfl,hk,extract hb hs hf hd ?_⟩
  intro i hi
  obtain ⟨j,hj,X,hg,hx,U,hu,ht,ha⟩ := he _ hi
  rcases le_total k j with h|h
  · exact (hn ⟨j,h,hj,i,hi,X,hg,hx,U,hu,ha⟩).elim
  exact ⟨j,h,X,hg,hx,U,hu,ht,ha⟩

end Mott.Wind.Plots
