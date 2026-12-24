module

public import Winding.GridPay

/-! # Two pairs of local tests pass at a common position -/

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

theorem quarter (hb : 32768 ≤ ℓ.b) (ha : calm ℓ A) (hc : lineClear ℓ A p m r)
    (hm : m ≤ ℓ.n) (hi : ball (r+1) p ⊆ ℓ.blocks)
    (hs : Span J (chunk ℓ.b m)) (hf : Trace f J)
    (hn : ∀ i ∈ J, Near r p (f i)) (he : ∀ i ∈ J, ¬closeReady ℓ A (f i)) :
    4*J.card < chunk ℓ.b m := by
  by_contra! h
  have hd : Plots.threshold m * (chunk ℓ.b m : ℝ) ≤ J.card := by
    have hh : (chunk ℓ.b m : ℝ) ≤ 4*J.card := by exact_mod_cast h
    linarith only [hh,mul_le_mul_of_nonneg_right (threshold_le m) (Nat.cast_nonneg (chunk ℓ.b m) : (0:ℝ) ≤ _),
      (Nat.cast_nonneg J.card : (0:ℝ) ≤ _)]
  obtain ⟨i,hj,X,hX,h₁,U,hu,h₂⟩ := extract hb hs hf hd
    (fun i h => failed_seed ha hc (hn _ h) hi (he _ h))
  exact hc m le_rfl hm ⟨X,mem_inter.mpr ⟨hX,mem_ball.mpr
    (((hn _ hj).trans h₁).mono (by omega))⟩,U,hu,
    fun y h => mem_ball.mpr (h₂ y h).2,scar_one.mpr fun y h => (h₂ y h).1⟩


structure Segment (ℓ : Layout H) (f : ℕ → Point) (p : Point) : Prop where
  trace : Trace f (range (chunk ℓ.b ℓ.n))
  near : ∀ i < chunk ℓ.b ℓ.n, Near (chunk ℓ.b ℓ.n) p (f i)
  room : ball (chunk ℓ.b ℓ.n + 1) p ⊆ ℓ.blocks

theorem half (hb : 32768 ≤ ℓ.b) (ha : calm ℓ A) (he : calm ℓ E) (hf : Segment ℓ f p)
    (hj : J ⊆ range (chunk ℓ.b ℓ.n)) (hn : ∀ i ∈ J, ¬clean ℓ A E (f i)) :
    2*J.card < chunk ℓ.b ℓ.n := by
  have hd (G : Point → Prop) (hg : calm ℓ G) (I : Finset ℕ) (hi : I ⊆ J)
      (ht : ∀ i ∈ I, ¬closeReady ℓ G (f i)) : 4*I.card < chunk ℓ.b ℓ.n := by
    have hs : Span I (chunk ℓ.b ℓ.n) :=
      ⟨0,fun i hh => by simpa using mem_range.mp (hj (hi hh))⟩
    refine quarter hb hg ?_ le_rfl hf.room hs (hf.trace.mono (hi.trans hj))
      (fun i hh => hf.near i (mem_range.mp (hj (hi hh)))) ht
    intro i h₁ h₂
    rw [le_antisymm h₂ h₁]
    exact witness_clear hg _
  have h₁ := hd A ha _ (filter_subset (fun i => ¬closeReady ℓ A (f i)) J)
    (fun i hi => (mem_filter.mp hi).2)
  have h₂ := hd E he _ (filter_subset (fun i => closeReady ℓ A (f i)) J)
    (fun i hi h => hn _ (mem_filter.mp hi).1 ⟨(mem_filter.mp hi).2,h⟩)
  have h₃ := card_filter_add_card_filter_not (s := J) (fun i => closeReady ℓ A (f i))
  omega

theorem common (hb : 32768 ≤ ℓ.b) (ha : calm ℓ A) (he : calm ℓ E)
    (ha' : calm ℓ A') (he' : calm ℓ E') (hf : Segment ℓ f p) (hg : Segment ℓ f' x) :
    ∃ i < chunk ℓ.b ℓ.n, clean ℓ A E (f i) ∧ clean ℓ A' E' (f' i) := by
  by_contra! hn
  let I := range (chunk ℓ.b ℓ.n)
  have h₁ := half hb ha he hf (filter_subset (fun i => ¬clean ℓ A E (f i)) I)
    (fun i hi => (mem_filter.mp hi).2)
  have h₂ := half hb ha' he' hg (filter_subset (fun i => clean ℓ A E (f i)) I)
    (fun i hi => hn i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2)
  have h₃ := card_filter_add_card_filter_not (s := I) (fun i => clean ℓ A E (f i))
  have h₄ : I.card = chunk ℓ.b ℓ.n := card_range _
  omega

end Mott.Wind.Bridge
