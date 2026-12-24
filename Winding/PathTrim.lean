module

public import Winding.PathScale

/-! # Removing positions whose tiles meet a prescribed family -/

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

structure Trace (f : ℕ → Point) (I : Finset ℕ) : Prop where
  speed : ∀ i ∈ I, ∀ j ∈ I, ∀ m, i ≤ j+m → j ≤ i+m → Near (4*m+1) (f i) (f j)
  short : ∀ i ∈ I, ∀ j ∈ I, f i = f j → i ≤ j+1

theorem Trace.mono (h : Trace f I) (hi : I' ⊆ I) : Trace f I' :=
  ⟨fun i h₁ j h₂ => h.speed i (hi h₁) j (hi h₂),fun i h₁ j h₂ => h.short i (hi h₁) j (hi h₂)⟩

theorem Trace.few (h : Trace f I) (X : Point) :
    (I.filter fun i => f i = X).card ≤ 2 := by
  let J := I.filter fun i => f i = X
  rcases eq_empty_or_nonempty J with hj|hj
  · change J.card ≤ _
    simp [hj]
  let t := J.min' hj
  obtain ⟨ht,he⟩ := mem_filter.mp (J.min'_mem hj)
  have hi : J ⊆ {t,t+1} := by
    intro i hi
    have hl : t ≤ i := min'_le _ i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    have hu : i ≤ t+1 := h.short i hi t ht (hf.trans he.symm)
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card hi).trans (by simp)

def erased (b k : ℕ) (f : ℕ → Point) (I : Finset ℕ) (W : Finset Point) :=
  I.filter fun i => ∃ x ∈ W, Near (separationRadius b k) (f i) x

theorem Trace.erase_le (h : Trace f I) (hw : W ∈ arena b k X) :
    (erased b k f I W).card ≤ trimCost b k := by
  let T := W.biUnion (ball (separationRadius b k))
  have hv (i) (hi : i ∈ erased b k f I W) : f i ∈ T := by
    obtain ⟨x,hx,hh⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨x,hx,mem_ball.mpr hh.symm⟩
  have hc (x) (_ : x ∈ T) : ((erased b k f I W).filter fun i => f i = x).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h.few x)
  refine (count_by hv hc).trans (Nat.mul_le_mul_right _ ?_)
  refine card_biUnion_le.trans ((sum_le_sum (fun x _ => ball_card _ x)).trans ?_)
  rw [sum_const,smul_eq_mul,(arena_spec hw).1]

theorem Trace.remain (h : Trace f I) (hw : W ∈ arena b k X) (hb : 32768 ≤ b)
    (hd : threshold (k+1) * chunk b (k+1) ≤ I.card) :
    threshold k * chunk b (k+1) ≤ ((I \ erased b k f I W).card : ℝ) := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (h.erase_le hw)
  have he := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card
    (show erased b k f I W ⊆ I from filter_subset _ _))
  rw [Nat.cast_add] at he
  rw [threshold_step,add_mul] at hd
  linarith only [hh,he,hd,trim_paid hb k]

end Mott.Wind.Plots
