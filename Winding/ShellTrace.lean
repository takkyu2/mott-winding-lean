module

public import Winding.ShellDensity

/-! # Detecting an oversized failed segment in a single observation window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}

def lineClear (ℓ : Layout H) (A : Point → Prop) (p : Point) (m r : ℕ) :=
  ∀ j, m ≤ j → j ≤ ℓ.n →
    ¬nearTree ℓ.b 1 (r+1+ℓ.b^j) ℓ.blocks A j p

def closeReady (ℓ : Layout H) (A : Point → Prop) (x : Point) :=
  ∀ X, Near 1 x X → ℓ.useful A X

theorem failed_seed (ha : calm ℓ A) (hc : lineClear ℓ A p m r) (hx : Near r p x)
    (hi : ball (r+1) p ⊆ ℓ.blocks) (hn : ¬closeReady ℓ A x) :
    Seed ℓ.b m (fun X => X ∈ ℓ.blocks)
      (fun y => ¬A y ∧ Near (r+1+ℓ.b^m) p y) x := by
  unfold closeReady at hn
  push Not at hn
  obtain ⟨X,hX,he⟩ := hn
  have hp := ℓ.base_pos
  have hy := hx.trans hX
  have h₀ := hi (mem_ball.mpr hy)
  have hh : ∃ j ≤ ℓ.n, ¬ready ℓ.b A j (parent (ℓ.b^j) X) := by
    by_contra! hs
    refine he ⟨h₀,fun j hj => ?_⟩
    by_cases hd : j ≤ ℓ.n
    · exact hs j hd
    apply ha.top.above hp (by omega) hj
    rw [mem_tiles (pow_pos hp _),parent_extend hj]
    exact (mem_tiles (pow_pos hp _)).mp h₀
  obtain ⟨j,hj,hj'⟩ := hh
  obtain ⟨U,hu,h₁,h₂⟩ := trouble_fixed hp hj'
  have hn' (y) (h : y ∈ U) : Near (r+1+ℓ.b^j) p y :=
    hy.trans (same_tile_near (pow_pos hp _) (h₁ y h).symm)
  have hm : j ≤ m := by
    by_contra! h
    exact hc j h.le hj ⟨X,mem_inter.mpr ⟨h₀,mem_ball.mpr (hy.mono (by omega))⟩,U,hu,
      fun y h => mem_ball.mpr (hn' y h),scar_one.mpr h₂⟩
  exact ⟨j,hm,X,h₀,hX,U,hu,h₁,fun y h => ⟨h₂ y h,(hn' y h).mono
    (Nat.add_le_add_left (Nat.pow_le_pow_right hp hm) _)⟩⟩

variable {f : ℕ → Point} {J : Finset ℕ}

theorem few_failed (hb : 32768 ≤ ℓ.b) (ha : calm ℓ A) (hc : lineClear ℓ A p m r)
    (hm : m ≤ ℓ.n) (hi : ball (r+1) p ⊆ ℓ.blocks)
    (hs : Span J (chunk ℓ.b m)) (hf : Trace f J)
    (hn : ∀ i ∈ J, Near r p (f i)) (he : ∀ i ∈ J, ¬closeReady ℓ A (f i)) :
    2*J.card < chunk ℓ.b m := by
  by_contra! h
  have hd : Plots.threshold m * (chunk ℓ.b m : ℝ) ≤ J.card := by
    have hh : (chunk ℓ.b m : ℝ) ≤ 2*J.card := by exact_mod_cast h
    linarith only [hh,mul_le_mul_of_nonneg_right (threshold_le m) (Nat.cast_nonneg (chunk ℓ.b m) : (0:ℝ) ≤ _),
      (Nat.cast_nonneg J.card : (0:ℝ) ≤ _)]
  obtain ⟨i,hj,X,hX,h₁,U,hu,h₂⟩ := extract hb hs hf hd
    (fun i h => failed_seed ha hc (hn _ h) hi (he _ h))
  exact hc m le_rfl hm ⟨X,mem_inter.mpr ⟨hX,mem_ball.mpr
    (((hn _ hj).trans h₁).mono (by omega))⟩,U,hu,
    fun y h => mem_ball.mpr (h₂ y h).2,scar_one.mpr fun y h => (h₂ y h).1⟩

theorem hit (hb : 32768 ≤ ℓ.b) (ha : calm ℓ A) (he : calm ℓ E)
    (hc : lineClear ℓ A p m r) (hc' : lineClear ℓ E p m r)
    (hm : m ≤ ℓ.n) (hi : ball (r+1) p ⊆ ℓ.blocks)
    (hf : Trace f (range (chunk ℓ.b m))) (hn : ∀ i < chunk ℓ.b m, Near r p (f i)) :
    ∃ i < chunk ℓ.b m, closeReady ℓ A (f i) ∧ closeReady ℓ E (f i) := by
  by_contra! h
  let J := range (chunk ℓ.b m)
  have hs : Span J (chunk ℓ.b m) := ⟨0,fun i hi => by simpa using mem_range.mp hi⟩
  have h₁ := few_failed hb ha hc hm hi
    (hs.mono (filter_subset (fun i => ¬closeReady ℓ A (f i)) J))
    (hf.mono (filter_subset _ _)) (fun i hi => hn _ (mem_range.mp (mem_filter.mp hi).1))
    (fun i hi => (mem_filter.mp hi).2)
  have h₂ := few_failed hb he hc' hm hi
    (hs.mono (filter_subset (fun i => closeReady ℓ A (f i)) J))
    (hf.mono (filter_subset _ _)) (fun i hi => hn _ (mem_range.mp (mem_filter.mp hi).1))
    (fun i hi => h _ (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2)
  have h₃ := card_filter_add_card_filter_not (s := J) (fun i => closeReady ℓ A (f i))
  have h₄ : J.card = chunk ℓ.b m := card_range _
  omega

end Mott.Wind.Shell
