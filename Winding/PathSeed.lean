module

public import Winding.PathTrim

/-! # Localizing all the leaves of a lower-level witness in its parent cube -/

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

def Seed (b k : ℕ) (G A : Point → Prop) (x : Point) :=
  ∃ j ≤ k, ∃ X, G X ∧ Near 1 x X ∧ ∃ U ∈ arena b j X,
    (∀ y ∈ U, parent (b^j) y = parent (b^j) X) ∧ ∀ y ∈ U, A y

def Found (b k : ℕ) (G A : Point → Prop) (f : ℕ → Point) (I : Finset ℕ) :=
  ∃ i ∈ I, ∃ X, G X ∧ Near 1 (f i) X ∧ ∃ U ∈ arena b k X, ∀ y ∈ U, A y

theorem Seed.down (hs : Seed b (k+1) G A (f i)) (hi : i ∈ I) (hn : ¬Found b (k+1) G A f I) :
    Seed b k G A (f i) := by
  obtain ⟨j,hj,X,hg,hx,U,hu,ht,ha⟩ := hs
  rcases eq_or_lt_of_le hj with rfl|he
  · exact (hn ⟨i,hi,X,hg,hx,U,hu,ha⟩).elim
  exact ⟨j,by omega,X,hg,hx,U,hu,ht,ha⟩

theorem Seed.avoid (hb : 0 < b) (hs : Seed b k G A (f i))
    (hi : i ∈ I \ erased b k f I W) :
    Seed b k G (fun y => A y ∧ ∀ w ∈ W, parent (b^k) w ≠ parent (b^k) y) (f i) := by
  obtain ⟨j,hj,X,hg,hx,U,hu,ht,ha⟩ := hs
  refine ⟨j,hj,X,hg,hx,U,hu,ht,fun y hy => ⟨ha y hy,fun w hw he => ?_⟩⟩
  have hn := (same_tile_near (pow_pos hb _) (ht y hy).symm).mono (Nat.pow_le_pow_right hb hj)
  have hm := same_tile_near (pow_pos hb _) he.symm
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,w,hw,
    ((hx.trans hn).trans hm).mono (by unfold separationRadius; omega)⟩)

theorem Seed.zero (hs : Seed b 0 G A (f i)) (hi : i ∈ I) : Found b 0 G A f I := by
  obtain ⟨j,hj,X,hg,hx,U,hu,_,ha⟩ := hs
  rw [show j = 0 by omega] at hu
  exact ⟨i,hi,X,hg,hx,U,hu,ha⟩

theorem join_nearby (hb : 32768 ≤ b) (hs : Span I (chunk b (k+1))) (hf : Trace f I)
    (hi : i ∈ I) (hj : j ∈ I) (hx : Near 1 (f i) X) (hy : Near 1 (f j) Y) :
    Near (reach b (k+1)) X Y := by
  have he := hf.speed _ hi _ hj _ (hs.le hi hj) (hs.le hj hi)
  exact ((hx.symm.trans he).trans hy).mono (by have := radius_ok hb k; omega)

end Mott.Wind.Plots
