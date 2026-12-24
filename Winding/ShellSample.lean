module

public import Winding.ShellRoom

/-! # A sparse choice of arbitrary sites on many nested clean boundaries -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}

def ringsAt (b k : ℕ) := range (b^(180*k))
def baseAt (b k i : ℕ) := (i+1)*b^(260*k)
def depthAt (b k i : ℕ) := baseAt b k i + b^(64*k)

variable {i : ℕ}

theorem depth_le (hb : 4 ≤ b) (hk : 0 < k) (hi : i ∈ ringsAt b k) :
    depthAt b k i + 1 + b^(64*k) ≤ b^(460*k) := by
  have hp : 0 < b := by omega
  have he : baseAt b k i ≤ b^(440*k) := by
    refine (Nat.mul_le_mul_right _ (show i+1 ≤ b^(180*k) from mem_range.mp hi)).trans_eq ?_
    rw [← pow_add,show 180*k+260*k = 440*k by omega]
  have hn := Nat.pow_le_pow_right hp (show 64*k ≤ 440*k by omega)
  have hh := boost hb (show 440*k < 460*k by omega)
  unfold depthAt
  have := pow_pos hp (440*k)
  omega

theorem gap (hb : 4 ≤ b) (hk : 0 < k) (hj : i < j) :
    depthAt b k i + 1 + b^(64*k) + b^(200*k) + b^(64*k) ≤ baseAt b k j := by
  have hp : 0 < b := by omega
  have h₁ : baseAt b k i + b^(260*k) ≤ baseAt b k j := by
    unfold baseAt
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₂ := boost hb (show 64*k < 200*k by omega)
  have h₃ := boost hb (show 200*k < 260*k by omega)
  have := pow_pos hp (64*k)
  unfold depthAt
  omega

def sample (ℓ : Layout H) (A E : Point → Prop) (p : Point) (k i : ℕ) (x : Point) :=
  ∃ y, surface ℓ A E p (depthAt ℓ.b k i) y ∧ Near (ℓ.b^(64*k)) y x

namespace RoomAt
variable (h : RoomAt ℓ A E p k)
include h

theorem sample_near (hi : i ∈ ringsAt ℓ.b k) (hx : sample ℓ A E p k i x) :
    Near (ℓ.b^(460*k)) p x := by
  obtain ⟨_,hy,hx⟩ := hx
  have := h.wide
  have := h.floor
  exact (hy.near.trans hx).mono (depth_le (by omega) (by omega) hi)

theorem separate (hj : j ∈ ringsAt ℓ.b k) (hij : i < j) (hx : sample ℓ A E p k i x)
    (hy : sample ℓ A E p k j y) : parent (ℓ.b^(200*k)) x ≠ parent (ℓ.b^(200*k)) y := by
  intro he
  obtain ⟨_,h₁,h₂⟩ := hx
  obtain ⟨_,h₃,h₄⟩ := hy
  have := h.wide
  have := h.floor
  have hd := depth_le (by omega : 4 ≤ ℓ.b) (by omega) hj
  have ht := (((h₁.near.trans h₂).trans (same_tile_near (pow_pos ℓ.base_pos _) he)).trans
    h₄.symm).mono (gap (by omega) (by omega) hij)
  exact h₃.1 (h.long (by omega) le_rfl ht)

theorem sparse (hc : Climb ℓ g u z L) {f : ℕ → Point}
    (hs : ∀ i ∈ ringsAt ℓ.b k, sample ℓ A E p k i (f i)) (d : ℕ) :
    Sparse ℓ.b d ℓ.σ 1 (ringsAt ℓ.b k) f := by
  have hi : Set.InjOn (parent (ℓ.b^(200*k)) ∘ f) (ringsAt ℓ.b k) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (h.separate hj hij (hs i hi) (hs j hj) he).elim
    · exact hij
    exact (h.separate hi hij (hs j hj) (hs i hi) he.symm).elim
  have he : (ℓ.b^(260*k-200*k))^3 = (ℓ.b^k)^180 := by
    rw [← pow_mul,← pow_mul,show (260*k-200*k)*3 = k*180 by omega]
  refine sparse_strata (l := 260*k) ℓ.scale ℓ.growth hi ?_ ?_ le_rfl
  · rw [ringsAt,card_range,he,← pow_mul,Nat.mul_comm k 180]
  rw [← Nat.cast_pow,← Nat.cast_pow,he]
  exact hc.radix.charge k (by have := hc.radix.size; omega)

end RoomAt

end Mott.Wind.Shell
