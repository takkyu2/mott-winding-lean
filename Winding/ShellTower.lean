module

public import Winding.ShellPatch

/-! # The top cubes met by the boundary samples are good -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}
variable {F : ℕ → Point → Prop} {f e : Point → ℝ} {σ v w C : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point}

theorem parents_close (h : 0 < H) (he : Near 1 (parent H x) (parent H y)) :
    Near (2*H) x y := by
  intro i
  have h₁ := Nat.mul_le_mul_right H (he i).1
  have h₂ := Nat.mul_le_mul_right H (he i).2
  rw [Nat.succ_mul] at h₁ h₂
  have := parent_cell h x i
  have := parent_cell h y i
  omega

theorem upper_ready (hb : 4 ≤ ℓ.b) (ha : calm ℓ A)
    (hg : beyond ℓ.b 32 1 ℓ.blocks A ℓ.n k p)
    (hx : x ∈ ℓ.blocks) (hn : Near (2*ℓ.b^j) p x)
    (hk : k < j) (hd : j ≤ ℓ.d) : ready ℓ.b A j (parent (ℓ.b^j) x) := by
  have hp := ℓ.base_pos
  by_cases hr : ℓ.n ≤ j
  · exact ha.top.above hp hr hd (tiles_up hp hd hx)
  by_contra h
  obtain ⟨U,hu,hi,hf⟩ := trouble_fixed hp h
  have he : 2*ℓ.b^j + ℓ.b^j ≤ radius ℓ.b 32 j :=
    le_trans (b := 4*ℓ.b^j) (by omega) (boost hb (by omega))
  exact hg j hk (by omega) ⟨x,mem_inter.mpr ⟨hx,mem_ball.mpr (hn.mono (by omega))⟩,
    U,hu,fun _ hh => mem_ball.mpr
      ((hn.trans (same_tile_near (pow_pos hp _) (hi _ hh).symm)).mono he),scar_one.mpr hf⟩

def tower (ℓ : Layout H) (p : Point) (k : ℕ) := parent (ℓ.b^(460*k)) p

namespace RoomAt
variable (h : RoomAt ℓ A E p k)
include h

theorem top_depth (hc : Climb ℓ g u z L) : 460*k ≤ ℓ.d := by
  have := extra_depth hc h.lower.le h.floor
  omega

omit h in
theorem upper_tile (hy : Near 1 (tower ℓ p k) y)
    (hx : x ∈ tiles (ℓ.b^(460*k)) y) : Near (2*ℓ.b^(460*k)) p x := by
  have hp := pow_pos ℓ.base_pos (460*k)
  exact parents_close hp (by rw [(mem_tiles hp).mp hx]; exact hy)

theorem tower_good (hc : Climb ℓ g u z L) (hy : Near 1 (tower ℓ p k) y) :
    ℓ.jointTree A E (460*k) y := by
  have hk := h.floor
  have hb := h.wide
  have hp := ℓ.base_pos
  let q := corner (ℓ.b^(460*k)) y
  have hq : parent (ℓ.b^(460*k)) q = y := parent_corner (pow_pos hp _) y
  have hn := upper_tile hy ((mem_tiles (pow_pos hp _)).mpr hq)
  have hx : q ∈ ℓ.blocks := h.cover (mem_ball.mpr (hn.mono
    (le_trans (b := 4*ℓ.b^(460*k)) (by omega) (boost (by omega) (by omega)))))
  have hd := h.top_depth hc
  refine ⟨hq ▸ tiles_up hp hd hx,fun j hj => ?_⟩
  rw [← hq,← parent_mul,← pow_add]
  have hh := hn.mono (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp (Nat.le_add_right _ j)))
  exact ⟨upper_ready (by omega) h.first h.left hx hh (by omega) (by omega),
    upper_ready (by omega) h.next h.right hx hh (by omega) (by omega)⟩

omit h in
theorem samples_size (hc : Climb ℓ g u z L) (l : ℕ) :
    ((ringsAt ℓ.b k).card:ℝ) ≤ (ℓ.σ^(l+460*k))^2 := by
  have he := hc.radix.charge k (a := 460) (d := 180) (by have := hc.radix.size; omega)
  rw [ringsAt,card_range,mul_comm 180, pow_mul]
  refine le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))) (he.trans ?_)
  exact pow_le_pow_left₀ (pow_nonneg ℓ.scale.positive.le _)
    (pow_le_pow_right₀ (by have := ℓ.growth; linarith) (Nat.le_add_left _ _)) _

end RoomAt

end Mott.Wind.Shell
