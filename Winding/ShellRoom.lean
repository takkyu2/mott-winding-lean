module

public import Winding.ShellWall

/-! # Building inner regions and clean outer boundaries at two ranges -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}

structure RoomAt (ℓ : Layout H) (A E : Point → Prop) (p : Point) (k : ℕ) : Prop where
  wide : 65536 ≤ ℓ.b
  floor : 8192 ≤ k
  lower : k < ℓ.n
  cover : ball (window ℓ.b 32 k) p ⊆ ℓ.blocks
  first : calm ℓ A
  next : calm ℓ E
  left : beyond ℓ.b 32 1 ℓ.blocks A ℓ.n k p
  right : beyond ℓ.b 32 1 ℓ.blocks E ℓ.n k p

theorem line_free (hb : 4 ≤ ℓ.b) (ha : calm ℓ A)
    (hc : beyond ℓ.b 32 1 ℓ.blocks A ℓ.n k p) (hm : k < m)
    (hr : m = ℓ.n ∨ R ≤ ℓ.b^(31*m)) : lineClear ℓ A p m R := by
  intro j hj hn he
  rcases hr with hr|hr
  · rw [show j = ℓ.n by omega] at he
    exact witness_clear ha _ he
  have hh := Nat.pow_le_pow_right ℓ.base_pos (show 31*m ≤ 31*j by omega)
  have hp := Nat.pow_le_pow_right ℓ.base_pos (show j ≤ 31*j by omega)
  have ht := pow_pos ℓ.base_pos j
  refine hc j (by omega) hn (he.move (Near.refl 0 p) ?_)
  exact le_trans (b := 4 * ℓ.b^(31*j)) (by omega) (boost hb (by omega))

def insideBox (ℓ : Layout H) (A E : Point → Prop) (p : Point) (R : ℕ) (x : Point) :=
  inner (clean ℓ A E) p R x

def surface (ℓ : Layout H) (A E : Point → Prop) (p : Point) (R : ℕ) (x : Point) :=
  ¬insideBox ℓ A E p R x ∧ ∃ y, insideBox ℓ A E p R y ∧ Near 1 y x

theorem surface.clean (h : surface ℓ A E p R x) : Shell.clean ℓ A E x := by
  obtain ⟨h,y,hy,he⟩ := h
  exact wall_good hy he h

theorem surface.near (h : surface ℓ A E p R x) : Near (R+1) p x := by
  obtain ⟨_,y,hy,he⟩ := h
  exact (inner_close hy).trans he

namespace RoomAt
variable (h : RoomAt ℓ A E p k)
include h

theorem internal (hl : k < m) (hm : m ≤ ℓ.n) (hs : m = ℓ.n ∨ R ≤ ℓ.b^(31*m))
    (hc : R+1 ≤ window ℓ.b 32 k) (hr : r+chunk ℓ.b m ≤ R)
    (hx : Near r p x) : insideBox ℓ A E p R x := by
  have hb := h.wide
  exact inner_full (by omega) h.first h.next
    (line_free (by omega) h.first h.left hl hs)
    (line_free (by omega) h.next h.right hl hs) hm
    (fun _ hy => h.cover (mem_ball.mpr ((mem_ball.mp hy).mono hc))) hr hx

theorem short (hx : Near 1 p x) : insideBox ℓ A E p (ℓ.b^(6*k)) x := by
  have hb := h.wide
  have hk := h.floor
  have hp : 4 ≤ ℓ.b := by omega
  have hn (i) : 1 ≤ ℓ.b^i := pow_pos ℓ.base_pos _
  refine h.internal (Nat.lt_succ_self k) h.lower (.inr (Nat.pow_le_pow_right ℓ.base_pos
    (by omega))) ?_ ?_ hx
  · have hh := boost hp (show 6*k < 15*32*k by omega)
    unfold window
    have := hn (6*k)
    omega
  rw [chunk_succ]
  have hh := boost hp (show 4*k+1 < 6*k by omega)
  have := hn (4*k+1)
  omega

theorem long (hs : R ≤ ℓ.b^(460*k)) (hr : r+ℓ.b^(64*k) ≤ R)
    (hx : Near r p x) : insideBox ℓ A E p R x := by
  have hb := h.wide
  have hk := h.floor
  have hn := h.lower
  let m := min ℓ.n (16*k)
  have hm : m ≤ 16*k := min_le_right _ _
  refine h.internal (by unfold m; omega : k < m) (min_le_left _ _) ?_ ?_ ?_ hx
  · rcases min_choice ℓ.n (16*k) with he|he
    · exact Or.inl he
    exact Or.inr (hs.trans (Nat.pow_le_pow_right ℓ.base_pos (by unfold m; omega)))
  · have hh := boost (by omega : 4 ≤ ℓ.b) (show 460*k < 15*32*k by omega)
    unfold window
    have := pow_pos ℓ.base_pos (460*k)
    omega
  exact le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right ℓ.base_pos
    (show 4*m-3 ≤ 64*k by omega)) r) hr

end RoomAt

end Mott.Wind.Shell
