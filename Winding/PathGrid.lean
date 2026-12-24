module

public import Winding.PathPoor
public import Winding.RoadStrip

/-! # Placing a short piece of a reduced path in one chart -/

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

open Chime Passage Road
variable [NeZero L] {v : ℕ → Site L} {q : Site L → ℕ} {d₀ : Axis} {δ s t₀ : Site L}

def home (H : ℕ) (δ s : Site L) := parent H (coords (s-δ))

omit [NeZero L] in
theorem block_distance (hh : 0 < H) (hx : Near (4*H*m) x y) :
    Near (4*m+1) (parent H x) (parent H y) := by
  intro j
  have hu := parent_cell hh x j
  have hv := parent_cell hh y j
  have he := hx j
  rw [show 4*H*m = 4*m*H by ring] at he
  constructor <;> apply Nat.le_of_mul_le_mul_right _ hh <;> rw [Nat.add_mul,Nat.add_mul,one_mul] <;> omega

omit [NeZero L] in
theorem short_room (h : Climb ℓ g u z L) :
    16384*H * chunk ℓ.b ℓ.n ≤ stepSize ℓ := by
  have hh := (Nat.mul_le_mul_left _ (chunk_le ℓ.base_pos ℓ.n)).trans (overlap_room h)
  rw [stepSize,mul_comm 16384 H,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hh

omit [NeZero L] in
theorem room_piece (h : Climb ℓ g u z L) (hk : k ≤ ℓ.n) :
    4*H * chunk ℓ.b k ≤ stepSize ℓ / 4 := by
  have hh := (Nat.mul_le_mul_left (16384*H) (chunk_mono ℓ.base_pos hk)).trans (short_room h)
  rw [Nat.mul_assoc] at hh ⊢
  omega

omit [NeZero L] in
theorem walk_dist (hv : Reduced (jump ℓ d₀) v n) (hi : i ≤ n) (hj : j ≤ n)
    (h₁ : i ≤ j+m) (h₂ : j ≤ i+m) : separation (v i) (v j) ≤ 4*H*m := by
  rcases le_total i j with h|h
  · exact (hv.spread h hj).trans (Nat.mul_le_mul_left _ (by omega))
  rw [sep_symm]
  exact (hv.spread h hi).trans (Nat.mul_le_mul_left _ (by omega))

theorem home_equal (hh : 0 < H) (he : home H δ s = home H δ t₀) :
    separation s t₀ ≤ 3*H :=
  (close_around (δ := δ) (same_tile_near hh he)).length

theorem home_near (hh : 0 < H) (hc : cushioned l δ s)
    (he : separation s t₀ ≤ l) (hd : separation s t₀ ≤ 4*H*m) :
    Near (4*m+1) (home H δ s) (home H δ t₀) :=
  block_distance hh (separated_local (hc.mono he) le_rfl |>.mono hd)

theorem home_trace (h : Climb ℓ g u z L) (hv : Reduced (jump ℓ d₀) v n)
    (hs : middle ℓ (v a) δ) (hk : k ≤ ℓ.n) (hi : ∀ i ∈ I, i < n)
    (ha : a < n) (hd : ∀ i ∈ I, a ≤ i ∧ i < a+chunk ℓ.b k) :
    Trace (fun i => home H δ (v i)) I := by
  have hh (i) (h₁ : i ∈ I) : separation (v a) (v i) ≤ stepSize ℓ / 4 :=
    (walk_dist hv ha.le (hi i h₁).le (by have := hd i h₁; omega) (hd i h₁).2.le).trans
      (room_piece h hk)
  constructor
  · intro i hi' j hj' m h₁ h₂
    have hp := hh i hi'
    have hq := hh j hj'
    have hc : cushioned (stepSize ℓ/2) δ (v i) :=
      ((hs.pad h).mono (by omega : stepSize ℓ/2 + stepSize ℓ/4 ≤ stepSize ℓ)).move hp
    have ht := (sep_triangle _ _ _).trans (Nat.add_le_add ((sep_symm _ _).trans_le hp) hq)
    exact home_near ℓ.width hc (ht.trans (by omega)) (walk_dist hv (hi _ hi').le (hi _ hj').le h₁ h₂)
  intro i hi' j hj' he
  by_contra! hn
  have hh := home_equal ℓ.width he.symm
  exact hv.skips j i hn (hi _ hi').le ⟨(hv.moves j (hi _ hj')).1,(hv.moves i (hi _ hi')).1,by omega⟩

end Mott.Wind.Plots
