module

public import Mott.Anchors

/-! # Coordinate neighborhoods in the physical patch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}


def Near (R : ℕ) (x y : Point) :=
  ∀ i, x i ≤ y i + R ∧ y i ≤ x i + R

def ball (R : ℕ) (x : Point) :=
  (cube (fun i => x i - R) (2*R+1)).filter (Near R x)

@[simp] theorem mem_ball : y ∈ ball R x ↔ Near R x y := by
  refine mem_filter.trans (and_iff_right_of_imp fun h => cube_mem.mpr fun i => ?_)
  have := h i; omega

theorem ball_card (R : ℕ) (x : Point) : (ball R x).card ≤ (2*R+1)^3 :=
  (card_filter_le _ _).trans_eq (cube_size _ _)

theorem Near.refl (R : ℕ) (x : Point) : Near R x x :=
  fun _ => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem Near.symm (h : Near R x y) : Near R y x := fun i => (h i).symm

theorem Near.mono (h : Near R x y) (h' : R ≤ k) : Near k x y := by
  intro i; have := h i; omega

theorem Near.trans (h : Near R x y) (h' : Near k y z) : Near (R+k) x z := by
  intro i; have := h i; have := h' i; omega

theorem Near.eq (h : Near 0 x y) : x = y := by
  funext i; have := h i; omega

theorem Adj.near (h : Adj i x y) : Near 1 x y := by
  intro j
  by_cases h' : j = i
  · subst j; have := h.2; omega
  rw [h.1 j h']; omega

def Between (x y z : Point) :=
  ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)

theorem Between.left (x y : Point) : Between x y x :=
  fun _ => ⟨min_le_left _ _,le_max_left _ _⟩

theorem Between.right (x y : Point) : Between x y y :=
  fun _ => ⟨min_le_right _ _,le_max_right _ _⟩

theorem Between.trans (h : Between x y z) (h' : Between x z o) : Between x y o := by
  intro i; have := h i; have := h' i; omega

theorem Between.near (h : Between x y z) (h₁ : Near R o x) (h₂ : Near R o y) : Near R o z := by
  intro i; have := h i; have := h₁ i; have := h₂ i; omega

theorem towards (h : Near (R+1) x y) :
    ∃ z, Between x y z ∧ Near R x z ∧ Near 1 z y := by
  let z : Point := fun i => max (x i - R) (min (x i + R) (y i))
  refine ⟨z,?_,?_,?_⟩ <;> intro i <;> unfold z <;> have := h i <;> omega

theorem Near.steps (h : Near R x y) (w : Point → ℝ) (v : ℝ)
    (hc : ∀ u z, Between x y u → Between x y z → Near 1 u z → |w u - w z| ≤ v) :
    |w x - w y| ≤ R*v := by
  induction R generalizing y with
  | zero => simp [h.eq]
  | succ R ih =>
    obtain ⟨z,hz,h₁,h₂⟩ := towards h
    have h' := ih h₁ fun u q hu hq => hc u q (hz.trans hu) (hz.trans hq)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (w z) _).trans (add_le_add h' (hc _ _ hz (Between.right _ _) h₂))

theorem parent_cell (hh : 0 < H) (x : Point) (i : Axis) :
    parent H x i * H ≤ x i ∧ x i < parent H x i * H + H :=
  cube_mem.mp ((mem_tiles hh).mpr (rfl : parent H x = parent H x)) i

theorem parent_coordinate (hh : 0 < H) {a : ℕ} (h : a*H ≤ x i) (h' : x i < a*H+H) :
    parent H x i = a := by
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [parent,Nat.div_lt_iff_lt_mul hh,Nat.succ_mul]
    exact h'
  exact (Nat.le_div_iff_mul_le hh).mpr h

end BoxGrid
end Mott
