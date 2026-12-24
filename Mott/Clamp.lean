module

public import Mott.Close

/-! # Insetting all addresses in each base cube and crossing a shared face -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

variable {A : Point → Prop}


def Safe (H R : ℕ) (A : Point → Prop) (x : Point) :=
  ∀ y, Near R x y → A (parent H y)

theorem Safe.center (h : Safe H R A x) : A (parent H x) := h x (Near.refl _ _)

theorem Safe.shift (h : Safe H R A x) (hy : Near k x y) (hd : k+d ≤ R) :
    Safe H d A y := fun _ hz => h _ ((hy.trans hz).mono hd)

def inset (H R : ℕ) (x : Point) : Point := fun i =>
  max (parent H x i * H + R) (min (x i) (parent H x i * H + H - (R+1)))

theorem inset_bounds (hh : 2*R < H) (x : Point) (i : Axis) :
    parent H x i * H + R ≤ inset H R x i ∧
    inset H R x i + R < parent H x i * H + H := by
  unfold inset; omega

theorem inset_near (hh : 2*R < H) (x : Point) : Near R x (inset H R x) := by
  intro i
  have := parent_cell (by omega : 0 < H) x i
  unfold inset; omega

theorem inset_parent (hh : 2*R < H) (h : Near R (inset H R x) y) :
    parent H y = parent H x := by
  funext i; have := h i; have := inset_bounds hh x i
  apply parent_coordinate (by omega) <;> omega

theorem Adj.index (h : Adj i x y) (hh : 0 < H) :
    parent H x i ≤ parent H y i ∧ parent H y i ≤ parent H x i + 1 := by
  rw [parent,parent,← h.2]
  refine ⟨Nat.div_le_div_right (by omega),Nat.le_of_lt_succ ?_⟩
  rw [Nat.div_lt_iff_lt_mul hh,Nat.succ_mul,Nat.succ_mul]
  have ht := parent_cell hh x i
  unfold parent at ht
  omega

theorem Adj.bridge (h : Adj i x y) (hh : 2*R < H)
    (hz : Between (inset H R x) (inset H R y) z) (hw : Near R z o) :
    parent H o = parent H x ∨ parent H o = parent H y := by
  have hp : 0 < H := by omega
  have ha (j : Axis) (hj : j ≠ i) : parent H x j = parent H y j := by simp [parent,h.1 j hj]
  have hb (j : Axis) (hj : j ≠ i) : parent H o j = parent H x j := by
    have := hz j; have := hw j; have := inset_bounds hh x j
    have he : inset H R x j = inset H R y j := by simp [inset,ha j hj,h.1 j hj]
    apply parent_coordinate hp <;> omega
  have hd := h.index hp
  have hu := hz i; have hv := hw i
  have hx := inset_bounds hh x i; have hy := inset_bounds hh y i
  have hl := Nat.mul_le_mul_right H hd.1
  have hr := Nat.mul_le_mul_right H hd.2
  rw [Nat.succ_mul] at hr
  by_cases hc : o i < parent H x i * H + H
  · left; funext j
    by_cases hj : j = i
    · subst j; apply parent_coordinate hp _ hc; omega
    exact hb j hj
  right; funext j
  by_cases hj : j = i
  · subst j; apply parent_coordinate hp <;> omega
  exact (hb j hj).trans (ha j hj)

theorem Adj.shield (h : Adj i x y) (hh : 2*R < H)
    (hx : A (parent H x)) (hy : A (parent H y))
    (hz : Between (inset H R x) (inset H R y) z) : Safe H R A z := by
  intro o ho
  rcases h.bridge hh hz ho with h'|h' <;> rwa [h']

end BoxGrid
end Mott
