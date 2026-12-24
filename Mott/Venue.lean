module

public import Mott.SpatialFlow
public import Mott.LocalBound

/-! # The middle third of a clock frame and its spatial coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

open Chime

variable {X : Point} {p q : Site (3*H)}


def Padded (H : ℕ) (X : Point) := ∀ i, H ≤ X i * H

def base (H : ℕ) (X : Point) : Point := fun i => X i * H - H

def venue (H : ℕ) (X : Point) (p : Site (3*H)) : Point :=
  fun i => base H X i + (p i).val

def Deep (H R : ℕ) (X x : Point) :=
  ∀ i, X i * H + R ≤ x i ∧ x i + R < X i * H + H

theorem Deep.shift (h : Deep H R X x) (hy : Near k x y) (hr : k+d ≤ R) :
    Deep H d X y := by
  intro i; have := h i; have := hy i; omega

theorem Deep.owner (h : Deep H R X x) : parent H x = X := by
  funext i; have := h i; apply parent_coordinate <;> omega

theorem Deep.safe {A : Point → Prop} (h : Deep H R X x) (ha : A X) :
    Safe H R A x := by
  intro y hy
  rw [(h.shift hy (d := 0) (by omega)).owner]; exact ha

theorem Deep.mem (h : Deep H R X x) : x ∈ tiles H X :=
  cube_mem.mpr fun i => by have := h i; omega

theorem deep_zero : Deep H 0 X x ↔ x ∈ tiles H X := by simp [Deep,tiles_cube,cube_mem]

theorem venue_inj (H : ℕ) (X : Point) : Function.Injective (venue H X) := by
  intro p q he; funext i
  exact Fin.ext (Nat.add_left_cancel (congrFun he i))

theorem venue_at (hx : x ∈ tiles H X) (hp : Padded H X) :
    ∃ p, Interior p H ∧ venue H X p = x := by
  have ht (i : Axis) :
      H ≤ x i - base H X i ∧ x i - base H X i + H < 3*H := by
    have := cube_mem.mp hx i; have := hp i; unfold base; omega
  refine ⟨fun i => ⟨x i - base H X i,by have := ht i; omega⟩,ht,?_⟩
  funext i
  exact Nat.add_sub_of_le ((Nat.sub_le _ _).trans (cube_mem.mp hx i).1)

theorem Interior_near (hp : Interior p H) (hq : separation p q ≤ R) (hr : R ≤ H) :
    Near R (venue H X p) (venue H X q) := by
  intro i
  have := hp i; have he := (ring_le p q i).trans hq
  unfold ringSep Nat.dist at he; unfold venue; omega

theorem Near.separation_le (h : Near R (venue H X p) (venue H X q)) :
    separation p q ≤ 3*R := by
  have ht (i : Axis) : ringSep (p i) (q i) ≤ R := by
    have he := h i; unfold venue at he; unfold ringSep Nat.dist; omega
  refine (sum_le_sum (s := univ) (fun i _ => ht i)).trans_eq ?_
  simp [Axis]

theorem venue_near (hp : Interior p H) (h : Near R (venue H X p) y) (hr : R ≤ H) :
    ∃ q, venue H X q = y ∧ separation p q ≤ 3*R := by
  have ht (i : Axis) : base H X i ≤ y i ∧ y i < base H X i + 3*H := by
    have := hp i; have he := h i; unfold venue at he; omega
  let q : Site (3*H) := fun i => ⟨y i-base H X i,by have := ht i; omega⟩
  have he : venue H X q = y := funext fun i => Nat.add_sub_of_le (ht i).1
  exact ⟨q,he,Near.separation_le (X := X) (by rwa [he])⟩

theorem close_box (hh : 0 < H) (h : Near R x y) (hr : R ≤ H) :
    Near 1 (parent H x) (parent H y) := by
  have ht (u v : ℕ) (hp : u ≤ v+R) : u/H ≤ v/H+1 := by
    have h' : u/H ≤ (v+H)/H := Nat.div_le_div_right (hp.trans (Nat.add_le_add_left hr v))
    rwa [Nat.add_div_right _ hh] at h'
  exact fun i => ⟨ht _ _ (h i).1,ht _ _ (h i).2⟩

end BoxGrid
end Mott
