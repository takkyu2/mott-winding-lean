module

public import Mott.Precursors

/-! # Choosing the orientation from the middle third towards the inner target -/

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


open Chime

def aim (p : Site (3*H)) : Sign := fun i => decide (2*(p i).val ≤ 3*H)

variable {p q : Site (3*H)} {D : ℕ} {X : Point} [NeZero (3*H)]

theorem aim_coordinates (hp : Interior p H) (hs : 4*D < H)
    (hq : Inward p (aim p) d D q) (i : Axis) :
    H+d ≤ (q i).val ∧ (q i).val+d < 2*H := by
  have hh := hp i
  have hu := hq i
  let v := front (aim p) p q i
  by_cases ht : 2*(p i).val ≤ 3*H
  · have he : v + p i = q i := by simp [v,front,aim,ht]
    have h := congrArg Fin.val he
    rw [Fin.val_add_eq_ite] at h
    change d ≤ v.val ∧ v.val ≤ D at hu
    split at h <;> omega
  have he : v + q i = p i := by simp [v,front,aim,ht]
  have h := congrArg Fin.val he
  rw [Fin.val_add_eq_ite] at h
  change d ≤ v.val ∧ v.val ≤ D at hu
  split at h <;> omega

theorem aim_deep (hx : Padded H X) (hp : Interior p H) (hs : 4*D < H)
    (hq : Inward p (aim p) d D q) : Interior q H ∧ Deep H d X (venue H X q) := by
  constructor <;> intro i <;> have hh := aim_coordinates hp hs hq i
  · omega
  have := hx i; unfold venue base; omega

end BoxGrid
end Mott
