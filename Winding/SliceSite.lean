module

public import Winding.Stokes

/-! # Labeling all parallel slices in a fixed coordinate direction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
variable {d n : ℕ} {G : Point → Prop}
variable {g c z : ℕ} [NeZero L]
variable {U P : Site L → ℝ}
variable {e : Axis}
variable {x₁ x₂ : Fin L} {y₁ y₂ z₁ z₂ : ℕ}

def transverse (i : Axis) := Equiv.swap 0 i 1
def normal (i : Axis) := Equiv.swap 0 i 2

theorem transverse_ne (i : Axis) : transverse i ≠ i := by
  have he : Equiv.swap 0 i 1 ≠ Equiv.swap 0 i 0 :=
    (Equiv.swap 0 i).injective.ne (by decide)
  simpa only [transverse,normal,swap_apply_left] using he

theorem normal_ne (i : Axis) : normal i ≠ i := by
  have he : Equiv.swap 0 i 2 ≠ Equiv.swap 0 i 0 :=
    (Equiv.swap 0 i).injective.ne (by decide)
  simpa only [transverse,normal,swap_apply_left] using he

theorem axes_ne (i : Axis) : normal i ≠ transverse i :=
  (Equiv.swap 0 i).injective.ne (by decide)

def point (ℓ : Layout H) (i : Axis) (x : Fin L) (y z : ℕ) : Site L :=
  fun j => if j = i then x else if j = transverse i then Fin.ofNat L (bottom ℓ+y)
    else Fin.ofNat L (bottom ℓ+z)

@[simp] theorem point_i (ℓ : Layout H) (i : Axis) (x : Fin L) (y z : ℕ) :
    point ℓ i x y z i = x := by simp [point]

theorem point_y (h : Climb ℓ g c z L) (hy : y₁ ≤ stepSize ℓ) (i : Axis) (x : Fin L) (z' : ℕ) :
    (point ℓ i x y₁ z' (transverse i)).val = bottom ℓ+y₁ := by
  simp [point,transverse_ne,Nat.mod_eq_of_lt (by have := bottom_room h; omega : bottom ℓ+y₁ < L)]

theorem point_z (h : Climb ℓ g c z L) (hz : z₁ ≤ stepSize ℓ) (i : Axis) (x : Fin L) (y : ℕ) :
    (point ℓ i x y z₁ (normal i)).val = bottom ℓ+z₁ := by
  simp [point,normal_ne,axes_ne,Nat.mod_eq_of_lt (by have := bottom_room h; omega : bottom ℓ+z₁ < L)]

theorem point_strip (h : Climb ℓ g c z L) (hy : y₁ ≤ stepSize ℓ) (hz : z₁ ≤ stepSize ℓ)
    (i : Axis) (x : Fin L) : strip ℓ i (point ℓ i x y₁ z₁) := by
  intro j hj
  have := bottom_room h
  simp only [point,ite_eq_right hj]
  split <;> rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega

theorem point_inj (h : Climb ℓ g c z L) (hy : y₁ ≤ stepSize ℓ) (hy' : y₂ ≤ stepSize ℓ)
    (hz : z₁ ≤ stepSize ℓ) (hz' : z₂ ≤ stepSize ℓ)
    (he : point ℓ i x₁ y₁ z₁ = point ℓ i x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have h₁ := congrFun he i
  have h₂ := congrArg Fin.val (congrFun he (transverse i))
  have h₃ := congrArg Fin.val (congrFun he (normal i))
  rw [point_i,point_i] at h₁
  rw [point_y h hy,point_y h hy'] at h₂
  rw [point_z h hz,point_z h hz'] at h₃
  exact ⟨h₁,by omega,by omega⟩

theorem point_right (ℓ : Layout H) (i : Axis) (x : Fin L) (y z : ℕ) :
    separation (point ℓ i x y z) (point ℓ i (finRotate L x) y z) ≤ 1 := by
  have he : point ℓ i (finRotate L x) y z = Mott.ahead (point ℓ i x y z) i := by
    funext j
    by_cases hj : j = i
    · subst j; rw [Mott.ahead,Function.update_self,point_i,point_i]
    rw [Mott.ahead,Function.update_of_ne hj]
    simp [point,hj]
  rw [he]
  simpa only [sep_self,zero_add] using (ahead_sep (point ℓ i x y z) (point ℓ i x y z) i).2

theorem point_up (ℓ : Layout H) (i : Axis) (x : Fin L) (y z : ℕ) :
    separation (point ℓ i x y z) (point ℓ i x (y+1) z) ≤ 1 := by
  have he : point ℓ i x (y+1) z = Mott.ahead (point ℓ i x y z) (transverse i) := by
    funext j
    by_cases hj : j = transverse i
    · subst j
      rw [Mott.ahead,Function.update_self]
      simp only [point,ite_eq_right (transverse_ne _),ite_true,← Nat.add_assoc,
        fin_sum (L := L) (bottom ℓ+y) 1,finRotate_apply]
      rfl
    rw [Mott.ahead,Function.update_of_ne hj]
    simp [point,hj]
  rw [he]
  simpa only [sep_self,zero_add] using
    (ahead_sep (point ℓ i x y z) (point ℓ i x y z) (transverse i)).2

theorem point_seam (hL : 3 ≤ L) (ℓ : Layout H) (i : Axis) (x : Fin L) (y z : ℕ) :
    seam i (point ℓ i x y z) (point ℓ i (finRotate L x) y z) = line x := by
  have h := rotate_lift x
  simp only [seam,point_i,line,flag]
  split_ifs at * <;> first | rfl | omega

end Passage
end Mott.Wind
