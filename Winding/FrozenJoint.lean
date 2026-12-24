module

public import Winding.FrozenPotential

/-! # A joint weight for the parent and split settings -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Coins ι)
  (u w : Toss ι → ℝ) {J K F : Finset ι} {d : ℝ} {x : Toss ι}

open Level

def joint (u w : Toss ι → ℝ) (d : ℝ) (x : Toss ι) := u x + d⁻¹ * w x

def post (d : ℝ) (J : Finset ι) := conditional C u (joint u w d) J

def energy (J : Finset ι) (x : Toss ι) := C.avg J w x / C.avg J u x

def pulse (d : ℝ) (J : Finset ι) (x : Toss ι) :=
  if 0 < C.avg J u x then amp d (energy C u w J x) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem joint_ge (hw : ∀ a, 0 ≤ w a) (hd : 0 < d) (a : Toss ι) : u a ≤ joint u w d a :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (hw a))

theorem energy_nonneg (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, 0 ≤ w a) (J : Finset ι)
    (x : Toss ι) : 0 ≤ energy C u w J x := div_nonneg (C.avg_nonneg J hw x) (C.avg_nonneg J hu x)

theorem joint_avg (d : ℝ) (J : Finset ι) (x : Toss ι) :
    C.avg J (joint u w d) x = C.avg J u x + d⁻¹ * C.avg J w x := by
  unfold Coins.avg joint
  rw [Weighted.eval_add,Weighted.eval_mul]

theorem post_eq (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, 0 ≤ w a) (hd : 0 < d)
    (J : Finset ι) (x : Toss ι) :
    post C u w d J x = Real.sqrt d * pulse C u w d J x := by
  rw [post,conditional,joint_avg,pulse]
  split
  next hx =>
    have he := C.avg_nonneg J hw x
    rw [amp,← mul_div_assoc,← sq,Real.sq_sqrt hd.le,energy]
    field_simp
  next hx =>
    rw [le_antisymm (le_of_not_gt hx) (C.avg_nonneg J hu x),zero_div,mul_zero]

theorem post_live (hd : 0 < d) (hx : 0 < C.avg J u x) :
    post C u w d J x = bias d (energy C u w J x) := by
  rw [post,conditional,joint_avg,bias,energy]
  rw [show C.avg J u x + d⁻¹ * C.avg J w x =
      (C.avg J u x / d) * (d + C.avg J w x / C.avg J u x) by field_simp]
  rw [← div_div]
  congr 1
  field_simp

theorem pulse_ignores (J : Finset ι) (d : ℝ) : Ignores J (pulse C u w d J) := by
  intro x y he
  rw [pulse,pulse,energy,energy,C.avg_ignores J w _ _ he,C.avg_ignores J u _ _ he]

end Mott.Wind.Freeze
