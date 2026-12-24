module

public import Winding.PinChance

/-! # Weighted orthogonal projection when a subset of switches is revealed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Coins ι)
  (u w : Toss ι → ℝ) {J K F : Finset ι} {d : ℝ} {x : Toss ι}

/-- J is the set left free. A fibre without any weight is assigned zero. -/
def conditional (J : Finset ι) (x : Toss ι) :=
  C.avg J u x / C.avg J w x

theorem conditional_ignores (J : Finset ι) : Ignores J (conditional C u w J) :=
  fun a b he => by rw [conditional,conditional,C.avg_ignores J u _ _ he,C.avg_ignores J w _ _ he]

theorem conditional_unit (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a) (J : Finset ι)
    (x : Toss ι) : 0 ≤ conditional C u w J x ∧ conditional C u w J x ≤ 1 := by
  have hx := C.avg_nonneg J hu x
  have h := C.avg_mono J hw x
  refine ⟨div_nonneg hx (hx.trans h),?_⟩
  rcases (hx.trans h).eq_or_lt with he|he
  · rw [conditional,← he,div_zero]; norm_num
  exact (div_le_one he).mpr h

theorem conditional_weight (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a) (J : Finset ι)
    (x : Toss ι) : C.avg J w x * conditional C u w J x = C.avg J u x := by
  have hx := C.avg_nonneg J hu x
  have h := C.avg_mono J hw x
  rcases (hx.trans h).eq_or_lt with he|he
  · rw [← he,zero_mul]
    exact le_antisymm hx (h.trans he.ge)
  exact mul_div_cancel₀ _ he.ne'

theorem projection (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a)
    {g : Toss ι → ℝ} (hg : Ignores J g) :
    C.law.eval (fun a => w a * conditional C u w J a * g a) =
      C.law.eval (fun a => u a * g a) := by
  have hi : Ignores J (fun a => conditional C u w J a * g a) :=
    fun a b h => congrArg₂ _ (conditional_ignores C u w J a b h) (hg a b h)
  simp only [mul_assoc]
  rw [← C.avg_test J w hi,← C.avg_test J u hg]
  exact C.law.eval_congr fun a _ => by rw [← mul_assoc,conditional_weight C u w hu hw]

end Mott.Wind.Freeze
