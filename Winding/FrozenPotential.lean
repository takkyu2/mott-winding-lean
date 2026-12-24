module

public import Winding.FrozenMean

/-! # A telescoping identity, valid even on null fibres -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Coins ι)
  (u w : Toss ι → ℝ) {J K F : Finset ι} {d : ℝ} {x : Toss ι}

def spent (J K : Finset ι) :=
  C.law.eval (fun a => w a * (conditional C u w K a - conditional C u w J a)^2)

def potential (J : Finset ι) :=
  C.law.eval (fun a => u a * conditional C u w J a)

theorem spent_eq (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a) (hk : K ⊆ J) :
    spent C u w J K = potential C u w K - potential C u w J := by
  let v := conditional C u w
  have h₁ := projection C u w hu hw (conditional_ignores C u w K)
  have h₂ := projection C u w hu hw ((conditional_ignores C u w J).mono hk)
  have h₃ := projection C u w hu hw (conditional_ignores C u w J)
  have hh (a : Toss ι) :
      w a * (v K a - v J a)^2 =
      w a * v K a * v K a - 2*(w a * v K a * v J a) + w a * v J a * v J a := by ring
  change C.law.eval (fun a => w a * (v K a - v J a)^2) = _
  simp_rw [hh]
  unfold v
  rw [Weighted.eval_add,Weighted.eval_sub,Weighted.eval_mul,h₁,h₂,h₃]
  unfold potential
  ring

theorem spent_add (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a) (hk : K ⊆ J) (hf : F ⊆ K) :
    spent C u w J K + spent C u w K F = spent C u w J F := by
  rw [spent_eq C u w hu hw hk,spent_eq C u w hu hw hf,spent_eq C u w hu hw (hf.trans hk)]
  ring

theorem spent_nonneg (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a) (J K : Finset ι) :
    0 ≤ spent C u w J K := C.law.eval_nonneg fun a _ =>
  mul_nonneg ((hu a).trans (hw a)) (sq_nonneg _)

theorem spent_budget (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a) (hk : K ⊆ J) :
    spent C u w J K ≤ C.law.eval u := by
  rw [spent_eq C u w hu hw hk]
  refine sub_le_self _ (C.law.eval_nonneg fun a _ =>
    mul_nonneg (hu a) (conditional_unit C u w hu hw J a).1) |>.trans ?_
  exact C.law.eval_mono fun a _ =>
    mul_le_of_le_one_right (hu a) (conditional_unit C u w hu hw K a).2

end Mott.Wind.Freeze
