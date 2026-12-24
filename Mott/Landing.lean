module

public import Mott.Direction
public import Mott.SquareRadius

/-! # A Lipschitz minorant for a directed rectangular displacement -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable [NeZero L]
open Circle
variable {f g : Site L → ℝ}


def ramp (k : ℕ) (x : Fin L) := min k (min (x.val - k) (2^24*k - x.val))

def pad (k : ℕ) (x : Site L) : ℕ := univ.inf' univ_nonempty (fun i => ramp k (x i))

def score (k : ℕ) (x : Site L) : ℝ := pad k x

omit [NeZero L] in
theorem pad_le (k : ℕ) (x : Site L) (i : Axis) : pad k x ≤ ramp k (x i) :=
  inf'_le _ (mem_univ i)

omit [NeZero L] in
theorem le_pad (h : ∀ i, n ≤ ramp k (x i)) : n ≤ pad k x :=
  le_inf' _ _ (fun i _ => h i)

omit [NeZero L] in
theorem score_bounds (k : ℕ) (x : Site L) : 0 ≤ score k x ∧ score k x ≤ k := by
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ((pad_le k x 0).trans (min_le_left _ _))⟩

omit [NeZero L] in
theorem score_target (h : 0 < score k x) (i : Axis) :
    k < (x i).val ∧ (x i).val < 2^24*k := by
  have hh := (Nat.cast_pos.mp h).trans_le (pad_le k x i)
  unfold ramp at hh; omega

omit [NeZero L] in
theorem pad_change (h : ∀ i, ramp k (x i) ≤ ramp k (y i) + 1) : pad k x ≤ pad k y + 1 := by
  have hh : pad k x - 1 ≤ pad k y :=
    le_pad fun i => Nat.sub_le_iff_le_add.mpr ((pad_le k x i).trans (h i))
  omega

omit [NeZero L] in
theorem score_gentle (hL : 2^24*k < L) : Gentle (score (L := L) k) := by
  intro x i
  have he (j : Axis) :
      ramp k (ahead x i j) ≤ ramp k (x j) + 1 ∧
      ramp k (x j) ≤ ramp k (ahead x i j) + 1 := by
    by_cases hh : j = i
    · subst j
      simp only [ramp,ahead,Function.update_self]
      have h := rotate_lift (x i)
      split at h <;> omega
    simp [ahead,hh]
  rw [abs_le]
  have h₁ : score k (ahead x i) ≤ score k x + 1 := by
    unfold score; exact_mod_cast pad_change (x := ahead x i) (y := x) (fun j => (he j).1)
  have h₂ : score k x ≤ score k (ahead x i) + 1 := by
    unfold score; exact_mod_cast pad_change (x := x) (y := ahead x i) (fun j => (he j).2)
  constructor <;> linarith

def central (k : ℕ) (x : Site L) :=
  ∀ i, 2*k < ringSep 0 (x i) ∧ ringSep 0 (x i) < 2^23*k

theorem sign_choice (x : Fin L) :
    ∃ b : Bool, (if b then x - 0 else 0 - x).val = ringSep 0 x := by
  unfold ringSep Nat.dist
  by_cases h : x.val ≤ L-x.val
  · exact ⟨true,by simp only [ite_true,sub_zero,Fin.val_zero]; omega⟩
  refine ⟨false,?_⟩
  simp only [Bool.false_eq_true,ite_false,zero_sub,Fin.val_neg',Fin.val_zero]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem score_sum (k : ℕ) (x : Site L) :
    k * flag (central k x) ≤ ∑ o : Sign, score k (front o 0 x) := by
  by_cases h : central k x
  · rw [flag_one h,mul_one]
    choose o ho using fun i => sign_choice (x i)
    refine le_trans ?_ (single_le_sum (f := fun s => score k (front s 0 x))
      (fun o _ => (score_bounds k _).1) (mem_univ o))
    apply Nat.cast_le.mpr
    refine le_pad fun i => ?_
    have hi : (front o 0 x i).val = ringSep 0 (x i) := ho i
    obtain ⟨ha,hb⟩ := h i
    rw [ramp,hi]; omega
  rw [flag_zero h,mul_zero]
  exact sum_nonneg fun _ _ => (score_bounds k _).1

theorem eight_signs : Fintype.card Sign = 8 := by simp [Sign,Axis]

end Chime
end Mott
