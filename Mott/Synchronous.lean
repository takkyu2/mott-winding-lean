module

public import Mott.ProductLimit
public import Mott.Atomic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # A positive finite time mesh on the labelled configuration space
In a substep each particle can independently stay or take one edge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator

namespace Mott

theorem deriv_matrix {X : Type} [Fintype X] [DecidableEq X]
    {A : ℝ → Matrix X X ℝ} {B : Matrix X X ℝ}
    (h : ∀ x y, HasDerivAt (fun t => A t x y) (B x y) 0) : HasDerivAt A B 0 := by
  refine (hasDerivAt_iff_tendsto_slope_zero (f := A) (f' := B) (x := 0)).mpr ?_
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  exact hasDerivAt_iff_tendsto_slope_zero.mp (h x y)

variable {S : Type} [Fintype S] [DecidableEq S] {p : ℕ}

/-- Transfer with independent per-particle factors. -/
def parallelStep (p : ℕ) (B : Matrix S S ℝ) (t : ℝ) :
    Matrix (Config S p) (Config S p) ℝ := Matrix.of fun x y =>
  ∏ i, ((if x i = y i then 1 else 0) + t * B (x i) (y i))

/-- The coefficient linear in time is a sum over actual particle labels. -/
def linearHop (p : ℕ) (B : Matrix S S ℝ) :
    Matrix (Config S p) (Config S p) ℝ := Matrix.of fun x y =>
  ∑ i, (if ∀ j, j ≠ i → x j = y j then 1 else 0) * B (x i) (y i)

omit [Fintype S] in
@[simp] theorem parallelStep_zero (p : ℕ) (B : Matrix S S ℝ) : parallelStep p B 0 = 1 := by
  ext x y
  simp [parallelStep, prod_boole, Matrix.one_apply, funext_iff]

theorem parallelStep_deriv (p : ℕ) (B : Matrix S S ℝ) :
    HasDerivAt (parallelStep p B) (linearHop p B) 0 := by
  apply deriv_matrix
  intro x y
  let f := fun (i : Fin p) (t : ℝ) => (if x i = y i then 1 else 0) + t * B (x i) (y i)
  have hd (i : Fin p) : HasDerivAt (f i) (B (x i) (y i)) 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).mul_const (B (x i) (y i))).const_add
      (if x i = y i then 1 else 0)
  have hu := HasDerivAt.fun_finsetProd (u := univ) (f := f)
    (f' := fun i => B (x i) (y i)) (fun i _ => hd i)
  simpa [parallelStep, linearHop, f, prod_boole, smul_eq_mul] using hu

def traffic {E : Type} [Fintype E] (a b : E → S) (k : E → ℝ) : Matrix S S ℝ :=
  ∑ e, single (a e) (b e) (k e)

omit [Fintype S] [DecidableEq S] in
theorem update_eq_iff (x y : Config S p) (i : Fin p) (b : S) :
    Function.update x i b = y ↔ b = y i ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro rfl
    simp
    intro j hj
    rw [Function.update_of_ne hj]
  · rintro ⟨h,h'⟩
    funext j
    by_cases e : j = i
    · subst j; simp [h]
    · rw [Function.update_of_ne e]; exact h' j e

omit [Fintype S] in
theorem linearHop_traffic {E : Type} [Fintype E] (p : ℕ) (a b : E → S) (k : E → ℝ) :
    linearHop p (traffic a b k) = ∑ e, k e • move p (a e) (b e) := by
  ext x y
  simp only [linearHop, of_apply, traffic, Matrix.sum_apply, Matrix.single_apply, mul_sum,
    Matrix.smul_apply, smul_eq_mul, move, update_eq_iff]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
  simp only [eq_comm (a := a e) (b := x i)]
  split_ifs <;> simp_all only [one_mul, mul_one, zero_mul, mul_zero] <;> tauto

/-- Site-local interaction followed by the independent displacements. -/
def slice (p : ℕ) (h : ℝ) (B : Matrix S S ℝ) (t : ℝ) :
    Matrix (Config S p) (Config S p) ℝ :=
  exp (t • (-diagonal fun x : Config S p => diagonalEnergy h (occupation x))) * parallelStep p B t

def drift (p : ℕ) (h : ℝ) (B : Matrix S S ℝ) : Matrix (Config S p) (Config S p) ℝ :=
  (-diagonal fun x : Config S p => diagonalEnergy h (occupation x)) + linearHop p B

theorem slice_apply (h : ℝ) (B : Matrix S S ℝ) (t : ℝ) (x y : Config S p) :
    slice p h B t x y = Real.exp (-t * diagonalEnergy h (occupation x)) * parallelStep p B t x y := by
  rw [slice, smul_neg, ← diagonal_smul, diagonal_neg, exp_diagonal, Matrix.diagonal_mul]
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ, neg_mul]

@[simp] theorem slice_zero (p : ℕ) (h : ℝ) (B : Matrix S S ℝ) : slice p h B 0 = 1 := by
  simp [slice]

theorem slice_deriv (p : ℕ) (h : ℝ) (B : Matrix S S ℝ) :
    HasDerivAt (slice p h B) (drift p h B) 0 := by
  have hd := hasDerivAt_exp_smul_const
    (-diagonal fun x : Config S p => diagonalEnergy h (occupation x)) (0 : ℝ)
  simpa only [drift, Pi.mul_def, zero_smul, exp_zero, parallelStep_zero, one_mul, mul_one] using! hd.mul (parallelStep_deriv p B)

theorem slice_limit [Nonempty S] (p : ℕ) (h w : ℝ) (B : Matrix S S ℝ) :
    Tendsto (fun n : ℕ => slice p h B (w / n) ^ n) atTop (𝓝 (exp (w • drift p h B))) := by
  have hd : HasDerivAt (fun t : ℝ => slice p h B (t * w)) (w • drift p h B) 0 := by
    have hd' : HasDerivAt (slice p h B) (drift p h B) (0 * w) := by
      rw [zero_mul]; exact slice_deriv _ _ _
    simpa [Function.comp_def] using! hd'.scomp (0:ℝ) ((hasDerivAt_id' _).mul_const w)
  simpa only [one_div, inv_mul_eq_div] using! product_limit hd (by simp)

end Mott
