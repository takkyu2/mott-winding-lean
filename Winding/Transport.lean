module

public import Winding.RootAverage
public import Mott.Actual
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Exact moment transport through a finite record

A three-dimensional representation of the additive real numbers records
the constant, linear and quadratic observables. Slot permutations carry an
auxiliary frame so that the labels being followed never change.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}

abbrev Three := Fin 3

def jet (x : ℝ) : Matrix Three Three ℝ :=
  !![1, x, x^2; 0, 1, 2*x; 0, 0, 1]

@[simp] theorem jet_zero : jet 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jet,Matrix.one_apply]

theorem jet_add (x y : ℝ) : jet (x+y) = jet x * jet y := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jet,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

@[simp] theorem jet_square (x : ℝ) : jet x 0 2 = x^2 := rfl

abbrev JetFrame (S : Type) [Fintype S] (p : ℕ) := (Occ S p × Wiring p) × Three
abbrev Store (S : Type) (p : ℕ) := Config S p × Three
abbrev Vector (p : ℕ) := Fin p → ℝ

def tagged (C : Finset (Fin p)) (τ : Wiring p) (d : Vector p) : ℝ :=
  ∑ i ∈ C, d (τ i)

/-- The displacement per initial slot for a concatenated record. -/
def paths (π : A → Wiring p) (d : A → Vector p) (w : Fin n → A) : Vector p :=
  fun i => ∑ j : Fin n, d (w j) (lead (π ∘ w) j.val i)

omit [Fintype A] in
theorem lead_cons (σ : Wiring p) (π : Fin n → Wiring p) (i : Fin n) :
    lead (Fin.cons σ π) i.succ.val = lead π i.val * σ := by
  simp [lead,List.ofFn_succ]

omit [Fintype A] in
theorem paths_one (π : A → Wiring p) (d : A → Vector p) (w : Fin 1 → A) :
    paths π d w = d (w 0) := by funext i; simp [paths]

omit [Fintype A] in
theorem cons_comp (π : A → Wiring p) (a : A) (w : Fin n → A) :
    π ∘ Fin.cons a w = Fin.cons (π a) (π ∘ w) := by
  funext j; cases j using Fin.cases <;> simp

omit [Fintype A] in
theorem paths_cons (π : A → Wiring p) (d : A → Vector p) (a : A)
    (w : Fin n → A) (i : Fin p) :
    paths π d (Fin.cons a w) i = d a i + paths π d w (π a i) := by
  rw [paths,Fin.sum_univ_succ,cons_comp]
  simp only [Fin.cons_zero,Fin.val_zero,lead_zero,Perm.one_apply,Fin.cons_succ,
    lead_cons,Perm.mul_apply,paths]

omit [Fintype A] in
theorem tagged_cons (C : Finset (Fin p)) (τ : Wiring p) (π : A → Wiring p)
    (d : A → Vector p) (a : A) (w : Fin n → A) :
    tagged C τ (paths π d (Fin.cons a w)) =
      tagged C τ (d a) + tagged C (π a * τ) (paths π d w) := by
  simp only [tagged,paths_cons,sum_add_distrib,Perm.mul_apply]

def factor (C : Finset (Fin p)) (π : Wiring p) (d : Vector p)
    (τ σ : Wiring p) (i j : Three) : ℝ :=
  if π * τ = σ then jet (tagged C τ d) i j else 0

theorem factor_mul (C : Finset (Fin p)) (π σ : Wiring p) (d e : Vector p)
    (τ υ : Wiring p) (i j : Three) :
    (∑ ρ : Wiring p, ∑ k, factor C π d τ ρ i k * factor C σ e ρ υ k j) =
      if σ * π * τ = υ then jet (tagged C τ d + tagged C (π * τ) e) i j else 0 := by
  rw [sum_eq_single_of_mem (π*τ) (mem_univ _)]
  · simp only [factor,ite_true,jet_add,mul_assoc,Matrix.mul_apply]
    split <;> simp_all
  intro ρ _ hρ
  simp only [factor,ite_eq_right (Ne.symm hρ),zero_mul,sum_const_zero]

def transfer (R : Record S A) (π : A → Wiring p) (d : A → Vector p) (C : Finset (Fin p)) :
    Matrix (JetFrame S p) (JetFrame S p) ℝ :=
  Matrix.of fun x y => ∑ a, R.part x.1.1 y.1.1 a *
    factor C (π a) (d a) x.1.2 y.1.2 x.2 y.2

end Mott.Wind
