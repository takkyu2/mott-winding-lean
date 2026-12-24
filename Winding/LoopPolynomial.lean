module

public import Winding.GateProduct
public import Mathlib.Algebra.Polynomial.Roots

/-! # The polynomial identity and the first four elementary symmetric functions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Polynomial
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) (r : α → ℝ) (A B C₀ E : Finset α)

def netCharge := ∑ x ∈ A, r x
def halfMass := (∑ x ∈ A, r x ^ 2) / 2
def thirdMass := (∑ x ∈ A, r x ^ 3) / 3
def fourthMass := (∑ x ∈ A, r x ^ 4) / 4

def partPoly : ℝ[X] := ∏ x ∈ A, (1 + X * C (r x))
def loopPoly : ℝ[X] := 1 - partPoly r A
def circuitPoly (f : Perm α) := ∏ U ∈ loops f, loopPoly r U

theorem avg_coeff_zero [Nonempty α] (hb : D.Built) (h : ι → ℝ) (k : ℕ) :
    (fair ι).law.eval (fun a => (circuitPoly (signed D univ h) (D.run a)).coeff k) = 0 := by
  let P := (fair ι).law
  have hp : ∑ a ∈ P.dom,
      C (P.w a) * circuitPoly (signed D univ h) (D.run a) = 0 := by
    apply Polynomial.funext
    intro u
    simp only [eval_finsetSum,eval_mul,eval_C,eval_zero,circuitPoly,eval_prod,
      loopPoly,partPoly,eval_sub,eval_one,eval_add,eval_X]
    exact generating_zero D hb h u
  have he := congrArg (fun p : ℝ[X] => p.coeff k) hp
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at he
  exact he

omit [Fintype α] in
theorem part_coeff :
    (partPoly r A).coeff 0 = 1 ∧
    (partPoly r A).coeff 1 = netCharge r A ∧
    (partPoly r A).coeff 2 = netCharge r A ^ 2/2 - halfMass r A ∧
    (partPoly r A).coeff 3 = netCharge r A ^ 3/6 - netCharge r A * halfMass r A +
      thirdMass r A ∧
    (partPoly r A).coeff 4 = netCharge r A ^ 4/24 - netCharge r A ^ 2*halfMass r A/2 +
      netCharge r A * thirdMass r A + halfMass r A ^ 2/2 - fourthMass r A := by
  induction A using Finset.induction_on with
  | empty =>
    norm_num [partPoly,netCharge,halfMass,thirdMass,fourthMass,coeff_one]
  | @insert x A hx ih =>
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := ih
    have he : partPoly r (insert x A) = partPoly r A + X * (C (r x) * partPoly r A) := by
      rw [partPoly,prod_insert hx,add_mul,one_mul,mul_assoc]
      rfl
    have hs (n : ℕ) : (partPoly r (insert x A)).coeff (n+1) =
        (partPoly r A).coeff (n+1) + r x * (partPoly r A).coeff n := by
      rw [he,coeff_add,coeff_X_mul,coeff_C_mul]
    have h₀' : (partPoly r (insert x A)).coeff 0 = 1 := by
      rw [he,coeff_add,coeff_X_mul_zero,h₀,add_zero]
    refine ⟨h₀',?_,?_,?_,?_⟩
    · rw [hs 0,h₁,h₀]; unfold netCharge; rw [sum_insert hx]; ring
    · rw [hs 1,h₂,h₁]; unfold netCharge halfMass; simp only [sum_insert hx]; ring
    · rw [hs 2,h₃,h₂]; unfold netCharge halfMass thirdMass; simp only [sum_insert hx]; ring
    rw [hs 3,h₄,h₃]
    unfold netCharge halfMass thirdMass fourthMass
    simp only [sum_insert hx]
    ring

omit [Fintype α] in
theorem loop_coeff :
    (loopPoly r A).coeff 0 = 0 ∧
    (loopPoly r A).coeff 1 = -netCharge r A ∧
    (loopPoly r A).coeff 2 = halfMass r A - netCharge r A ^ 2/2 ∧
    (loopPoly r A).coeff 3 = -netCharge r A ^ 3/6 + netCharge r A * halfMass r A -
      thirdMass r A ∧
    (loopPoly r A).coeff 4 = -netCharge r A ^ 4/24 + netCharge r A ^ 2*halfMass r A/2 -
      netCharge r A * thirdMass r A - halfMass r A ^ 2/2 + fourthMass r A := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := part_coeff r A
  simp only [loopPoly,coeff_sub,h₀,h₁,h₂,h₃,h₄]
  norm_num [coeff_one]
  constructor <;> ring

end Mott.Wind.Probe
