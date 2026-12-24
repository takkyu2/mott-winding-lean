module

public import Winding.LoopPolynomial

/-! # Fourth coefficients for one, two, three and four cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Polynomial
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) (r : α → ℝ) (A B C₀ E : Finset α)

theorem mul1 (p q : ℝ[X]) : (p*q).coeff 1 =
      p.coeff 0 * q.coeff 1 +
      p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

theorem mul2 (p q : ℝ[X]) : (p*q).coeff 2 =
      p.coeff 0 * q.coeff 2 +
      p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

theorem mul3 (p q : ℝ[X]) : (p*q).coeff 3 =
      p.coeff 0 * q.coeff 3 +
      p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 +
      p.coeff 3 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

theorem mul4 (p q : ℝ[X]) : (p*q).coeff 4 =
      p.coeff 0 * q.coeff 4 +
      p.coeff 1 * q.coeff 3 +
      p.coeff 2 * q.coeff 2 +
      p.coeff 3 * q.coeff 1 +
      p.coeff 4 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

theorem mul0 (p q : ℝ[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by simp

omit [Fintype α] in
theorem singleton_coefficient (ha : netCharge r A = 0) :
    (loopPoly r A).coeff 4 = fourthMass r A - halfMass r A^2/2 := by
  rw [(loop_coeff r A).2.2.2.2,ha]
  ring

omit [Fintype α] in
theorem pair_coefficient (h : netCharge r B = -netCharge r A)
    (hd : thirdMass r B = -thirdMass r A) :
    (loopPoly r A * loopPoly r B).coeff 4 =
      -netCharge r A ^ 4/12 + (halfMass r A + halfMass r B)*netCharge r A^2/2 +
        halfMass r A * halfMass r B - 2*netCharge r A*thirdMass r A := by
  obtain ⟨a,b,c,d,_⟩ := loop_coeff r A
  obtain ⟨u,v,w,x,_⟩ := loop_coeff r B
  rw [mul4,a,u,zero_mul,mul_zero,b,c,d,v,w,x,h,hd]
  ring

omit [Fintype α] in
theorem triple_coefficient (hc : netCharge r C₀ = -netCharge r A - netCharge r B) :
    (loopPoly r A * (loopPoly r B * loopPoly r C₀)).coeff 4 =
      halfMass r A * netCharge r B * netCharge r C₀ +
      halfMass r B * netCharge r A * netCharge r C₀ +
      halfMass r C₀ * netCharge r A * netCharge r B := by
  obtain ⟨a,b,c,_,_⟩ := loop_coeff r A
  obtain ⟨p,q,s,_,_⟩ := loop_coeff r B
  obtain ⟨u,v,w,_,_⟩ := loop_coeff r C₀
  rw [mul4,a,zero_mul,mul3,mul2,mul1,mul0,p,u,b,c,q,s,v,w,hc]
  ring

omit [Fintype α] in
theorem quadruple_coefficient :
    (loopPoly r A * (loopPoly r B * (loopPoly r C₀ * loopPoly r E))).coeff 4 =
      netCharge r A * netCharge r B * netCharge r C₀ * netCharge r E := by
  obtain ⟨a,b,_⟩ := loop_coeff r A
  obtain ⟨p,q,_⟩ := loop_coeff r B
  obtain ⟨u,v,_⟩ := loop_coeff r C₀
  obtain ⟨w,x,_⟩ := loop_coeff r E
  simp only [mul4,mul3,mul2,mul1,mul0,a,p,u,w,b,q,v,x,zero_mul,mul_zero,zero_add,add_zero]
  ring

omit [Fintype α] in
theorem many_zero {n : ℕ} {Y : Finset (Finset α)} (hy : n < Y.card) :
    (∏ A ∈ Y, loopPoly r A).coeff n = 0 := by
  induction Y using Finset.induction_on generalizing n with
  | empty => simp at hy
  | @insert A Y ha ih =>
    rw [prod_insert ha,coeff_mul]
    rw [card_insert_of_notMem ha] at hy
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨i,j⟩ := t
    have hh : i+j = n := mem_antidiagonal.mp ht
    by_cases hi : i = 0
    · simp only [hi,(loop_coeff r A).1,zero_mul]
    simp only [ih (show j < Y.card by omega),mul_zero]

end Mott.Wind.Probe
