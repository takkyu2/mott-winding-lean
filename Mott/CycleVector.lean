module

public import Mott.Clipped

/-! # Coordinates indexed by actual sets of labels in a cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] {p : ℕ} [NeZero p] {k m : ℕ}
  {A B C : Weighted S} {x y : S} {q : Tip S p}
variable {Z : ℝ}

def cycleAt (σ : Wiring p) (i : Fin p) (C : Finset (Fin p)) := flag (orbit σ i = C)

omit [NeZero p] in
theorem cycleAt_same (σ : Wiring p) (i j : Fin p) :
    (∑ C, cycleAt σ i C * cycleAt σ j C) = flag (σ.SameCycle i j) := by
  rw [sum_eq_single_of_mem (orbit σ i) (mem_univ _)]
  · rw [cycleAt,flag_one rfl,one_mul,cycleAt]
    exact congrArg flag (propext ⟨fun h => mem_orbit.mp (h ▸ orbit_self σ j),
      fun h => (orbit_eq h).symm⟩)
  intro C _ hn
  rw [cycleAt,flag_zero hn.symm,zero_mul]

theorem gram_difference {ι : Type} [Fintype ι] (x y z : ι → ℝ)
    (hz : ∑ i, z i * z i ≤ 1) :
    ((∑ i, x i*z i) - (∑ i, y i*z i))^2 ≤
      (∑ i, x i*x i) + (∑ i, y i*y i) - 2*(∑ i, x i*y i) := by
  have hu := sum_mul_sq_le_sq_mul_sq univ (fun i => x i-y i) z
  have hl : ∑ i, z i ^ 2 ≤ 1 := by simpa only [sq] using hz
  refine le_trans ?_ ((hu.trans (mul_le_of_le_one_right (sum_nonneg
    (fun _ _ => sq_nonneg _)) hl)).trans_eq ?_)
  · simp only [sub_mul,sum_sub_distrib,le_refl]
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

namespace Tip
def entry (q : Tip S p) (k : ℕ) (x : S) (C : Finset (Fin p)) :=
  q.member k x * cycleAt q.2 (resident q.1 x) C

def vector (q : Tip S p) (k m : ℕ) (Z : ℝ) (A : Weighted S) (C : Finset (Fin p)) :=
  q.scale m Z A * A.eval (fun x => q.entry k x C)

theorem by_cycles (q : Tip S p) (k : ℕ) (x y : S) :
    (∑ C, q.entry k x C * q.entry k y C) = q.coupled k x y := by
  unfold entry
  simp only [mul_mul_mul_comm (q.member k x) _ (q.member k y),← mul_sum,cycleAt_same]
  by_cases he : q.2.SameCycle (resident q.1 x) (resident q.1 y)
  · simp only [coupled,member,long_same he,he,and_true,flag_one,mul_one]
    by_cases hl : Long k q.2 (resident q.1 y) <;> by_cases hx : q.Seen x <;> simp [flag,hx,hl]
  rw [flag_zero he,mul_zero,coupled,flag_zero (fun h => he h.2.2.2)]

theorem gram (q : Tip S p) (k m : ℕ) (Z : ℝ) (A B : Weighted S) :
    q.scaled k m Z A B =
      ∑ C, q.vector k m Z A C * q.vector k m Z B C := by
  unfold scaled vector
  simp only [mul_mul_mul_comm (q.scale m Z A) _ (q.scale m Z B),← mul_sum]
  refine congrArg (q.scale m Z A * q.scale m Z B * ·) ?_
  simp only [← A.eval_right,← B.eval_mul,← A.eval_sum,← B.eval_sum,by_cycles,cross]

theorem gram_bound (q : Tip S p) (h : m ≤ k) (hz : 0 < Z)
    (A B C : Weighted S) :
    (q.scaled k m Z A C - q.scaled k m Z B C)^2 ≤
      q.scaled k m Z A A + q.scaled k m Z B B - 2*q.scaled k m Z A B := by
  simp only [gram]
  exact gram_difference _ _ _ (by rw [← gram]; exact q.scaled_le h hz _ _)

theorem compare (q : Tip S p) (h : m ≤ k) (hz : 0 < Z)
    (A B C : Weighted S) :
    2*(q.scaled k m Z A C - q.scaled k m Z B C)^2 ≤
      q.normGap k m Z A A + q.normGap k m Z B B - 2*q.normGap k m Z A B +
        2*(1-q.fraction k m Z A)^2 + 2*(1-q.fraction k m Z B)^2 := by
  unfold normGap
  nlinarith only [q.gram_bound h hz A B C,
    sq_nonneg (2-q.fraction k m Z A-q.fraction k m Z B)]

end Tip
end Mott
