module

public import Winding.Waiting
public import Mott.Twist

/-! # A block with uniformly positive mass for a prescribed exchange -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}

variable {π : Perm S}

theorem reciprocal (L : ℕ) (r : ℝ) (x y : Site L) :
    cubicRates L r x y = cubicRates L r y x := by
  simp only [cubicRates,traffic,Matrix.sum_apply,single_apply]
  refine Fintype.sum_equiv (reverseEdge L) _ _ fun e => ?_
  simp only [(reverse_edge e 0).1,(reverse_edge e 0).2.1,and_comm]

def span (c k : ℕ) := k*(2*c)

theorem block_lower (hp : Inside R π) (hx : x ∈ R) (hy : y ∈ R) (hn : x ≠ y)
    (hb : ∀ x y, 0 ≤ B x y) (hd : ∀ x, B x x = 0) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (h₁ : r ≤ B x y) (h₂ : r ≤ B y x)
    (hc : 1 ≤ c*t) (hu : c*t ≤ 2) (hk : u ≤ k*r^2) (h : ℝ) :
    u/128 ≤ (K R h t B ^ span c k) π (swap x y * π : Perm S) := by
  have ha := K_nonneg hb ht R h
  have hp' : Inside R (swap x y * π : Perm S) := (inside_swap hx hy).comp hp
  have he : (π : S → S) ≠ ⇑(swap x y * π : Perm S) := by
    intro e
    exact hn (by simpa using congrFun e (π.symm x))
  rw [span,Nat.mul_comm,pow_mul]
  refine le_trans ?_ (Steps.one_hop (entries_pow_nonneg ha _)
    (Steps.wait_le ha (perm_rest hp hd h t).ge _) (Steps.wait_le ha (perm_rest hp' hd h t).ge _)
    he k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (unit_exchange hp hx hy hn hb hd ht hr h₁ h₂ hc hu h) (by positivity))
  have h₄ : Real.exp 4 ≤ 128 := by
    have h' := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
    rw [← Real.exp_nat_mul] at h'
    norm_num at h'
    linarith only [h']
  calc
    _ ≤ (k:ℝ)*r^2/128 := by gcongr
    _ ≤ (k:ℝ)*r^2/Real.exp 4 := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) h₄
    _ = _ := by rw [Real.exp_neg,div_eq_mul_inv]; ring

variable {A : Matrix (S → S) (S → S) ℝ} {d : ℝ}

theorem via_access (ha : ∀ x y, 0 ≤ A x y)
    (hw : ∀ π : Perm S, Inside R π → 1 ≤ A π π)
    (hj : ∀ (π : Perm S) (x y : S), Inside R π → x ∈ R → y ∈ R → x ≠ y → r ≤ B x y →
      d ≤ A π (swap x y * π : Perm S))
    (hd : 0 ≤ d) (hu : d ≤ 1)
    (hy : y ∈ R) (hp : Inside R π) (h : Steps.Access R B r a x y) :
    d^(2*a) ≤ (A^(2*a)) π (swap x y * π : Perm S) := by
  induction h generalizing π with
  | stay hx n =>
    rw [swap_self,show Equiv.refl S = (1:Perm S) from rfl,one_mul]
    exact (pow_le_one₀ hd hu).trans (Steps.wait_le ha (hw π hp) _)
  | @step x y z n hx hn hr h ih =>
    by_cases e : x = y
    · subst y
      rw [swap_self,show Equiv.refl S = (1:Perm S) from rfl,one_mul]
      exact (pow_le_one₀ hd hu).trans (Steps.wait_le ha (hw π hp) _)
    have hp' : Inside R (swap x z * π : Perm S) := (inside_swap hx h.left).comp hp
    have h₁ : d ≤ (A^1) π (swap x z * π : Perm S) := by
      rw [pow_one]; exact hj π x z hp hx h.left hn hr
    by_cases f : z = y
    · subst z
      rw [show 2*(n+1) = 1+(2*n+1) by omega,pow_add,pow_one]
      exact concatenate ha h₁ ((pow_le_one₀ hd hu).trans
        (Steps.wait_le ha (hw _ hp') _)) (by positivity)
    have h₂ := ih hy hp'
    have hp'' : Inside R (swap z y * (swap x z * π) : Perm S) :=
      (inside_swap h.left hy).comp hp'
    have h₃ : d ≤ (A^1) (swap z y * (swap x z * π) : Perm S) (swap x y * π : Perm S) := by
      have he := hj _ x z hp'' hx h.left hn hr
      have hh : swap x z * (swap z y * (swap x z * π)) = swap x y * π := by
        rw [← mul_assoc,← mul_assoc,swap_comm x z,swap_comm z y,
          swap_mul_swap_mul_swap (Ne.symm f) (Ne.symm e)]
      rwa [pow_one,← hh]
    rw [show 2*(n+1) = 1+2*n+1 by omega,pow_add,pow_add d 1,pow_one]
    exact concatenate ha (concatenate ha h₁ h₂ (by positivity)) h₃ hd

end Mott.Wind.Exchange
