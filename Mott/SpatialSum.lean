module

public import Mott.ChargeDecay

/-! # Uniform row and column bounds on a three-dimensional torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open Filter
variable {r β C c q B : ℝ}

theorem two_arcs [NeZero L] (x y : Fin L) :
    ringSep x y = (x-y).val ∨ ringSep x y = (y-x).val := by
  unfold ringSep Nat.dist
  rcases le_or_gt y x with he | he
  · by_cases h : x = y
    · subst x; simp
    rw [← neg_sub x y,Fin.val_neg',Fin.sub_val_of_le he,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← neg_sub y x,Fin.val_neg',Fin.sub_val_of_le he.le,Nat.mod_eq_of_lt (by omega)]
  omega

theorem finite_geometric (L : ℕ) (hq : 0 ≤ q) (hl : q < 1) :
    ∑ i : Fin L, q^i.val ≤ 1/(1-q) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => q^j),geom_sum_eq hl.ne]
  rw [← neg_div_neg_eq,neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)

theorem circle_geometric [NeZero L] (hq : 0 ≤ q) (hl : q < 1) (x : Fin L) :
    ∑ y, q^ringSep x y ≤ 2/(1-q) := by
  have ht (e : Fin L ≃ Fin L) : ∑ y, q^(e y).val ≤ 1/(1-q) :=
    (e.sum_comp (fun i => q^i.val)).trans_le (finite_geometric L hq hl)
  rw [show (2:ℝ) = 1+1 by norm_num,add_div]
  refine le_trans ?_ (add_le_add (ht (Equiv.subLeft x)) (ht (Equiv.subRight x)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  change q^ringSep x y ≤ q^(x-y).val + q^(y-x).val
  rcases two_arcs x y with he | he <;> rw [he]
  · exact le_add_of_nonneg_right (by positivity)
  exact le_add_of_nonneg_left (by positivity)

theorem spatial_sum [NeZero L] (hc : 0 < c) (x : Site L) :
    ∑ y, Real.exp (-c*(separation x y:ℝ)) ≤ (2/(1-Real.exp (-c)))^3 := by
  let q := Real.exp (-c)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hl : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let a := fun (i : Axis) (j : Fin L) => q^ringSep (x i) j
  have he (y : Site L) : Real.exp (-c*(separation x y:ℝ)) = ∏ i, a i (y i) := by
    rw [mul_comm,Real.exp_nat_mul]
    change q^(∑ i, ringSep (x i) (y i)) = _
    rw [Finset.prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : Axis => Fin L) a]
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => pow_nonneg hq _)
    (fun i _ => circle_geometric hq hl (x i))) ?_
  simp [q,Axis,div_pow]

end Mott
