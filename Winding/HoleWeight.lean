module

public import Mott.MeshLaw
public import Mott.Rates

/-! # A positive trial function on the full canonical labelled space

A hop between two single sites creates a hole. Hops from a multiple site
or into an empty site are charged to the diagonal energy.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter Matrix
namespace Mott.Wind.Economy
open scoped Topology Matrix.Norms.Operator
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T : ℕ} {q r h t : ℝ}
  {u v : Occ S p} {a b : S}


def holes (u : Occ S p) := ∑ x, if number u x = 0 then 1 else 0

def trial (q : ℝ) (u : Occ S p) := q ^ holes u

omit [DecidableEq S] in
theorem trial_pos (hq : 0 < q) (u : Occ S p) : 0 < trial q u := pow_pos hq _

def factor (q : ℝ) (n m : ℕ) :=
  if n = 1 then (if m = 0 then 1 else q) else q⁻¹

theorem vacancies (hn : a ≠ b) (hm : Moves a b u v) :
    holes v + (if number u b = 0 then 1 else 0) =
      holes u + (if number u a = 1 then 1 else 0) := by
  have he (x : S) :
      (if number v x = 0 then 1 else 0) +
        (if b = x then (if number u b = 0 then 1 else 0) else 0) =
      (if number u x = 0 then 1 else 0) +
        (if a = x then (if number u a = 1 then 1 else 0) else 0) := by
    have hx := hm x
    by_cases h : a = x
    · subst x; simp only [ite_true,hn.symm,ite_false] at *
      split_ifs <;> omega
    by_cases k : b = x
    · subst x; simp only [ite_true,hn,ite_false] at *
      split_ifs <;> omega
    simp [h,k] at hx ⊢
    rw [hx]
  simpa only [holes,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] using
    sum_congr (s₁ := univ) rfl (fun x _ => he x)

theorem trial_step (hq : 0 < q) (hs : q ≤ 1) (hn : a ≠ b) (hm : Moves a b u v) :
    trial q v ≤ factor q (number u a) (number u b) * trial q u := by
  have he := vacancies hn hm
  unfold factor trial
  split
  next ha =>
    split
    next hb => rw [show holes v = holes u by split_ifs at he; omega,one_mul]
    next hb => rw [show holes v = holes u+1 by split_ifs at he; omega,pow_succ']
  rw [← div_eq_inv_mul,le_div_iff₀ hq,← pow_succ]
  exact pow_le_pow_of_le_one hq.le hs (by split_ifs at he <;> omega)

theorem atom_pos (n : ℕ) : 0 ≤ atom 0 n := by unfold atom; simp; positivity

theorem factor_bound (hq : 0 < q) (n m : ℕ) :
    n * factor q n m ≤ n*q + 2*atom 0 m + 4*atom 0 n / q := by
  have h₀ := atom_pos m
  by_cases h : n = 1
  · subst n; simp only [factor,ite_true,Nat.cast_one,one_mul,atom_one,mul_zero,zero_div,add_zero]
    split
    next hm => subst m; norm_num [atom]; linarith
    linarith
  have he : (n:ℝ) ≤ 4 * atom 0 n := by
    rcases n with _|_|n
    · norm_num [atom]
    · contradiction
    unfold atom; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [factor,ite_eq_right h,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right he hq.le).trans (le_add_of_nonneg_left (by positivity))

theorem move_trial (hq : 0 < q) (hs : q ≤ 1) (hn : a ≠ b) (x : Config S p) :
    ∑ y, move p a b x y * trial q (occupation y) ≤
      (number (occupation x) a*q + 2*atom 0 (number (occupation x) b) +
        4*atom 0 (number (occupation x) a) / q) * trial q (occupation x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_bound hq _ _) (trial_pos hq _).le)
  rw [move_apply_sum,number_eq_sum x a]
  rw [Nat.cast_sum,mul_assoc,sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases h : x i = a
  · have hm := moves_update x i b
    rw [h] at hm
    rw [ite_eq_left h,ite_eq_left h,Nat.cast_one,one_mul,← number_eq_sum]
    exact trial_step hq hs hn hm
  simp [h]

theorem cubic_moves (hL : 2 ≤ L) (hq : 0 < q) (hs : q ≤ 1) (x : Named L) :
    ∑ e : Edge L, ∑ y, move (L^3) (src e) (dst e) x y * trial q (occupation y) ≤
      (6*((L^3:ℕ):ℝ)*q + 12*potential (occupation x) + 24*potential (occupation x)/q) *
        trial q (occupation x) := by
  refine le_trans (sum_le_sum fun e _ => move_trial hq hs (edge_ne hL e) x) ?_
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,← sum_div,← mul_sum,← mul_sum,← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (trial_pos hq _).le
  let u := occupation x
  have hs₀ := (src_six L).sum_bound (fun y => (number u y : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hs₁ := (src_six L).sum_bound (fun y => atom 0 (number u y)) (fun _ => atom_pos _)
  have hs₂ := (dst_six L).sum_bound (fun y => atom 0 (number u y)) (fun _ => atom_pos _)
  rw [← Nat.cast_sum,← Nat.cast_sum,number_sum,Nat.cast_sum] at hs₀
  have hv : ∑ x, atom 0 (number u x) = potential u := diagonalEnergy_unit_filling 0 u
  rw [hv] at hs₁ hs₂
  unfold u at hs₀ hs₁ hs₂
  apply add_le_add
  · exact add_le_add (mul_le_mul_of_nonneg_right hs₀ hq.le) (by linarith only [hs₂])
  exact div_le_div_of_nonneg_right (by linarith only [hs₁]) hq.le

end Mott.Wind.Economy
