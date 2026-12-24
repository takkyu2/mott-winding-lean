module

public import Mott.BalanceRule
public import Mott.Words

/-! # Choice of a threshold with small tagged boundary mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {p t r : ℕ} {f g : Wiring p} {i j a b : Fin p}


def boundaryMass (t : ℕ) (f : Wiring p) := ∑ i, flag (Border t f i)

theorem border_once (a : ℕ) (f : Wiring p) (i : Fin p) (k : ℕ) :
    ∑ j ∈ range k, flag (Border (a*2^j) f i) ≤ 1 := by
  let U := (range k).filter fun j => Border (a*2^j) f i
  have ho (j l : ℕ) (hj : j ∈ U) (hl : l ∈ U) (h : j < l) : False := by
    have he : 2*(a*2^j) ≤ a*2^l := by
      rw [← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
    exact (mem_filter.mp hl).2.2.not_ge
      ((Nat.mul_le_mul_left 2 (mem_filter.mp hj).2.1).trans he)
  have hh : U.card ≤ 1 := by
    refine card_le_one.mpr fun j hj l hl => ?_
    exact le_antisymm (le_of_not_gt (ho l j hl hj)) (le_of_not_gt (ho j l hj hl))
  have hs : (∑ j ∈ range k, flag (Border (a*2^j) f i)) = (U.card:ℝ) := by
    unfold U
    rw [← sum_boole]
    exact sum_congr rfl fun j _ => by by_cases h : Border (a*2^j) f i <;> simp [flag,h]
  rw [hs]; exact_mod_cast hh

theorem boundary_sum (a : ℕ) (f : Wiring p) (k : ℕ) :
    ∑ j ∈ range k, boundaryMass (a*2^j) f ≤ p := by
  unfold boundaryMass
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) fun i _ => border_once a f i k

theorem threshold (P : Weighted Ω) (hP : P.total = 1) (σ : Ω → Wiring p)
    {D : ℕ} (hk : 0 < k) (hp : 2^(k+D) ≤ p) :
    ∃ t : ℕ, 0 < t ∧ t*2^D ≤ p ∧ p ≤ t*2^(k+D+1) ∧
      k*P.eval (fun u => boundaryMass t (σ u)) ≤ p := by
  let a := p / 2^(k+D)
  have ha : 0 < a := Nat.div_pos hp (by positivity)
  let q := fun j => P.eval fun u => boundaryMass (a*2^j) (σ u)
  have hm : ∑ j ∈ range k, q j ≤ (p:ℝ) := by
    unfold q
    rw [← P.eval_sum]
    exact P.eval_upper hP fun u _ => boundary_sum _ _ _
  obtain ⟨j,hj,he⟩ := exists_min_image _ q (nonempty_range_iff.mpr hk.ne')
  refine ⟨a*2^j,by positivity,?_,?_,?_⟩
  · rw [mul_assoc,← pow_add]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (mem_range.mp hj).le D))) (Nat.div_mul_le_self _ _)
  · have hh : p < (a+1)*2^(k+D) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_right_comm]
    exact hh.le.trans (Nat.mul_le_mul_right _ (by
      have := Nat.le_mul_of_pos_right a (by positivity : 0 < 2^j); omega))
  simpa only [sum_const,card_range,nsmul_eq_mul,q] using (sum_le_sum he).trans hm

end Mott
