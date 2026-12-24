module

public import Mott.Transfer

/-! # Counting distant weights that can change under a single operation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι Γ : Type} {P : Weighted Ω} {x : Ω → Γ} {f : ι → Γ → Γ}
  {a b : ι → Ω → ℝ} {W : ι → Γ → ℝ} {i j : ι} {H K : ℝ}

variable [Fintype ι] {r : ℕ}


structure Sway (f : ι → Γ → Γ) (W : ι → Γ → ℝ) (K : ℝ) (r : ℕ) : Prop where
  positive : 0 ≤ K
  bound : ∀ i z, |W i z| ≤ K
  change : ∀ i z, ∑ j, flag (W j (f i z) ≠ W j z) ≤ (r:ℝ)

theorem constant_sway (f : ι → Γ → Γ) : Sway f (fun _ _ => 1) 1 0 :=
  ⟨zero_le_one,fun _ _ => le_of_eq (abs_of_pos one_pos),fun _ _ => by simp [flag]⟩

namespace Operations

def cost (H K : ℝ) (r : ℕ) := ((H+1)*K)^2 + (2*K)^2*r

variable (h : Operations P x f a b H) (hw : Sway f W K r)

include h hw

theorem signal_le (i : ι) (u : Ω) :
    |signal x f a b W i u| ≤ (H+1)*K := by
  unfold signal
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  have hn := (abs_nonneg _).trans (h.after i u)
  exact add_le_add (mul_le_mul (h.after _ _) (hw.bound _ _) (abs_nonneg _) hn)
    (mul_le_mul (h.before _ _) (hw.bound _ _) (abs_nonneg _) zero_le_one)

theorem signal_cross (hne : i ≠ j) :
    P.eval (fun u => signal x f a b W i u * signal x f a b W j u) ≤
      (2*K)^2 * P.event (fun u => W j (f i (x u)) ≠ W j (x u)) := by
  rw [h.cross hne W,Weighted.event_flag,← P.eval_mul]
  refine P.eval_mono fun u _ => ?_
  by_cases he : W j (f i (x u)) = W j (x u)
  · rw [flag_zero (not_not.mpr he),he,sub_self]; simp
  rw [flag_one he,mul_one]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,sq]
  have hx : |a i u| * |a j u| ≤ 1 := by
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.before i u)).trans (h.before j u)
  refine (mul_le_of_le_one_left (by positivity) hx).trans (mul_le_mul ?_ ?_
    (abs_nonneg _) (mul_nonneg zero_le_two hw.positive))
  · exact (abs_sub _ _).trans ((add_le_add (hw.bound _ _) (hw.bound _ _)).trans_eq
      (two_mul _).symm)
  exact (abs_sub _ _).trans ((add_le_add (hw.bound _ _) (hw.bound _ _)).trans_eq
    (two_mul _).symm)

theorem row (hp : P.total = 1) (i : ι) :
    (∑ j, P.eval (fun u => signal x f a b W i u * signal x f a b W j u)) ≤ cost H K r := by
  rw [← add_sum_erase _ _ (mem_univ i),cost]
  refine add_le_add (P.eval_upper hp fun u _ => ?_) ?_
  · rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.signal_le hw i u) 2
  refine (sum_le_sum (fun j hj => h.signal_cross hw (mem_erase.mp hj).1.symm)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    (fun _ _ _ => P.event_nonneg _)) ?_
  simp only [Weighted.event_flag,← Weighted.eval_sum]
  exact P.eval_upper hp fun u _ => hw.change i (x u)

theorem variance (hp : P.total = 1) :
    P.eval (fun u => (∑ i, signal x f a b W i u)^2) ≤ (Fintype.card ι:ℝ) * cost H K r := by
  simp only [sq,sum_mul_sum,P.eval_sum]
  simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (s := univ)
    fun i _ => h.row hw hp i

end Operations
end Mott
