module

public import Mott.Pay

/-! # Exponential activity estimate for a prescribed layer support -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n : ℕ} [NeZero K]
  {h t w : ℝ} {B C : Matrix S S ℝ}

theorem support_saving (k : ℕ) (hw : 512 ≤ w) :
    Real.exp (-((k : ℝ) * (w / 16))) * (2 * Real.exp (w / 128)) ^ k ≤
      Real.exp (-(w / 32) * k) := by
  have he : 2 ≤ Real.exp (w / 128) := by linarith [Real.add_one_le_exp (w / 128)]
  calc
    _ ≤ Real.exp (-((k : ℝ) * (w / 16))) * (Real.exp (w / 128) * Real.exp (w / 128)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right he (by positivity)) _) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem strip_marked (hd : Dominated B C w) (ht : 0 ≤ t)
    (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) (hh : |h| ≤ 3 / 8)
    (hb : ∀ x y, 0 ≤ B x y) (hc : ∀ x y, 0 ≤ C x y) (hc₀ : ∀ x, C x x = 0)
    (hcs : ∀ x, ∑ y, C x y ≤ 1 / 256) (A : Finset S) :
    ∑ z : Tape S K n, (if active z = A then
        Real.exp (localPop A (input (z 0))) * (strip K n B h t).wt z else 0) ≤
      Real.exp (-(w / 32) * A.card) := by
  refine le_trans ?_ (support_saving A.card hw')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (refStrip_marked (K := K) A hc hcs ht hh hw hw') (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i ha
    subst A
    rw [mul_left_comm (Real.exp (-_))]
    exact mul_le_mul_of_nonneg_left (hd.strip_bound ht hw hh hb hc hc₀ z) (Real.exp_pos _).le
  · exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (refStrip_nonneg hc ht z))

omit [Fintype S] [DecidableEq S] in
theorem localPop_nonneg (A : Finset S) (u : S → ℕ) : 0 ≤ localPop A u :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem localPop_eq (A : Finset S) (u : S → ℕ) (hu : ∀ x, x ∉ A → u x = 1) :
    localPop A u + (Aᶜ.card : ℝ) = ∑ x, (u x : ℝ) := by
  have h : ∑ x ∈ Aᶜ, (u x : ℝ) = Aᶜ.card := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) fun x hx =>
      by rw [hu _ (mem_compl.mp hx), Nat.cast_one]]
    simp
  rw [localPop, ← h, sum_add_sum_compl]

theorem localPop_last {z : Tape S K n} (hz : Linked z) :
    localPop (active z) (arrive (z (Fin.last n))) = localPop (active z) (input (z 0)) := by
  apply add_right_cancel (b := ((active z)ᶜ.card : ℝ))
  rw [localPop_eq _ _ (fun x hx => ((not_active.mp hx).unit _).2),
    localPop_eq _ _ (fun x hx => ((not_active.mp hx).unit _).1)]
  have he (i : Fin (n+1)) : ∑ x, arrive (z i) x = ∑ x, input (z 0) x := by
    induction i using Fin.induction with
    | zero => exact conserve_draw _
    | succ i ih => rw [conserve_draw, ← hz i, ih]
  rw [← Nat.cast_sum, ← Nat.cast_sum, he]

theorem last_bound {z : Tape S K n} (hz : Linked z) (a : S) :
    (arrive (z (Fin.last n)) a : ℝ) ≤ Real.exp (localPop (active z) (input (z 0))) := by
  apply le_trans _ (Real.add_one_le_exp _)
  by_cases ha : a ∈ active z
  · rw [← localPop_last hz]
    exact le_add_of_le_of_nonneg (single_le_sum (f := fun x =>
      (arrive (z (Fin.last n)) x : ℝ)) (fun _ _ => Nat.cast_nonneg _) ha) zero_le_one
  · rw [((not_active.mp ha).unit _).2, Nat.cast_one]
    exact le_add_of_nonneg_left (localPop_nonneg _ _)

end Mott
