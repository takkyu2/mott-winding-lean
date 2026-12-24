module

public import Mott.RefTape

/-! # All initial profiles on a restricted strip with an exponential particle mark -/

@[expose] public section
noncomputable section

open Classical Finset Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {h t w : ℝ}

def localPop (A : Finset S) (u : S → ℕ) : ℝ := ∑ a ∈ A, (u a : ℝ)

def seed (A : Finset S) (w : ℝ) (a : S) (j : ℕ) : ℝ :=
  if a ∈ A then Real.exp (w / 128) * ((1:ℝ) / 2)^j else if j = 1 then 1 else 0

omit [Fintype S] in
theorem seed_nonneg (A : Finset S) (w : ℝ) (a : S) (j : ℕ) : 0 ≤ seed A w a j := by
  unfold seed; split_ifs <;> positivity

theorem seed_sum (A : Finset S) (w : ℝ) :
    ∑ u : S → Fin (K+1), ∏ a, seed A w a (u a).val ≤
      (2 * Real.exp (w / 128)) ^ A.card := by
  rw [← Fintype.prod_sum (fun a (i : Fin (K+1)) => seed A w a i.val)]
  calc
    _ ≤ ∏ a, (if a ∈ A then 2 * Real.exp (w / 128) else 1) := by
      apply prod_le_prod₀ (fun a _ => sum_nonneg fun _ _ => seed_nonneg _ _ _ _)
      intro a _
      by_cases ha : a ∈ A
      · simp only [seed, ha, ite_true, ← mul_sum]
        rw [mul_comm _ (Real.exp _)]
        exact mul_le_mul_of_nonneg_left (half_sum_le _) (Real.exp_pos _).le
      · let l : Fin (K+1) := ⟨1, Nat.succ_lt_succ (NeZero.pos K)⟩
        have he (i : Fin (K+1)) : i.val = 1 ↔ i = l := ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩
        simp [seed, ha, he]
    _ = _ := by rw [← prod_filter]; simp

theorem profile_control (A : Finset S) (u : S → ℕ) (hu : ∀ a, a ∉ A → u a = 1)
    (hw : 512 ≤ w) :
    Real.exp (localPop A u) * allowance A w u ≤ ∏ a, seed A w a (u a) := by
  have h₁ : localPop A u = ∑ a, if a ∈ A then (u a : ℝ) else 0 := by
    rw [← sum_filter]; simp [localPop]
  rw [h₁, Real.exp_sum, allowance_local, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro a _
  by_cases ha : a ∈ A
  · simp only [seed, ha, ite_true, one_add_one_eq_two]
    have he : Real.exp (-1) ≤ (1:ℝ) / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp 1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.exp_pos _).le he (u a)) (Real.exp_pos _).le)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [Nat.cast_nonneg (α := ℝ) (u a)]
  · simp [seed, ha, hu a ha]

theorem outside_input {A : Finset S} {z : Tape S K n}
    (hz : (refStrip K n A B h t).wt z ≠ 0) (a : S) (ha : a ∉ A) :
    input (z 0) a = 1 := by
  have hw : ∀ i, (refMicro K A B h t).wt (z i) ≠ 0 := by
    simp only [refStrip, Record.block] at hz
    split at hz
    · exact fun i => prod_ne_zero_iff.mp hz i (mem_univ i)
    · contradiction
  have hr : refSite A B h t a (z 0 a) ≠ 0 := prod_ne_zero_iff.mp (hw 0) a (mem_univ a)
  have he : z 0 a = idle a := by
    by_contra he; exact hr (by simp [refSite,ha,he])
  exact (idle_iff _ _).mp he |>.1

theorem refStrip_marked (A : Finset S) (hp : ∀ x y, 0 ≤ B x y) (hb : ∀ x, ∑ y, B x y ≤ 1 / 256)
    (ht : 0 ≤ t) (hh : |h| ≤ 3 / 8) (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) :
    (∑ z : Tape S K n, Real.exp (localPop A (input (z 0))) * (refStrip K n A B h t).wt z) ≤
      (2 * Real.exp (w / 128)) ^ A.card := by
  let P := fun z : Tape S K n => fun x => (z 0 x).1
  let W := fun z => Real.exp (localPop A (input (z 0))) * (refStrip K n A B h t).wt z
  have hf : ∑ z, W z = ∑ u : S → Fin (K+1), ∑ z, if P z = u then W z else 0 := by
    rw [sum_comm]; simp
  rw [hf]
  refine le_trans (sum_le_sum fun u _ => ?_) (seed_sum (K := K) A w)
  let v := fun a => (u a).val
  have e (z : Tape S K n) : P z = u ↔ input (z 0) = v := by
    simp only [funext_iff, P, Fin.ext_iff, input, v]
  by_cases hv : ∀ a, a ∉ A → v a = 1
  · refine le_trans ?_ (profile_control A v hv hw')
    rw [hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (refStrip_sum (n := n) (K := K) A hp hb ht hh v)
      (Real.exp_pos _).le)
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    simp only [e]
    split
    · rename_i he; simp only [W, he, le_refl]
    · simp
  · refine le_trans (b := (0:ℝ)) ?_ (prod_nonneg fun a _ => seed_nonneg _ _ _ _)
    refine sum_nonpos fun z _ => ?_
    simp only [e]
    split
    · rename_i he
      have hx : (refStrip K n A B h t).wt z = 0 := by
        by_contra hne; exact hv (he ▸ outside_input hne)
      simp [W, hx]
    · exact le_rfl

end Mott
