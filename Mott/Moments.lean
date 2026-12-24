module

public import Mott.Character

/-! # Absolute convergence of the common characteristic function and two derivatives -/

@[expose] public section
noncomputable section
open Classical Finset

namespace Mott

variable {L n : ℕ} {r β : ℝ}

theorem rate_scale (t r β : ℝ) (x : Named L) (e : Event L) :
    rate r (t * β) x e = t * rate r β x e := by
  cases e with
  | none => simp [rate, stay, offset]; ring
  | some p => simp [rate, mul_ite, mul_assoc]

theorem weight_scale (t r β : ℝ) (x : Named L) (w : Word L n) :
    weight r (t * β) x w = t ^ n * weight r β x w := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨e, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    rw [Fin.consEquiv_apply, weight_cons, weight_cons, rate_scale, ih, pow_succ]
    ring

theorem raw_scale (t r β : ℝ) (h : History L n) :
    raw r (t * β) h = t ^ n * raw r β h := by
  unfold raw
  rw [weight_scale]
  split <;> ring

theorem raw_total (L : ℕ) (r β : ℝ) :
    HasSum (fun n => ∑ h : History L n, raw r β h)
      (Real.exp (offset L β) * (Nat.factorial (L ^ 3) * Z L r β)) := by
  have hn : (Nat.factorial (L ^ 3) : ℝ) ≠ 0 := by positivity
  rw [← partition_trace, mul_div_cancel₀ _ hn, mul_sum]
  simp only [History, Fintype.sum_prod_type]
  exact hasSum_sum fun σ _ => raw_marginal L r β σ

/-- The generating function of the number of uniformization events. -/
theorem event_generating (L : ℕ) (r β t : ℝ) :
    HasSum (fun n => ∑ h : History L n, mass r β h * t ^ n)
      (Real.exp (offset L (t * β) - offset L β) * Z L r (t * β) / Z L r β) := by
  have hn : (Nat.factorial (L ^ 3) : ℝ) ≠ 0 := by positivity
  have h := ((raw_total L r (t * β)).mul_left (Real.exp (-offset L β))).div_const
    ((Nat.factorial (L ^ 3) : ℝ) * Z L r β)
  rw [← mul_assoc, ← Real.exp_add, neg_add_eq_sub, mul_left_comm (Real.exp _),
    mul_div_mul_left _ _ hn] at h
  refine h.congr_fun fun n => ?_
  rw [mul_sum, sum_div]
  exact sum_congr rfl fun x _ => by rw [mass, raw_scale]; ring

theorem winding_abs (hL : 0 < L) (h : History L n) (hh : mass r β h ≠ 0) (i : Axis) :
    |(winding h.2.2 i : ℝ)| ≤ n := by
  have hb := (winding_bound h hh i).trans (hops_le _)
  have hn := (Nat.le_mul_of_pos_left _ hL).trans hb
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hn

theorem index_four (n : ℕ) : (n : ℝ) ≤ 4 ^ n ∧ (n : ℝ) ^ 2 ≤ 4 ^ n := by
  have h := Nat.two_mul_sq_add_one_le_two_pow_two_mul n
  rw [pow_mul] at h
  have hh : (2 : ℝ) * n ^ 2 + 1 ≤ 4 ^ n := by exact_mod_cast h
  constructor <;> nlinarith [sq_nonneg ((n : ℝ) - 1)]

def majorant (L : ℕ) (r β : ℝ) (n : ℕ) : ℝ := ∑ h : History L n, mass r β h * 4 ^ n

theorem majorant_summable (L : ℕ) (r β : ℝ) : Summable (majorant L r β) :=
  (event_generating L r β 4).summable

theorem weighted_bound (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β)
    (i : Axis) (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ max |x| (x ^ 2)) (n : ℕ) :
    ‖∑ h : History L n, mass r β h * f (winding h.2.2 i)‖ ≤ majorant L r β n := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mass_nonneg hr hb _)]
  by_cases hh : mass r β h = 0
  · simp [hh]
  refine mul_le_mul_of_nonneg_left ((hf _).trans (max_le ?_ ?_)) (mass_nonneg hr hb _)
  · exact (winding_abs hL h hh i).trans (index_four n).1
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (winding_abs hL h hh i) 2).trans (index_four n).2

/-- Second moment of the total integer winding. -/
def W₂ (L : ℕ) (r β : ℝ) (i : Axis) : ℝ :=
  ∑' n, ∑ h : History L n, mass r β h * (winding h.2.2 i : ℝ) ^ 2

theorem W₂_summable (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) :
    Summable fun n => ∑ h : History L n, mass r β h * (winding h.2.2 i : ℝ) ^ 2 :=
  Summable.of_norm_bounded (majorant_summable L r β)
    (weighted_bound hL hr hb i (fun x => x ^ 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact le_max_right _ _)

theorem W₂_nonneg (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) :
    0 ≤ W₂ L r β i :=
  tsum_nonneg fun _ => sum_nonneg fun _ _ => mul_nonneg (mass_nonneg hr hb _) (sq_nonneg _)

end Mott
