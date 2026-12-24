module

public import Winding.Lift

/-! # Absolute moments on the disjoint union of finite history spaces -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {L n : ℕ} {r B : ℝ}

theorem one_crossing (e : Event L) (i : Axis) :
    (∑ j : Particle L, |(part (fun a => crossing a i) j e : ℝ)|) ≤
      if e.isSome then 1 else 0 := by
  cases e with
  | none => simp [part]
  | some p =>
    rw [sum_eq_single p.2]
    · simp only [part, Option.elim_some, Option.isSome_some, ↓reduceIte, crossing, across, step]
      split_ifs <;> norm_num
    · intro j _ hj
      simp [part, hj]
    · simp

theorem total_variation (σ : Wiring (L ^ 3)) (w : Word L n) (i : Axis) :
    (∑ C ∈ cycles σ, |(turn w i C : ℝ)|) ≤ hops w := by
  calc
    _ ≤ ∑ C ∈ cycles σ, ∑ j ∈ C, |(seamHops w i j : ℝ)| := by
      refine sum_le_sum fun C _ => ?_
      rw [turn, Int.cast_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Particle L, ∑ k, |(part (fun a => crossing a i) j (w k) : ℝ)| := by
      rw [sum_cycles]
      refine sum_le_sum fun j _ => ?_
      rw [seamHops, Int.cast_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm, hops, Nat.cast_sum]
      refine sum_le_sum fun k _ => ?_
      simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using one_crossing (w k) i

def crossAbs (i : Axis) (h : History L n) : ℝ :=
  ∑ C ∈ cycles h.1, ∑ D ∈ (cycles h.1).erase C,
    |(turn h.2.2 i C : ℝ) * turn h.2.2 i D|

theorem self_nn (i : Axis) (h : History L n) : 0 ≤ selfTerm i h :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cross_bound (i : Axis) (h : History L n) : |crossTerm i h| ≤ crossAbs i h :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

theorem joint_bound (i : Axis) (h : History L n) :
    selfTerm i h + crossAbs i h ≤ (hops h.2.2 : ℝ) ^ 2 := by
  have e := quad_split (cycles h.1) (fun C => |(turn h.2.2 i C : ℝ)|)
  simp only [sq_abs, ← abs_mul] at e
  exact e.le.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (total_variation h.1 h.2.2 i) 2)

theorem pointwise (i : Axis) (h : History L n) :
    |selfTerm i h| ≤ 4 ^ n ∧ crossAbs i h ≤ 4 ^ n := by
  have hq := (joint_bound i h).trans <| (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le (α := ℝ) |>.mpr (hops_le h.2.2)) 2).trans (index_four n).2
  rw [abs_of_nonneg (self_nn i h)]
  exact ⟨(le_add_of_nonneg_right ((abs_nonneg _).trans (cross_bound i h))).trans hq,
    (le_add_of_nonneg_left (self_nn i h)).trans hq⟩

theorem generating_sum (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun z : Sample L => density r B z * t ^ z.1)
      (Real.exp (offset L (t * B) - offset L B) * Z L r (t * B) / Z L r B) := by
  have hs : Summable (fun z : Sample L => density r B z * t ^ z.1) := by
    apply (summable_sigma_of_nonneg (fun z : Sample L =>
      mul_nonneg (mass_nonneg hr hb z.2) (pow_nonneg ht z.1))).2
    exact ⟨fun _ => (hasSum_fintype _).summable, by
      simpa only [tsum_fintype] using (event_generating L r B t).summable⟩
  exact (event_generating L r B t).sigma_of_hasSum (fun _ => hasSum_fintype _) hs

theorem probability (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) :
    HasSum (density (L := L) r B) 1 := by
  simpa only [one_pow, mul_one, one_mul, sub_self, Real.exp_zero,
    div_self (Z_pos L hr hb).ne'] using generating_sum L hr hb 1 zero_le_one

theorem integrable_of_bound (hr : 0 ≤ r) (hb : 0 ≤ B)
    (f : ∀ {n}, History L n → ℝ) (hf : ∀ n (h : History L n), |f h| ≤ 4 ^ n) :
    Integrable r B f := by
  refine Summable.of_norm_bounded (generating_sum L hr hb 4 (by norm_num)).summable ?_
  intro z
  rw [Real.norm_eq_abs, abs_mul, density, abs_of_nonneg (mass_nonneg hr hb z.2)]
  exact mul_le_mul_of_nonneg_left (hf z.1 z.2) (mass_nonneg hr hb z.2)

theorem integrable_self (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) :
    Integrable (L := L) r B (selfTerm i) :=
  integrable_of_bound hr hb _ fun _ h => (pointwise i h).1

theorem integrable_cross (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) :
    Integrable (L := L) r B (crossTerm i) :=
  integrable_of_bound hr hb _ fun _ h => (cross_bound i h).trans (pointwise i h).2

theorem integrable_abs_pairs (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) :
    Integrable (L := L) r B (crossAbs i) :=
  integrable_of_bound hr hb _ fun _ h => by
    rw [abs_of_nonneg ((abs_nonneg _).trans (cross_bound i h))]
    exact (pointwise i h).2

variable {f : ∀ {n}, History L n → ℝ}

theorem Integrable.blocks (hs : Integrable r B f) : Summable (block r B f) := by
  unfold Integrable at hs
  simpa only [tsum_fintype, density, block] using! hs.sigma

theorem Integrable.expectation (hs : Integrable r B f) :
    HasSum (fun z : Sample L => density r B z * f z.2) (∑' n, block r B f n) := by
  unfold Integrable at hs
  simpa only [hs.tsum_sigma, tsum_fintype, block] using! hs.hasSum

theorem I_nonneg (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) : 0 ≤ I L r B i :=
  tsum_nonneg fun _ => sum_nonneg fun h _ => mul_nonneg (mass_nonneg hr hb _) (self_nn i h)

theorem split (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) :
    I L r B i + J L r B i = W₂ L r B i := by
  unfold I J W₂
  rw [← Summable.tsum_add (integrable_self L hr hb i).blocks
    (integrable_cross L hr hb i).blocks]
  refine tsum_congr fun n => ?_
  rw [block, block, ← sum_add_distrib]
  exact sum_congr rfl fun h _ => by rw [← mul_add, square_split]

end Mott.Wind
