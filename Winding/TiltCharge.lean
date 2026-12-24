module

public import Winding.TrialCap

/-! # Charge and hop exponential moment using a similarity weight constant on label orbits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter Matrix
namespace Mott.Wind.Economy
open scoped Topology Matrix.Norms.Operator
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T : ℕ} {q r h t : ℝ}
  {u v : Occ S p} {a b : S}

variable {A : LabelKernel S p} {f : Occ S p → ℝ} {c : ℝ}

theorem weighted_rows (h : ∀ x y, 0 ≤ A x y) (hc : 0 ≤ c)
    (hw : ∀ x, ∑ y, A x y * f (occupation y) ≤ c * f (occupation x))
    (n : ℕ) (x : Config S p) :
    ∑ y, (A^n) x y * f (occupation y) ≤ c^n * f (occupation x) := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply,ite_mul]
  | succ n ih =>
    simp only [pow_succ',Matrix.mul_apply,sum_mul,mul_assoc]
    rw [sum_comm]
    calc
      _ ≤ ∑ z, A x z * (c^n * f (occupation z)) := by
        refine sum_le_sum fun z _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ih z) (h x z)
      _ = c^n * ∑ z, A x z * f (occupation z) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hw x) (pow_nonneg hc _)).trans_eq (by ring)

omit [DecidableEq S] in
theorem state_space_bound (hp : p = Fintype.card S) :
    (Fintype.card (Occ S p):ℝ) ≤ Real.exp (2*p) := by
  have hu := occ_card_geom S p
  rw [← hp,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hu
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hh₂ := pow_le_pow_left₀ zero_le_two h₂ p
  refine hu.trans ((mul_le_mul hh₂ hh₂ (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1; ring

theorem weighted_trace (ha : Anonymous A) (h : ∀ x y, 0 ≤ A x y) (hc : 0 ≤ c)
    (hf : ∀ u, 0 < f u)
    (hw : ∀ x, ∑ y, A x y * f (occupation y) ≤ c * f (occupation x))
    (hp : p = Fintype.card S) (n : ℕ) :
    symTrace (A^n) ≤ Real.exp (2*p) * c^n := by
  have hh := entries_pow_nonneg h n
  rw [symTrace_slot (ha.pow _)]
  refine le_trans (sum_le_sum (g := fun _ => c^n) fun u _ => ?_) ?_
  · rw [wire_sum]
    apply le_of_mul_le_mul_right _ (hf u)
    rw [sum_mul]
    have he := weighted_rows h hc hw n (place u)
    rw [occupation_place] at he
    refine le_trans ?_ he
    change ∑ y ∈ labels u, (A^n) (place u) y * f u ≤
      ∑ y, (A^n) (place u) y * f (occupation y)
    refine le_trans (sum_congr rfl (g := fun y => (A^n) (place u) y * f (occupation y))
      fun y hy => by rw [mem_labels.mp hy]).le ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (hh _ _) (hf _).le
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (state_space_bound hp) (pow_nonneg hc _)

def toll (L : ℕ) (t : ℝ) : LabelKernel (Site L) (L^3) :=
  Matrix.of fun x y => displaced (L^3) (Site L) x y + t/2 * potential (occupation x)

theorem toll_anon (L : ℕ) (t : ℝ) : Anonymous (toll L t) := by
  intro x y σ
  rw [toll,of_apply,of_apply,occupation_comp,displaced_anon _ _]

theorem scaled_rate (L : ℕ) (r t : ℝ) (x y : Site L) :
    t * (Real.exp 1 • cubicRates L r) x y = t/2 * cubicRates L (speed r) x y := by
  simp only [cubicRates,traffic,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,single_apply,mul_sum]
  exact sum_congr rfl fun e _ => by unfold speed; split <;> ring

theorem toll_step (hp : ∀ x, cubicRates L r x x = 0) (x y : Named L) :
    slice (L^3) h (cubicRates L r) t x y * Real.exp (toll L t x y) =
      slice (L^3) 0 (cubicRates L (speed r)) (t/2) x y := by
  rw [toll,of_apply,Real.exp_add,← mul_assoc,displaced_exp _ _ _ hp,slice_apply,slice_apply,
    diagonalEnergy_unit_filling,diagonalEnergy_unit_filling,mul_right_comm,← Real.exp_add,
    show -t*potential (occupation x)+t/2*potential (occupation x) =
      -(t/2)*potential (occupation x) by ring]
  simp only [parallelStep,of_apply,scaled_rate]

theorem tilted_trace (ht : 0 ≤ t) (hr : 0 < r) (hs : Light L r t) (J : ℕ) :
    symTrace (slice (L^3) 0 (cubicRates L (speed r)) (t/2) ^ J) ≤
      Real.exp (2*((L^3 : ℕ):ℝ)+J*(t*driftCap L r/2)) := by
  rw [Real.exp_add,Real.exp_nat_mul]
  exact weighted_trace (slice_anonymous _ _ _ _)
    (slice_nonneg _ (traffic_nonneg (fun _ => by unfold speed; positivity)) (by positivity))
    (Real.exp_pos _).le (trial_pos (by positivity : 0 < 512*r)) hs (site_card L).symm _

end Mott.Wind.Economy
