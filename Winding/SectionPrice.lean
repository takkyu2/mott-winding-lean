module

public import Winding.Oscillation

/-! # Unscaled currents of bounded congestion and bounded total variation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}

variable {V M C : ℝ} {b : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
theorem carry_rate (v : Finset α → ℝ) (hv : ∀ T, |v T| ≤ 1) (A : Finset α) (j : ι) :
    |carry R v A j| ≤ |R A j| := by
  rw [carry,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hv _)

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
theorem square_budget (hb : ∀ A j, |R A j| ≤ b j) (hc : ∀ j, b j ≤ C) :
    Budget R (fun j => C * b j) := by
  intro A j
  have h : 0 ≤ C := (abs_nonneg (R A j)).trans ((hb A j).trans (hc j))
  rw [← sq_abs,sq]
  exact mul_le_mul ((hb A j).trans (hc j)) (hb A j) (abs_nonneg _) h

theorem square_addition (hc : 0 ≤ C) (hb : ∀ A j, |R A j| ≤ C) (hv : Changes R V) :
    Addition D R (2*C*V) := by
  intro f A ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv f A ha) (by positivity : 0 ≤ 2*C))
  rw [mul_sum]
  refine sum_le_sum fun B _ => ?_
  rw [oscillation,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (gates D A))
    (fun _ _ _ => mul_nonneg (by positivity : 0 ≤ 2*C) (abs_nonneg _)))
  refine sum_le_sum fun j _ => ?_
  simp only [changeAt,Pi.sub_apply]
  rw [← sq_abs,sq,two_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))) (abs_nonneg _)

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
theorem carry_distant (hδ : 0 < δ) (ρ : α → ℝ) : Distant (carry R (withMass δ ρ)) ρ δ := by
  intro A ha
  funext j
  rw [carry,withMass,ramp_zero (by positivity) ha,zero_mul,Pi.zero_apply]

theorem expense_le (hδ : 0 < δ) {K I J : ℝ} (h : I ≤ J) :
    expense δ K I ≤ expense δ K J :=
  add_le_add (mul_le_mul_of_nonneg_left h (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add_right h _)
      (mul_nonneg (by norm_num) (zero_le_one.trans (slope_one hδ))))

def price (δ C V M : ℝ) := expense δ (2*C*(V + 1/(3*δ)*M)) (C*M)

theorem price_pos (hδ : 0 < δ) (hc : 0 < C) (hv : 0 ≤ V) (hm : 0 < M) :
    0 < price δ C V M := by
  have hs : 0 < slope δ := zero_lt_one.trans_le (slope_one hδ)
  unfold price expense
  positivity

theorem price_mul (δ C V M n : ℝ) : price δ C (V*n) (M*n) = price δ C V M * n := by
  unfold price expense
  ring

variable {p : ℕ} [NeZero p] (u : Fin p ↪ α) (d : α → ℝ) (z : ℝ)

theorem section_moment (hD : D.Built) (hc : 0 ≤ C) (hv : 0 ≤ V) (hm : 0 ≤ M)
    (hb : ∀ A j, |R A j| ≤ b j) (hcap : ∀ j, b j ≤ C) (ht : ∑ j, b j ≤ M)
    (hs : Changes R V) (hδ : 0 < δ) :
    2*z*(fair ι).law.eval (fun a =>
      pairing D (carry R (withMass δ (uniformPin u))) (uniformPin u) d (D.run a)) -
      z^2 * price δ C V M ≤
      (fair ι).law.eval (fun a => Recorder.through Recorder.squares (Recorder.sizeCut p δ)
        u d (D.run a)) := by
  let R' := carry R (withMass δ (uniformPin u))
  have hb' (A j) : |R' A j| ≤ b j :=
    (carry_rate R _ (mass_le_one δ (uniformPin u)) _ _).trans (hb A j)
  have hv' := changes_carry R hs (mass_le_one δ (uniformPin u))
    (mass_fluctuates hδ (pin_law u)) (fun A => (sum_le_sum fun j _ => hb A j).trans ht) hm
  have ha := square_addition D R' hc (fun A j => (hb' A j).trans (hcap j)) hv'
  have hi := probe_moment D R' d z hD (square_budget R' hb' hcap) ha (by positivity)
    (pin_law u) hδ (carry_distant R hδ _)
  refine le_trans (sub_le_sub_left ?_ _) (hi.trans
    ((fair ι).law.eval_mono fun _ _ => long_read u d δ _))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← mul_sum]
  exact expense_le hδ (mul_le_mul_of_nonneg_left ht hc)

end Mott.Wind.Probe
