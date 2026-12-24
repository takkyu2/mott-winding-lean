module

public import Winding.ExactPins

/-! # Controlling quadratic expenses by the total absolute variation of unscaled coefficients -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}

variable {V M l C : ℝ}

def oscillation (R : Finset α → ι → ℝ) (A B : Finset α) :=
  ∑ j, |R A j - R (A ∪ B) j|

def Changes (V : ℝ) :=
  ∀ (f : Perm α) (A : Finset α), A ∈ loops f →
    ∑ B ∈ (loops f).erase A, oscillation R A B ≤ V

def Fluctuates (v : Finset α → ℝ) (C : ℝ) :=
  ∀ (f : Perm α) (A : Finset α), A ∈ loops f →
    ∑ B ∈ (loops f).erase A, |v A - v (A ∪ B)| ≤ C

def carry (v : Finset α → ℝ) (A : Finset α) : ι → ℝ := fun j => v A * R A j

omit [DecidableEq ι] [Fintype α] in
theorem oscillation_carry (v : Finset α → ℝ) (hv : ∀ T, |v T| ≤ 1)
    (hM : ∑ j, |R A j| ≤ M) :
    oscillation (carry R v) A B ≤ oscillation R A B + |v A - v (A ∪ B)| * M := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hM (abs_nonneg _)) _)
  rw [oscillation,oscillation,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold carry
  rw [show v A*R A j - v (A∪B)*R (A∪B) j =
      v (A∪B)*(R A j-R (A∪B) j) + (v A-v (A∪B))*R A j by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) (hv _)) _

omit [DecidableEq ι] in
theorem changes_carry (h : Changes R V) {v : Finset α → ℝ}
    (hv : ∀ T, |v T| ≤ 1) (hc : Fluctuates v C)
    (hM : ∀ T, ∑ j, |R T j| ≤ M) (hm : 0 ≤ M) :
    Changes (carry R v) (V + C * M) := by
  intro f A ha
  refine (sum_le_sum fun B _ => oscillation_carry R (B := B) v hv (hM A)).trans ?_
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add (h f A ha) (mul_le_mul_of_nonneg_right (hc f A ha) hm)

omit [DecidableEq ι] [Fintype α] in
theorem carry_mass (v : Finset α → ℝ) (hv : ∀ T, |v T| ≤ 1)
    (hM : ∑ j, |R A j| ≤ M) : ∑ j, |carry R v A j| ≤ M := by
  refine le_trans (sum_le_sum ?_) hM
  intro j _
  rw [carry,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hv _)

def withMass (δ : ℝ) (ρ : α → ℝ) (A : Finset α) := ramp (3*δ) (netCharge ρ A)

omit [Fintype α] in
theorem mass_le_one (δ : ℝ) (ρ : α → ℝ) (A : Finset α) : |withMass δ ρ A| ≤ 1 := by
  rw [withMass,abs_of_nonneg (ramp_pos _ _)]
  exact ramp_le _ _

theorem mass_fluctuates (hδ : 0 < δ) (hρ : Distribution ρ) :
    Fluctuates (withMass δ ρ) (1/(3*δ)) := by
  intro f A ha
  calc
    _ ≤ ∑ B ∈ (loops f).erase A, netCharge ρ B / (3*δ) := by
      refine sum_le_sum fun B hb => ?_
      have hd := distinct_loops ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
      have hm := ramp_inc (a := netCharge ρ A) (show 0 < 3*δ by positivity) (hρ.nonneg B)
      rw [abs_sub_comm,withMass,withMass,net_union _ hd,abs_of_nonneg hm.1]
      exact hm.2
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hρ.nonneg _)).trans
          (hρ.sum_loops f)) (by positivity)

end Mott.Wind.Probe
