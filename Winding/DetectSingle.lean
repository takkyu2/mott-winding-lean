module

public import Winding.DetectRamp

/-! # Uniform lower bound requiring just one mean cost on the physical circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

def meanExposure (ρ : α → ℝ) (δ L : ℝ) (p : α) :=
  spread D q (selected D p ρ δ) p L

theorem opportunity_lower (hδ : 0 < δ) (E : Toss ι → Prop)
    (he : ∀ c, E c → 6*δ ≤ netCharge ρ (loop (D.run c) p) ∧
      L ≤ a * powerAt D q p (loop (D.run c) p)) :
    (fair ι).law.event E ≤ opportunity D q ρ (selected D p ρ δ) p a (6*δ) L := by
  rw [Weighted.event_flag]
  refine Weighted.eval_mono _ fun c _ => ?_
  rw [potential,selected_loop]
  by_cases h : E c
  · have hh := he c h
    rw [flag_one h,flag_one hh,withMass,ramp_full (by positivity) (by linarith [hh.1])]
    norm_num
  rw [flag_zero h]
  exact mul_nonneg (sq_nonneg _) (flag_nonneg _)

theorem one_cost (hb : D.Built) (hρ : Distribution ρ)
    (hδ : 0 < δ) (hL : 0 < L) (ha : 0 < a) (hK : 0 < K)
    (hv : 0 < v) (hv' : v ≤ 1) (E : Toss ι → Prop)
    (he : ∀ c, E c → 6*δ ≤ netCharge ρ (loop (D.run c) p) ∧
      L ≤ a * powerAt D q p (loop (D.run c) p)) :
    premium δ a K (6*δ) v *
        ((fair ι).law.event E - (1+a)/K * meanExposure D q ρ δ L p) ≤
      v^2 * overhead δ (1/(3*δ)) (meanExposure D q ρ δ L p) +
        charge δ a K (6*δ) v * probability D q ρ δ v L := by
  have hw : 0 < 6*δ := by positivity
  have hm := linear_bound D q hb (selection D ρ p hδ) hL ha hK hw hρ hδ hv hv'
  refine le_trans ?_ (hm.trans ?_)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (opportunity_lower D q hδ E he) _)
      (premium_pos hδ ha hK hw hv).le
  exact add_le_add (mul_le_mul_of_nonneg_left
    (overhead_mono hδ (motion_bound D p hδ hρ) le_rfl) (sq_nonneg _)) le_rfl

theorem single_criterion (hδ : 0 < δ) (ha : 0 < a) (hM : 0 ≤ M) (hP : 0 < P) :
    ∃ v b : ℝ, 0 < v ∧ 0 < b ∧
      ∀ {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
        (D : Switches ι α) (q ρ : α → ℝ) (p : α) (L : ℝ) (E : Toss ι → Prop),
        D.Built → Distribution ρ → 0 < L →
        (∀ c, E c → 6*δ ≤ netCharge ρ (loop (D.run c) p) ∧
          L ≤ a * powerAt D q p (loop (D.run c) p)) →
        P ≤ (fair ι).law.event E → meanExposure D q ρ δ L p ≤ M →
        b ≤ probability D q ρ δ v L := by
  obtain ⟨K,v,b,hK,hv,h1,hb,h⟩ := thresholds hδ ha (by positivity : 0 < 6*δ)
    (by positivity : 0 ≤ 1/(3*δ)) hM hP
  refine ⟨v,b,hv,hb,?_⟩
  intro α ι _ _ _ D q ρ p L E hD hρ hL he hh hm
  exact h _ _ _ _ hh le_rfl hm (one_cost D q hD hρ hδ hL ha hK hv h1 E he)

end Mott.Wind.Detect
