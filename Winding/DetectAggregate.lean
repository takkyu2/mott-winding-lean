module

public import Winding.DetectResponse
public import Mott.Words

/-! # Charging the unnormalized split mass only once across all parents -/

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

theorem mass_others (hρ : Distribution ρ) (f : Perm α) (p : α) :
    ∑ B ∈ (loops f).erase (loop f p), netCharge ρ B ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hρ.nonneg _)).trans
    (hρ.sum_loops f)

theorem mass_all (hρ : Distribution ρ) (p : α) :
    ∑ T, twins D T p (netCharge ρ) ≤ 1 := by
  rw [mean_two D p (fun _ B => netCharge ρ B)]
  exact Weighted.eval_upper _ (fair ι).total fun _ _ => mass_others hρ _ p

theorem mass_nonneg (hρ : Distribution ρ) (p : α) (T : Finset α) :
    0 ≤ twins D T p (netCharge ρ) := by
  refine Weighted.eval_nonneg _ fun _ _ => ?_
  split
  · exact hρ.nonneg _
  exact le_rfl

theorem response_lower (hb : D.Built) (hs : Screen D p ρ δ χ)
    (hL : 0 < L) (ha : 0 < a) (hK : 0 < K) (hw : 0 < w)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hv : 0 < v) (hv' : v ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (fair ι).law.eval (fun c => χ (loop (D.run c) p) *
        gain D q ρ p a K w v L (loop (D.run c) p)) - 4*v ≤
      response D q ρ χ p δ L (n+1) := by
  have he (T : Finset α) : ∀ᶠ n : ℕ in atTop,
      χ T * gain D q ρ p a K w v L T * chance D T p - 4*v*twins D T p (netCharge ρ) ≤
      χ T * twins D T p (Level.splitTest ρ q δ L (powerAt D q p T) (n+1) T) := by
    have hm := mul_nonneg (by positivity : 0 ≤ 4*v) (mass_nonneg D hρ p T)
    by_cases hz : χ T = 0
    · exact Eventually.of_forall fun _ => by simp only [hz,zero_mul,zero_sub]; exact neg_nonpos.mpr hm
    obtain ⟨c,hc⟩ := hs.real T hz
    filter_upwards [profit D q hb hc hL ha hK hw hρ hδ (hs.long T hz) hv hv'] with n hn
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (hs.low T))
    rw [mul_sub,mul_assoc (χ T)]
    exact sub_le_sub_left (mul_le_of_le_one_left hm (hs.high T)) _
  filter_upwards [eventually_all.mpr he] with n hn
  rw [response_eq D q hb hs]
  have hh := sum_le_sum (s := univ) (fun T _ => hn T)
  rw [sum_sub_distrib,mean_one D p (fun T => χ T * gain D q ρ p a K w v L T),← mul_sum] at hh
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_right (by positivity) (mass_all D hρ p)) _) hh

end Mott.Wind.Detect
