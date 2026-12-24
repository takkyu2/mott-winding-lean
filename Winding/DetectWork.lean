module

public import Winding.DetectSingle
public import Winding.CertSpool
public import Winding.WaveTransfer

/-! # A strip current deposits linear power on every certified parent -/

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

open BoxGrid Chime Atlas

theorem area_power {C V S : ℝ} (R : Finset α → ι → ℝ)
    (hc : 0 < C) (hR : Road.charge C (C * L^3) V R)
    (hL : 0 < L) (hS : 0 < S) (hm : S * L^2 ≤ powerIn D R q p T) :
    L ≤ (C^2 / S^2) * powerAt D q p T := by
  obtain ⟨⟨b,hb,he,ht⟩,_⟩ := hR
  have hn : halfNorm D (R T) T ≤ C^2 * L^3 := by
    refine le_trans (half_le D _ _) ?_
    refine le_trans (sum_le_sum fun j _ => square_budget R hb he T j) ?_
    rw [← mul_sum,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hc.le
  have hi : (S * L^2)^2 ≤ C^2 * L^3 * powerAt D q p T := by
    refine (pow_le_pow_left₀ (by positivity) hm 2).trans ?_
    refine (sum_mul_sq_le_sq_mul_sq (gates D T) (R T) (rooted D q p T)).trans ?_
    rw [← power_eq]
    exact mul_le_mul_of_nonneg_right hn (half_pos D _ _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L ^ 3)
  linarith only [hi]

variable {m₀ : ℕ} [NeZero m₀] (e : Fin m₀ ↪ α)

theorem hit_of_success (hx : success (uniformPin e) q δ v L f) :
    Recorder.hit δ (v*Real.sqrt L) e q f := by
  obtain ⟨A,hA,hx,hy⟩ := hx
  rw [uniform_size,lt_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos m₀) : (0:ℝ) < m₀)] at hx
  refine ⟨A,hA,hx.le,?_⟩
  have hL : 0 ≤ L ∨ L ≤ 0 := le_total _ _
  rcases hL with hL|hL
  · change v * Real.sqrt L ≤ |netCharge q A|
    by_contra! h
    have hs := pow_le_pow_left₀ (abs_nonneg _) h.le 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hL] at hs
    exact not_le.mpr hy hs
  rw [Real.sqrt_eq_zero_of_nonpos hL,mul_zero]
  exact abs_nonneg _

theorem hit_le (δ v L : ℝ) :
    probability D q (uniformPin e) δ v L ≤
      (fair ι).law.event (fun c => Recorder.hit δ (v*Real.sqrt L) e q (D.run c)) :=
  Weighted.eval_mono _ fun _ _ => flag_mono (hit_of_success q e)

end Mott.Wind.Detect
