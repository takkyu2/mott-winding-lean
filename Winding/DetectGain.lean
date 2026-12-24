module

public import Winding.DetectAggregate

/-! # Accounting for the rare parents already meeting the winding threshold -/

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

def success (ρ q : α → ℝ) (δ v L : ℝ) (f : Perm α) : Prop :=
  ∃ A ∈ loops f, δ < netCharge ρ A ∧ v^2*L < netCharge q A ^ 2

def probability (ρ : α → ℝ) (δ v L : ℝ) :=
  (fair ι).law.event fun c => success ρ q δ v L (D.run c)

def reward (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (a K w L : ℝ) (T : Finset α) :=
  χ T * flag (helpful D (rooted D q p T) ρ p T a K w L (powerAt D q p T))

def yieldAt (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (a K w L : ℝ) :=
  (fair ι).law.eval fun c => reward D q ρ χ p a K w L (loop (D.run c) p)

theorem probability_nonneg (ρ : α → ℝ) (δ v L : ℝ) :
    0 ≤ probability D q ρ δ v L := Weighted.event_nonneg _ _

theorem gain_lower (hs : Screen D p ρ δ χ) (hδ : 0 < δ)
    (ha : 0 < a) (hK : 0 < K) (hw : 0 < w) (hv : 0 < v)
    (L : ℝ) (f : Perm α) :
    returnRate a K w * reward D q ρ χ p a K w L (loop f p) - 10*v -
      fine a K w v * flag (success ρ q δ v L f) ≤
    χ (loop f p) * gain D q ρ p a K w v L (loop f p) := by
  have hh : χ (loop f p) * flag (v^2*L < netCharge q (loop f p) ^ 2) ≤
      flag (success ρ q δ v L f) := by
    by_cases hz : χ (loop f p) = 0
    · rw [hz,zero_mul]
      exact flag_nonneg _
    apply le_trans (mul_le_of_le_one_left (flag_nonneg _) (hs.high _))
    exact flag_mono fun hx => ⟨_,listed _ _,by linarith [hs.long _ hz],hx⟩
  unfold gain reward
  linarith only [mul_le_mul_of_nonneg_left hh (fine_pos ha hK hw hv).le,
    mul_le_of_le_one_right (show 0 ≤ 10*v by positivity) (hs.high (loop f p))]

theorem gain_mean (hb : D.Built) (hs : Screen D p ρ δ χ)
    (hL : 0 < L) (ha : 0 < a) (hK : 0 < K) (hw : 0 < w)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hv : 0 < v) (hv' : v ≤ 1) :
    ∀ᶠ n : ℕ in atTop, returnRate a K w * yieldAt D q ρ χ p a K w L - 14*v -
      fine a K w v * probability D q ρ δ v L ≤ response D q ρ χ p δ L (n+1) := by
  have he := (fair ι).law.eval_mono fun c _ => gain_lower D q hs hδ ha hK hw hv L (D.run c)
  rw [Weighted.eval_sub,Weighted.eval_sub,Weighted.eval_const,(fair ι).total,mul_one,
    Weighted.eval_mul,Weighted.eval_mul] at he
  filter_upwards [response_lower D q hb hs hL ha hK hw hρ hδ hv hv'] with n hn
  rw [probability,Weighted.event_flag,yieldAt]
  linarith only [he,hn]

end Mott.Wind.Detect
