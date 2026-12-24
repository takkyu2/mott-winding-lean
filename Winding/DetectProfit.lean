module

public import Winding.DetectBonus

/-! # Profit on a parent with a short tail correction on large windings -/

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

def powerAt (p : α) (T : Finset α) := norm2 (voltageGap D q p T)
def billAt (p : α) (T : Finset α) := exposure D p T (rooted D q p T)

def gain (ρ : α → ℝ) (p : α) (a K w v L : ℝ) (T : Finset α) :=
  returnRate a K w *
    flag (helpful D (rooted D q p T) ρ p T a K w L (powerAt D q p T)) -
  10*v - fine a K w v * flag (v^2*L < netCharge q T ^ 2)

theorem power_eq (p : α) (T : Finset α) :
    halfNorm D (rooted D q p T) T = powerAt D q p T :=
  (extend_norm D _ _).symm

theorem power_nonneg (p : α) (T : Finset α) : 0 ≤ powerAt D q p T := norm2_pos _

theorem profit (hb : D.Built) (hc : loop (D.run c) p = T)
    (hL : 0 < L) (ha : 0 < a) (hK : 0 < K) (hw : 0 < w)
    (hρ : Distribution ρ) (hδ : 0 < δ) (ht : 3*δ < netCharge ρ T)
    (hv : 0 < v) (hv' : v ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      gain D q ρ p a K w v L T * chance D T p - 4*v*twins D T p (netCharge ρ) ≤
        twins D T p (splitTest ρ q δ L (powerAt D q p T) (n+1) T) := by
  filter_upwards [enough_levels hL (12*K*powerAt D q p T)] with n hn
  rw [split_eq D q hb hc hδ ht,gain]
  have hH := power_eq D q p T
  have hp := power_nonneg D q p T
  have hu := neutral D _ hb hc hL hH hp hρ δ (netCharge q T) hv hv' (n+1)
  by_cases hx : v^2*L < netCharge q T ^ 2
  · refine le_trans ?_ (hu _ (Or.inl rfl))
    refine sub_le_sub_right ?_ _
    rw [flag_one hx,mul_one,fine]
    refine mul_le_mul_of_nonneg_right ?_ (chance_pos D hc).le
    have hr := rate_pos ha hK hw
    unfold flag
    split <;> linarith
  rw [flag_zero hx,mul_zero,sub_zero]
  by_cases hg : helpful D (rooted D q p T) ρ p T a K w L (powerAt D q p T)
  · rw [flag_one hg,mul_one]
    exact bonus_parent D _ hb hc hL ha hK hH hρ hg δ hv hv' (le_of_not_gt hx) hn
  rw [flag_zero hg,mul_zero,zero_sub]
  exact hu _ (Or.inr ⟨rfl,le_of_not_gt hx⟩)

end Mott.Wind.Detect
