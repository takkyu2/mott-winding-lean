module

public import Winding.MobileDominates

/-! # A single sufficient average for uniform detection with support-dependent gates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
theorem expense_le (hr : Rule D J) (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (hL : 0 < L) :
    expense D q J ρ p δ L ≤ 2 * damage D q J ρ p δ L := by
  rw [← expense_eq,damage,← total_mul]
  exact total_le (fee_le_damage D q J hr ρ p hδ hL)

theorem damage_nonneg (hr : Rule D J) (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (hL : 0 < L) :
    0 ≤ damage D q J ρ p δ L := by
  linarith only [expense_le D q J hr ρ p hδ hL,expense_nonneg D q J ρ p δ hL]

theorem overrun_damage (hb : D.Built) (hr : Rule D J) (hρ : Distribution ρ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) (n : ℕ) :
    overrun D q J ρ p δ L n ≤ 10880 * damage D q J ρ p δ L := by
  linarith only [damage_bound D q J hb hr hρ p hδ hL n,expense_le D q J hr ρ p hδ hL]

theorem single_bound {M P : ℝ} (hδ : 0 < δ) (ha : 0 < z) (hM : 0 ≤ M) (hP : 0 < P) :
    ∃ v b : ℝ, 0 < v ∧ 0 < b ∧
      ∀ {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
        (D : Switches ι α) (q ρ : α → ℝ) (J : Finset α → Finset ι)
        (p : α) (L : ℝ) (E : Toss ι → Prop),
        D.Built → Rule D J → Distribution ρ → 0 < L →
        (∀ c, E c → 6*δ ≤ netCharge ρ (loop (D.run c) p) ∧ L ≤ z * source D q J p c) →
        P ≤ (fair ι).law.event E → damage D q J ρ p δ L ≤ M →
        b ≤ Detect.probability D q ρ δ v L := by
  obtain ⟨v,b,hv,hb,h⟩ := criterion hδ ha (by positivity : 0 ≤ 2*M)
    (by positivity : 0 ≤ 10880*M) hP
  refine ⟨v,b,hv,hb,?_⟩
  intro α ι _ _ _ D q ρ J p L E hD hr hρ hL he hh hm
  exact h D q ρ J p L E hD hr hρ hL he hh
    ((expense_le D q J hr ρ p hδ hL).trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
    (fun n => (overrun_damage D q J hD hr hρ p hδ hL n).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num)))

end Mott.Wind.Mobile
