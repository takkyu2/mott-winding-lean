module

public import Winding.MobileSingle

/-! # Localizing the deletion cost at a single actual root support -/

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
  {R : ℝ} {β : Type} {c : Toss ι}
def gone (J : Finset α → Finset ι) (T : Finset α) (j : J T) (C : Finset α) :=
  flag (j.val ∉ J (T \ C))

def risk (p : α) (T : Finset α) (a : Toss ι) (j : J T) :=
  let E := circuit D (J T) a
  twins E T p (gone J T j) / chance E T p

def averageRisk (ρ : α → ℝ) (p : α) (δ L : ℝ) (T : Finset α) (a : Toss ι) :=
  let E := circuit D (J T) a
  selected E p ρ δ T ^ 2 *
    ∑ j : J T, bounded L (voltageGap E q p T) j ^ 2 * risk D J p T a j

omit [Fintype ι] in
theorem risk_nonneg (p : α) (T : Finset α) (a : Toss ι) (j : J T) :
    0 ≤ risk D J p T a j := by
  refine div_nonneg (Weighted.eval_nonneg _ fun _ _ => ?_) (Weighted.event_nonneg _ _)
  split
  · exact flag_nonneg _
  exact le_rfl

omit [Fintype ι] in
theorem risk_eq (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (L : ℝ) (T : Finset α) (a : Toss ι) :
    let E := circuit D (J T) a
    twins E T p (deletion D q J ρ p δ L T a) = averageRisk D q J ρ p δ L T a * chance E T p := by
  let E := circuit D (J T) a
  let h := bounded L (voltageGap E q p T)
  have he : deletion D q J ρ p δ L T a = fun C =>
      selected E p ρ δ T ^ 2 * ∑ j : J T, h j ^ 2 * gone J T j C := by
    funext C
    unfold deletion lost gone
    dsimp only
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  dsimp only
  rw [he,twins_mul,twins_sum E T p univ (fun j C => h j ^ 2 * gone J T j C)]
  change _ = (selected E p ρ δ T ^ 2 * ∑ j : J T, h j ^ 2 * risk D J p T a j) * chance E T p
  by_cases hz : selected E p ρ δ T = 0
  · simp only [hz,zero_pow (two_ne_zero' ℕ),zero_mul]
  obtain ⟨b,hb⟩ := (selection E ρ p hδ).real T hz
  rw [mul_assoc,sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [twins_mul,mul_assoc]
  change _ = _ * ((twins E T p (gone J T j) / chance E T p) * chance E T p)
  rw [div_mul_cancel₀ _ (chance_pos E hb).ne']

theorem damage_eq (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (L : ℝ) :
    damage D q J ρ p δ L = (fair ι).law.eval
      (fun a => averageRisk D q J ρ p δ L (loop (D.run a) p) a) := by
  refine (total_congr (risk_eq D q J ρ p hδ L)).trans (on_one D J p _ ?_)
  intro T a b h
  simp only [averageRisk,risk,circuit_free D h]

omit [Fintype ι] in
theorem average_le (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (hL : 0 < L) (hR : 0 ≤ R)
    (T : Finset α) (a : Toss ι)
    (he : 3*δ < netCharge ρ T → ∀ j : J T, risk D J p T a j ≤ R) :
    averageRisk D q J ρ p δ L T a ≤ R := by
  let E := circuit D (J T) a
  let x := selected E p ρ δ T
  have hs := selection E ρ p hδ
  let h := bounded L (voltageGap E q p T)
  change x ^ 2 * ∑ j : J T, h j ^ 2 * risk D J p T a j ≤ R
  by_cases hx : x = 0
  · simpa [hx] using hR
  refine le_trans (mul_le_of_le_one_left ?_ ?_) ?_
  · exact sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (risk_nonneg _ _ _ _ _ _)
  · exact pow_le_one₀ (hs.low _) (hs.high _)
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (he (hs.long T hx) j) (sq_nonneg (h j))).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left hR (bounded_norm hL _)

end Mott.Wind.Mobile
