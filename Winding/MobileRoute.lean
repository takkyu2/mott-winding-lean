module

public import Winding.MobileDirichlet

/-! # From an ordinary transport bound to a split risk bound -/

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
def testSize (T : Finset α) (p : α) := ∑ x ∈ T, centered T p q x ^ 2

def routes (c : Toss ι) (T : Finset α) (p : α) (R : ℝ) : Prop :=
  ∀ u : α → ℝ, flat D c T u →
    (∑ x ∈ T, centered T p q x * u x) ^ 2 ≤ R * wireCost (D.run c) T u

theorem comparison_scalar {H W Q x : ℝ} (hR : 0 ≤ R) (h₀ : 0 ≤ Q)
    (he : 2 * H = 2 * x + Q) (hw : W ≤ 4 * H + 2 * Q)
    (hx : x ^ 2 ≤ R * W) : H ≤ Q + 6 * R := by
  by_contra! hn
  have hQ : Q < H := by linarith only [hn,hR]
  have hp : 0 < H := by linarith only [hn,hR,h₀]
  have hi := hx.trans (mul_le_mul_of_nonneg_left
    (hw.trans (show 4*H+2*Q ≤ 6*H by linarith only [hQ])) hR)
  have ha : H = x + Q/2 := by linarith only [he]
  nlinarith only [hi,congrArg (fun h => h^2 - h*Q) ha, mul_lt_mul_of_pos_right hn hp,sq_nonneg Q]

theorem route_bound (hb : D.Built) (hc : loop (D.run c) p = T)
    (hR : 0 ≤ R) (h : routes D q c T p R) :
    powerAt D q p T ≤ testSize q T p + 6 * R :=
  comparison_scalar hR (sum_nonneg fun _ _ => sq_nonneg _) (power_formula D q hb hc) (voltage_cost D q hb hc)
    (h _ (voltage_flat D q hb hc))

omit [Fintype ι] in
theorem route_risk (hb : D.Built) (hc : loop (D.run a) p = T)
    (j : J T) (I : Finset β) (u : β → α → ℝ) (r : β → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i)
    (hh : ∀ i ∈ I, routes (circuit D (J T) a) (u i) (Freeze.slice (J T) a) T p (r i))
    (he : ∀ c, let E := circuit D (J T) a
      Twin (E.run c) T p → j.val ∉ J (loop (E.run c) p) →
      1 ≤ ∑ i ∈ I, netCharge (u i) (off E T p c) ^ 2) :
    risk D J p T a j ≤ ∑ i ∈ I, (testSize (u i) T p + 6 * r i) :=
  (risk_squares D J hb hc j I u he).trans (sum_le_sum fun i hi =>
    route_bound _ _ (circuit_built D hb _ _) (Freeze.realized D hc _) (hr i hi) (hh i hi))

end Mott.Wind.Mobile
