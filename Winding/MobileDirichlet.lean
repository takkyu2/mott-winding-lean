module

public import Winding.MobileGuard

/-! # The Dirichlet form on one tour after identifying the two outputs of a gate -/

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
def flat (c : Toss ι) (T : Finset α) (u : α → ℝ) :=
  ∀ j ∈ gates D T, u (D.run c (D.left j)) = u (D.run c (D.right j))

def wireCost (f : Perm α) (T : Finset α) (u : α → ℝ) :=
  ∑ x ∈ T, (u x - u (f x)) ^ 2

def voltage (T : Finset α) (p : α) := Mott.Wind.field D T p (centered T p q)

theorem voltage_flat (hb : D.Built) (hc : loop (D.run c) p = T) :
    flat D c T (voltage D q T p) := by
  intro j hj
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
  have hp : p ∈ T := hc ▸ own _ _
  obtain ⟨h₁,h₂⟩ := switch_law D hb hc hl hr (centered_sum hp q)
  exact h₁.trans h₂.symm

theorem signed_norm (hb : D.Built) (h : ι → ℝ) (T : Finset α) :
    ∑ x ∈ T, signed D T h x ^ 2 = 2 * halfNorm D h T := by
  let k := fun x => if x ∈ T then signed D T h x ^ 2 else 0
  have ht : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → k z = 0 := by
    intro z hl hr
    simp [k,signed_other D _ _ hl hr]
  have he : ∑ x ∈ T, signed D T h x ^ 2 = ∑ x, k x := by
    unfold k
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he,← sum_inputs D hb k ht,halfNorm,gates,sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [k]
  rw [signed_left D hb,signed_right D hb]
  by_cases hl : D.left i ∈ T <;> by_cases hr : D.right i ∈ T <;>
    simp [mem_gates,hl,hr]; ring

theorem along (hb : D.Built) (hc : loop (D.run c) p = T) {x : α} (hx : x ∈ T) :
    signed D T (rooted D q p T) x =
      voltage D q T p x + centered T p q x - voltage D q T p (D.run c x) := by
  have hp : p ∈ T := hc ▸ own _ _
  have hi : T ∈ loops (D.run c) := hc ▸ listed _ _
  exact edge_current D hb hc (centered_sum hp q) hx ((loop_closed hi x).mpr hx)

theorem voltage_cost (hb : D.Built) (hc : loop (D.run c) p = T) :
    wireCost (D.run c) T (voltage D q T p) ≤
      4 * powerAt D q p T + 2 * (∑ x ∈ T, centered T p q x ^ 2) := by
  rw [show (4:ℝ) = 2 * 2 by norm_num,mul_assoc,← power_eq,← signed_norm D hb,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [along D q hb hc hx]
  linarith only [sq_nonneg (voltage D q T p x - voltage D q T p (D.run c x) +
    2 * centered T p q x)]

theorem power_formula (hb : D.Built) (hc : loop (D.run c) p = T) :
    2 * powerAt D q p T =
      2 * (∑ x ∈ T, centered T p q x * voltage D q T p x) +
        ∑ x ∈ T, centered T p q x ^ 2 := by
  have hp : p ∈ T := hc ▸ own _ _
  rw [← power_eq,halfNorm,rooted,← energy_gaps,energy_formula D hb hc (centered_sum hp q),
    sum_add_distrib,mul_sum]
  simp only [mul_assoc,voltage]

end Mott.Wind.Mobile
