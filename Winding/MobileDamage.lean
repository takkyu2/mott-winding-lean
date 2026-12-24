module

public import Winding.MobileDeletion

/-! # Controlling the change of active set by two energy weighted split averages -/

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
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
def damage (ρ : α → ℝ) (p : α) (δ L : ℝ) :=
  total (fun T a => twins (circuit D (J T) a) T p (deletion D q J ρ p δ L T a))

omit [Fintype ι] in
theorem shift_one (hb : D.Built) (ρ : α → ℝ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) (T : Finset α) (a : Toss ι) :
    twins (circuit D (J T) a) T p (shiftCost D q J ρ p δ L T a) ≤
      8 * (fee D q J ρ p δ L T a * chance (circuit D (J T) a) T p) := by
  let E := circuit D (J T) a
  unfold shiftCost
  dsimp only [fee]
  rw [twins_mul]
  by_cases hz : selected E p ρ δ T = 0
  · unfold E at hz; simp [tax,hz]
  obtain ⟨c,hc⟩ := (selection E ρ p hδ).real T hz
  refine le_trans (mul_le_mul_of_nonneg_left
    (normalized_variation E q (circuit_built D hb _ _) hc hL)
    (sq_nonneg (selected E p ρ δ T))) ?_
  unfold tax billAt powerAt E
  exact le_of_eq (by ring)

theorem extra_bound (hb : D.Built) (hρ : Distribution ρ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) :
    extra D q J ρ p δ L ≤
      320 * (8 * expense D q J ρ p δ L + damage D q J ρ p δ L) := by
  have hd := on_two D J p (deletion D q J ρ p δ L) (by
    intro T x y h; funext C; simp only [deletion,circuit_free D h])
  have hs := on_two D J p (shiftCost D q J ρ p δ L) (by
    intro T x y h; funext C; simp only [shiftCost,circuit_free D h])
  have hi := total_le (shift_one D q J hb ρ p hδ hL)
  rw [total_mul,expense_eq,hs] at hi
  rw [damage,hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by norm_num))
  rw [← Weighted.eval_add,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun a _ => ?_
  unfold sides
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun C hC =>
    toll_le D q J hb hρ hδ hL rfl (disjoint_of_other hC).symm

theorem damage_bound (hb : D.Built) (hr : Rule D J) (hρ : Distribution ρ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) (n : ℕ) :
    overrun D q J ρ p δ L n ≤
      640 * (8 * expense D q J ρ p δ L + damage D q J ρ p δ L) := by
  linarith only [overrun_le D q J hb hr ρ p hδ hL n,extra_bound D q J hb hρ p hδ hL]

end Mott.Wind.Mobile
