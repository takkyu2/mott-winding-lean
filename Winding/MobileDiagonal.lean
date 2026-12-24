module

public import Winding.MobileIso

/-! # Scale-summed diagonal estimate for adaptive probes -/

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
theorem scan_base (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (a : Toss ι) (d : ℝ) :
    Probe.baseCost D (scan D q J ρ p δ d a) (D.run a) ≤
      let T := loop (D.run a) p
      norm2 (ray (circuit D (J T) a) q ρ p δ d T) := by
  rw [Probe.baseCost,root_sum _ p]
  · refine (half_le D _ _).trans_eq ?_
    rw [scan,fill_norm]
  intro A h
  rw [scan_absent D q J ρ hδ _ h,half_zero]

def rootSize (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) :=
  let T := loop (D.run a) p
  norm2 (ray (circuit D (J T) a) q ρ p δ d T)

theorem diag_one (hb : D.Built) (hρ : Distribution ρ) (p : α) (hδ : 0 < δ) (d : ℝ) :
    (fair ι).law.eval (fun a => diagonal D (spend δ ρ) (scan D q J ρ p δ d a)
      (fraction δ ρ) a) ≤ 3 * (fair ι).law.eval (rootSize D q J ρ p δ d) := by
  let R := scan D q J ρ p δ d
  have he (a : Toss ι) (_ : a ∈ (fair ι).law.dom) :
      diagonal D (spend δ ρ) (R a) (fraction δ ρ) a ≤
      pairAll (D.run a) (fun A B => between D (R a) A B ^ 2) + rootSize D q J ρ p δ d a :=
    add_le_add (outside_bound D (R a) hρ δ _) ((sum_le_sum fun _ ha =>
      Probe.cost_bound D (R a) hb hρ _ ha).trans (scan_base D q J ρ p hδ a d))
  refine ((fair ι).law.eval_mono he).trans ?_
  unfold R
  rw [Weighted.eval_add,scan_pair D q J hb ρ p hδ]
  rw [show (3:ℝ) = 2+1 by norm_num,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Weighted.eval_mono _ fun a _ => half_le _ _ _) (by norm_num)) le_rfl

theorem diag_sum (hb : D.Built) (hρ : Distribution ρ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) (n : ℕ) :
    ∑ k ∈ range n, (fair ι).law.eval (fun a => diagonal D (spend δ ρ)
      (scan D q J ρ p δ (level L k) a) (fraction δ ρ) a) ≤ 6 := by
  refine (sum_le_sum (s := range n) fun k _ => diag_one D q J hb hρ p hδ (level L k)).trans ?_
  rw [← mul_sum,← Weighted.eval_sum _ (range n) (fun k => rootSize D q J ρ p δ (level L k))]
  refine le_trans (b := 3 * (2:ℝ)) ?_ (by norm_num)
  refine mul_le_mul_of_nonneg_left (Weighted.eval_upper _ (fair ι).total fun a _ => ?_)
    (by norm_num)
  exact beam_budget (circuit D (J (loop (D.run a) p)) a) q
    (selection _ ρ p hδ) hL n (loop (D.run a) p)

end Mott.Wind.Mobile
