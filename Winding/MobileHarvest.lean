module

public import Winding.MobileGain

/-! # Gain and loss in the root-dependent circuit -/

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
def harvest (ρ : α → ℝ) (p : α) (δ z K w L : ℝ) :=
  (fair ι).law.eval fun c =>
    let T := loop (D.run c) p
    let E := circuit D (J T) c
    reward E q ρ (selected E p ρ δ) p z K w L T

def prospect (ρ : α → ℝ) (p : α) (δ z w L : ℝ) :=
  (fair ι).law.eval fun c =>
    let T := loop (D.run c) p
    let E := circuit D (J T) c
    Detect.potential E q ρ (selected E p ρ δ) p z w L T

def fee (ρ : α → ℝ) (p : α) (δ L : ℝ) (T : Finset α) (c : Toss ι) :=
  let E := circuit D (J T) c
  tax E q (selected E p ρ δ) p L T

def expense (ρ : α → ℝ) (p : α) (δ L : ℝ) :=
  (fair ι).law.eval fun c => fee D q J ρ p δ L (loop (D.run c) p) c

theorem expense_eq (ρ : α → ℝ) (p : α) (δ L : ℝ) :
    total (fun T c => fee D q J ρ p δ L T c * chance (circuit D (J T) c) T p) =
      expense D q J ρ p δ L := by
  apply on_one
  intro T x y h
  simp only [fee,circuit_free D h]

theorem expense_nonneg (ρ : α → ℝ) (p : α) (δ : ℝ) (hL : 0 < L) :
    0 ≤ expense D q J ρ p δ L :=
  Weighted.eval_nonneg _ fun _ _ => tax_nonneg _ _ _ _ hL _

theorem prospect_le (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (hL : 0 < L)
    (ha : 0 < z) (hK : 0 < K) (w : ℝ) :
    prospect D q J ρ p δ z w L ≤
      harvest D q J ρ p δ z K w L + (1+z)/K * expense D q J ρ p δ L := by
  refine (Weighted.eval_mono _ fun c _ =>
    Detect.potential_le (circuit D (J (loop (D.run c) p)) c) q
      (selection _ ρ p hδ) hL ha hK w (loop (D.run c) p)).trans_eq ?_
  rw [Weighted.eval_add,Weighted.eval_mul]
  rfl

theorem harvest_lower (hb : D.Built) (hr : Rule D J) (p : α)
    (hL : 0 < L) (ha : 0 < z) (hK : 0 < K) (hw : 0 < w)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hv : 0 < v) (hv' : v ≤ 1) :
    ∀ᶠ n : ℕ in atTop, returnRate z K w * harvest D q J ρ p δ z K w L - 14*v -
      Detect.fine z K w v * Detect.probability D q ρ δ v L ≤ reply D q J ρ p δ L (n+1) := by
  have he := (fair ι).law.eval_mono fun c _ =>
    gain_lower (circuit D (J (loop (D.run c) p)) c) q
      (selection _ ρ p hδ) hδ ha hK hw hv L (D.run c)
  rw [Weighted.eval_sub,Weighted.eval_sub,Weighted.eval_const,(fair ι).total,mul_one,
    Weighted.eval_mul,Weighted.eval_mul] at he
  filter_upwards [reply_lower D q J hb hr p hL ha hK hw hρ hδ hv hv'] with n hn
  apply le_trans _ hn
  rw [Detect.probability,Weighted.event_flag,harvest]
  unfold proceeds
  linarith only [he]

end Mott.Wind.Mobile
