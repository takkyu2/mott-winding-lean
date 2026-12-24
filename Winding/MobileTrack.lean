module

public import Winding.MobileBlock

/-! # Tracking the parent instead of using a single circuit on all supports -/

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
def trio (ρ : α → ℝ) (p : α) (δ d : ℝ) (T : Finset α) (a : Toss ι) :=
  let E := circuit D (J T) a
  activeTriple E (ray E q ρ p δ d) ρ

def duo (ρ : α → ℝ) (p : α) (δ d : ℝ) (T : Finset α) (a : Toss ι) :=
  let E := circuit D (J T) a
  activePair E (ray E q ρ p δ d) ρ

def tripleBill (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) : Trifun α :=
  fun A B C => trio D q J ρ p δ d (A ∪ B ∪ C) a A B C

def pairBill (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) : Bifun α :=
  fun A B => duo D q J ρ p δ d (A ∪ B) a A B

theorem tracked (hb : D.Built) (ρ : α → ℝ) (p : α) (δ d : ℝ) :
    (fair ι).law.eval (fun a => triAll (D.run a) (tripleBill D q J ρ p δ d a)) =
      2 * (fair ι).law.eval (fun a => pairAll (D.run a) (pairBill D q J ρ p δ d a)) := by
  have ht := track_three D J (trio D q J ρ p δ d) (by
    intro T x y h; simp only [trio,circuit_free D h])
  have hp := track_two D J (duo D q J ρ p δ d) (by
    intro T x y h; simp only [duo,circuit_free D h])
  refine ht.symm.trans ?_
  unfold pairBill
  rw [← hp,← total_mul]
  exact total_congr fun T a => active_block _ _ (circuit_built D hb _ _) _ _

def weight (ρ : α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) (T : Finset α) (a : Toss ι) :=
  let E := circuit D (J T) a
  changes E q (selected E p ρ δ) p L n T

def movement (ρ : α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) (a : Toss ι) : Bifun α :=
  fun A B => weight D q J ρ p δ L n (A ∪ B) a B

theorem movement_le (hb : D.Built) (ρ : α → ℝ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) (n : ℕ) :
    (fair ι).law.eval (fun a => sides (D.run a) p (movement D q J ρ p δ L n a)) ≤
      64 * expense D q J ρ p δ L := by
  unfold movement
  rw [← on_two D J p (weight D q J ρ p δ L n) (by
    intro T x y h; simp only [weight,circuit_free D h]),← expense_eq,← total_mul]
  exact total_le fun T a => changes_split _ q (circuit_built D hb _ _) (selection _ ρ p hδ) hL n T

end Mott.Wind.Mobile
