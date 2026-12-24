module

public import Winding.MobileSum

/-! # Response of a dyadic probe reading only the active switches -/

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
def echo (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) (A B : Finset α) :=
  (fraction δ ρ A B * longTest ρ q δ d A -
   fraction δ ρ B A * longTest ρ q δ d B -
   spend δ ρ A B * longTest ρ q δ d (A ∪ B)) * between D (scan D q J ρ p δ d a) A B

def reply (ρ : α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (fair ι).law.eval (fun a => testing D (spend δ ρ)
    (scan D q J ρ p δ (level L k) a) (fraction δ ρ) (longTest ρ q δ (level L k)) a)

theorem echo_eq (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) (A B : Finset α) :
    echo D q J ρ p δ d a A B =
      let E := circuit D (J (A ∪ B)) a
      reading E q ρ (selected E p ρ δ) p δ d A B := by
  dsimp only [echo,reading,between,scan,ray]
  rw [fill_bridge D _ a]

theorem echo_eval (hb : D.Built) (hr : Rule D J)
    (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (d : ℝ) :
    (fair ι).law.eval (fun a => testing D (spend δ ρ)
      (scan D q J ρ p δ d a) (fraction δ ρ) (longTest ρ q δ d) a) =
    (fair ι).law.eval (fun a => sides (D.run a) p (echo D q J ρ p δ d a)) := by
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [by_parts D _ _ _ _ hb (spend_skew _ _) (stable_scan D q J hr _ _ _ _),
    ← Weighted.eval_mul]
  refine Weighted.eval_congr _ fun a _ =>
    pairs_symmetric (D.run a) p (echo D q J ρ p δ d a) ?_ ?_
  · intro A B ha hb
    rw [echo_eq]
    exact reading_zero _ q (selection _ ρ p hδ) d ha hb
  intro A B
  rw [echo_eq,echo_eq,union_comm B A]
  exact reading_swap _ _ _ _ _ _ _ _ _

def localTest (ρ : α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) (T : Finset α) (a : Toss ι)
    (B : Finset α) :=
  let E := circuit D (J T) a
  selected E p ρ δ T * Level.splitTest ρ q δ L (powerAt E q p T) n T B

theorem reply_eq (hb : D.Built) (hr : Rule D J)
    (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (L : ℝ) (n : ℕ) :
    reply D q J ρ p δ L n =
      total (fun T a => let E := circuit D (J T) a
        selected E p ρ δ T * twins E T p (Level.splitTest ρ q δ L (powerAt E q p T) n T)) := by
  have he : ∀ T x y, Apart (J T) x y →
      localTest D q J ρ p δ L n T x = localTest D q J ρ p δ L n T y := by
    intro T x y h
    funext B
    simp only [localTest,circuit_free D h]
  unfold reply
  simp_rw [echo_eval D q J hb hr ρ p hδ,← twins_mul]
  rw [← Weighted.eval_sum _ (range n)
    (fun k a => sides (D.run a) p (echo D q J ρ p δ (level L k) a))]
  refine Eq.trans ?_ (on_two D J p _ he).symm
  refine Weighted.eval_congr _ fun a _ => ?_
  unfold sides
  rw [sum_comm]
  refine sum_congr rfl fun B hB => ?_
  simp only [echo_eq,localTest]
  let S := J (loop (D.run a) p ∪ B)
  have hg : B ∈ loops ((circuit D S a).run (Freeze.slice S a)) := by
    change B ∈ loops (D.run (pad S a (Freeze.slice S a)))
    rw [pad_slice]
    exact (mem_erase.mp hB).2
  exact reading_split _ q (circuit_built D hb _ _) (selection _ ρ p hδ)
    (own _ _) hg (disjoint_of_other hB).symm L n

end Mott.Wind.Mobile
