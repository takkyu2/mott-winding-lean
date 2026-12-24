module

public import Winding.MobileHarvest

/-! # Root isometry for a current supported by the free coordinates -/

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
def strength (ρ : α → ℝ) (p : α) (δ d : ℝ) (T : Finset α) (a : Toss ι) :=
  let E := circuit D (J T) a
  halfNorm E (ray E q ρ p δ d T) T

def flux (ρ : α → ℝ) (p : α) (δ d : ℝ) (T : Finset α) (a : Toss ι) (B : Finset α) :=
  let E := circuit D (J T) a
  flow E T (ray E q ρ p δ d T) B ^ 2

theorem ray_iso (hb : D.Built) (ρ : α → ℝ) (p : α) (δ d : ℝ) (T : Finset α) :
    twins D T p (fun B => flow D T (ray D q ρ p δ d T) B ^ 2) =
      halfNorm D (ray D q ρ p δ d T) T * chance D T p := by
  by_cases he : ∃ c, loop (D.run c) p = T
  · obtain ⟨c,hc⟩ := he
    rw [Probe.isometry D hb hc,mul_comm]
    rfl
  have hz : selected D p ρ δ T = 0 := ite_eq_right he
  rw [ray,beam_zero _ _ _ hz,half_zero,zero_mul]
  simp [twins,flow,Weighted.eval_const]

theorem scan_iso (hb : D.Built) (ρ : α → ℝ) (p : α) (δ d : ℝ) :
    (fair ι).law.eval (fun a => sides (D.run a) p
      (fun A B => between D (scan D q J ρ p δ d a) A B ^ 2)) =
    (fair ι).law.eval (fun a => strength D q J ρ p δ d (loop (D.run a) p) a) := by
  have he : ∀ T x y, Apart (J T) x y →
      flux D q J ρ p δ d T x = flux D q J ρ p δ d T y := by
    intro T x y h
    funext B
    simp only [flux,circuit_free D h]
  have hg : ∀ T x y, Apart (J T) x y →
      strength D q J ρ p δ d T x = strength D q J ρ p δ d T y := by
    intro T x y h
    simp only [strength,circuit_free D h]
  rw [← on_one D J p _ hg]
  refine Eq.trans ?_ ((on_two D J p _ he).symm.trans (total_congr fun T a =>
    ray_iso _ q (circuit_built D hb _ _) ρ p δ d T))
  refine Weighted.eval_congr _ fun a _ => sum_congr rfl fun B hb => ?_
  simp only [between,scan,flux]
  rw [fill_bridge D _ a,bridge_swap _ _ B (loop (D.run a) p),neg_sq,
    ← bridge_flow _ _ (disjoint_of_other hb),union_comm B _]

theorem scan_pair (hb : D.Built) (ρ : α → ℝ) (p : α) (hδ : 0 < δ) (d : ℝ) :
    (fair ι).law.eval (fun a => pairAll (D.run a)
      (fun A B => between D (scan D q J ρ p δ d a) A B ^ 2)) =
    2 * (fair ι).law.eval (fun a => strength D q J ρ p δ d (loop (D.run a) p) a) := by
  rw [← scan_iso D q J hb ρ p δ d,← Weighted.eval_mul]
  refine Weighted.eval_congr _ fun a _ => pairs_symmetric _ _ _ ?_ ?_
  · intro A B ha hb
    dsimp only [between]
    rw [scan_absent D q J ρ hδ d (show p ∉ A ∪ B by simp [ha,hb])]
    simp [bridge]
  intro A B
  rw [between_swap D _ A B,neg_sq]

end Mott.Wind.Mobile
