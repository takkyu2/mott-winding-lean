module

public import Winding.MobileMask

/-! # Disintegrating the fair law separately on each circuit support -/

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
def total (H : Finset α → Toss ι → ℝ) :=
  ∑ T, (fair ι).law.eval (H T)

theorem total_le {H G : Finset α → Toss ι → ℝ} (he : ∀ T a, H T a ≤ G T a) :
    total H ≤ total G :=
  sum_le_sum fun T _ => Weighted.eval_mono _ fun a _ => he T a

theorem total_congr {H G : Finset α → Toss ι → ℝ} (he : ∀ T a, H T a = G T a) :
    total H = total G := congrArg total (funext fun T => funext (he T))

theorem total_sub (H G : Finset α → Toss ι → ℝ) :
    total (fun T a => H T a - G T a) = total H - total G := by
  simp only [total,Weighted.eval_sub,sum_sub_distrib]

theorem total_add (H G : Finset α → Toss ι → ℝ) :
    total (fun T a => H T a + G T a) = total H + total G := by
  simp only [total,Weighted.eval_add,sum_add_distrib]

theorem total_mul (t : ℝ) (H : Finset α → Toss ι → ℝ) :
    total (fun T a => t * H T a) = t * total H := by
  simp only [total,Weighted.eval_mul,mul_sum]

theorem on_pads (H : Finset α → Toss ι → ℝ) :
    total (fun T a => (fair (J T)).law.eval (fun c => H T (pad (J T) a c))) =
      (fair ι).law.eval fun a => ∑ T, H T a := by
  simp only [total,← resample,Coins.avg_integral]
  exact (Weighted.eval_sum _ univ H).symm

theorem on_one (p : α) (H : Finset α → Toss ι → ℝ)
    (he : ∀ T x y, Apart (J T) x y → H T x = H T y) :
    total (fun T a => H T a * chance (circuit D (J T) a) T p) =
      (fair ι).law.eval fun a => H (loop (D.run a) p) a := by
  have hh := on_pads J (fun T a => H T a * flag (loop (D.run a) p = T))
  have hg (T : Finset α) (a : Toss ι) (c : Toss (J T)) :
      H T (pad (J T) a c) = H T a := (he _ _ _ (pad_apart _ _ _)).symm
  simp only [hg,Weighted.eval_mul] at hh
  refine hh.trans (Weighted.eval_congr _ fun a _ => ?_)
  simp [flag,mul_ite]

theorem on_two (p : α) (H : Finset α → Toss ι → Finset α → ℝ)
    (he : ∀ T x y, Apart (J T) x y → H T x = H T y) :
    total (fun T a => twins (circuit D (J T) a) T p (H T a)) =
      (fair ι).law.eval fun a => sides (D.run a) p (fun A B => H (A ∪ B) a B) := by
  have hh := on_pads J (fun T a => if Twin (D.run a) T p then H T a (off D T p a) else 0)
  have hg (T : Finset α) (a : Toss ι) (c : Toss (J T)) :
      H T (pad (J T) a c) = H T a := (he _ _ _ (pad_apart _ _ _)).symm
  simp only [hg] at hh
  refine hh.trans (Weighted.eval_congr _ fun a _ => ?_)
  exact (partner_index p (D.run a) (fun T => H T a)).symm

end Mott.Wind.Mobile
