module

public import Winding.PairToBox

/-! # Isometry with an arbitrary remaining cycle or with none -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}


variable {C₀ E : Finset α} (n : Finset α → Finset α → ℝ)

variable (R : Finset α → ι → ℝ) (G : Finset α → Finset (Finset α) → ℝ)

variable (m : Bifun α)

theorem exchange_square (hb : D.Built) :
    (fair ι).law.eval (fun a => pairAll (D.run a) (exchangeTest D R G (D.run a))) =
      2 * (fair ι).law.eval (fun a => ∑ T ∈ loops (D.run a),
        halfNorm D (R T) T * G T (outside (D.run a) T)) := by
  let F (T : Finset α) (a : Toss ι) := boxed T (twoShare D (R T)) (D.run a) *
    G T (outside (D.run a) T)
  let H (T : Finset α) (a : Toss ι) := (if T ∈ loops (D.run a) then halfNorm D (R T) T else 0) *
    G T (outside (D.run a) T)
  have he : ∑ T, (fair ι).law.eval (F T) = ∑ T, (fair ι).law.eval (H T) :=
    sum_congr rfl fun T _ => pull_box D R G hb T
  rw [← Weighted.eval_sum _ univ F,← Weighted.eval_sum _ univ H] at he
  simp_rw [pair_to_box,← mul_sum]
  rw [Weighted.eval_mul]
  congr 1
  refine he.trans (Weighted.eval_congr _ fun a _ => ?_)
  simp only [H,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem sum_isometry (hb : D.Built) :
    (fair ι).law.eval (fun a => pairAll (D.run a) (fun A B => between D R A B ^ 2)) =
      2 * (fair ι).law.eval (fun a => ∑ T ∈ loops (D.run a), halfNorm D (R T) T) := by
  have hs := exchange_square D R (fun _ _ => 1) hb
  unfold exchangeTest at hs
  simpa only [mul_one] using hs

variable (H : Finset α → Finset α → ι → ℝ) (u : Bifun α)

def thirdCost (A B C₀ : Finset α) :=
  bridge D (H (A ∪ B) C₀) A B ^ 2 * u (A ∪ B) C₀

def thirdRate (A C₀ : Finset α) :=
  halfNorm D (H A C₀) A * u A C₀

def indicateThird (C₀ T : Finset α) (V : Finset (Finset α)) :=
  if C₀ ∈ V then u T C₀ else 0

theorem third_index (f : Perm α) :
    triAll f (thirdCost D H u) =
      ∑ C₀, pairAll f (exchangeTest D (fun T => H T C₀) (indicateThird u C₀) f) := by
  rw [← pair_sum_comm f univ (fun C₀ => exchangeTest D (fun T => H T C₀) (indicateThird u C₀) f)]
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  simp only [exchangeTest,indicateThird,outer_union ha (mem_erase.mp hb).2,
    mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

theorem third_isometry (hb : D.Built) :
    (fair ι).law.eval (fun a => triAll (D.run a) (thirdCost D H u)) =
      2 * (fair ι).law.eval (fun a => pairAll (D.run a) (thirdRate D H u)) := by
  let F (C₀ : Finset α) (a : Toss ι) := pairAll (D.run a)
    (exchangeTest D (fun T => H T C₀) (indicateThird u C₀) (D.run a))
  let K (C₀ : Finset α) (a : Toss ι) := ∑ T ∈ loops (D.run a),
    halfNorm D (H T C₀) T * indicateThird u C₀ T (outside (D.run a) T)
  have he (C₀ : Finset α) (_ : C₀ ∈ univ) :
      (fair ι).law.eval (F C₀) = 2 * (fair ι).law.eval (K C₀) :=
    exchange_square D (fun T => H T C₀) (indicateThird u C₀) hb
  simp_rw [third_index]
  rw [Weighted.eval_sum _ univ F,sum_congr rfl he,← mul_sum,← Weighted.eval_sum _ univ K]
  congr 1
  refine Weighted.eval_congr _ fun a _ => ?_
  unfold K
  rw [sum_comm,pairAll]
  refine sum_congr rfl fun T ht => ?_
  simp only [indicateThird,outer_disjoint ht,mul_ite,mul_zero,← sum_filter,
    filter_mem_eq_inter,univ_inter,thirdRate]

end Mott.Wind.Probe
