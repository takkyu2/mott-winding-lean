module

public import Winding.DetectLinear

/-! # Selecting a resistance threshold and a winding threshold independent of volume -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

variable {G R I E : ℝ}

theorem overhead_pos (hδ : 0 < δ) (hJ : 0 ≤ J) (hM : 0 ≤ M) :
    0 < overhead δ J M := by
  have : 0 < slope δ := zero_lt_one.trans_le (slope_one hδ)
  unfold overhead costBound
  positivity

theorem overhead_mono (hδ : 0 < δ) (hI : I ≤ J) (hE : E ≤ M) :
    overhead δ I E ≤ overhead δ J M := by
  unfold overhead costBound
  gcongr
  linarith [slope_one hδ]

theorem choose_K (ha : 0 < a) (hM : 0 ≤ M) (hP : 0 < P) :
    ∃ K : ℝ, 0 < K ∧ (1+a)/K * M ≤ P/2 := by
  let K := 1 + 2*(1+a)*M/P
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hk]
  have he : (2*(1+a)*M/P)*P = 2*(1+a)*M := div_mul_cancel₀ _ hP.ne'
  unfold K
  linarith only [hP,he]

theorem choose_v (hδ : 0 < δ) (ha : 0 < a) (hK : 0 < K) (hw : 0 < w)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 < P) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧
      v^2 * overhead δ J M ≤ premium δ a K w v * (P/4) := by
  let r := δ * returnRate a K w * P / 2
  have hg := rate_pos ha hK hw
  have hr : 0 < r := by unfold r; positivity
  have ht := overhead_pos hδ hJ hM
  let v := min 1 (r / overhead δ J M)
  have hv : 0 < v := lt_min zero_lt_one (div_pos hr ht)
  refine ⟨v,hv,min_le_left _ _,?_⟩
  have he : v * overhead δ J M ≤ r := (le_div_iff₀ ht).mp (min_le_right _ _)
  unfold premium
  unfold r at he
  linarith only [mul_le_mul_of_nonneg_left he hv.le]

end Mott.Wind.Detect
