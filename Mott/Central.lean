module

public import Mott.Step

/-! # A lower bound for level zero without a local central limit theorem -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Weighted
variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y : Ω → ℝ} {b v a : ℝ}


def window (r : ℝ) := Icc (-⌊r⌋) ⌊r⌋

theorem window_mem {r : ℝ} {k : ℤ} :
    k ∈ window r ↔ |(k : ℝ)| ≤ r := by
  rw [window,mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]

theorem window_card {r : ℝ} (hr : 1 ≤ r) : ((window r).card : ℝ) ≤ 3 * r := by
  have h : 0 ≤ ⌊r⌋ := Int.le_floor.mpr (by rw [Int.cast_zero]; linarith)
  have hn : (0 : ℤ) ≤ ⌊r⌋ + 1 - -⌊r⌋ := by omega
  rw [window,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg hn]
  push_cast
  linarith [Int.floor_le r]

def central (Q : Ω → ℤ) (X Y : Ω → ℝ) (a r : ℝ) (u : Ω) : Prop :=
  |(Q u : ℝ)| ≤ r ∧ |X u - a| ≤ r ∧ |Y u - a| ≤ r

theorem central_or_cost (Q : Ω → ℤ) (X Y : Ω → ℝ) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (u : Ω) :
    r^2 ≤ r^2 * flag (central Q X Y a r u) + scatter Q X Y a u := by
  by_cases he : central Q X Y a r u
  · rw [flag_one he,mul_one]
    exact le_add_of_nonneg_right (by unfold scatter; positivity)
  rw [flag_zero he,mul_zero,zero_add,scatter]
  have haux {x : ℝ} (he : ¬ |x| ≤ r) : r^2 ≤ x^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hr (le_of_not_ge he) _
  by_cases h1 : |(Q u : ℝ)| ≤ r
  · by_cases h2 : |X u - a| ≤ r
    · have h3 : ¬ |Y u - a| ≤ r := fun h3 => he ⟨h1,h2,h3⟩
      exact (haux h3).trans (le_add_of_nonneg_left (by positivity))
    exact (haux h2).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans
      (le_add_of_nonneg_right (sq_nonneg _)))
  exact (haux h1).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (sq_nonneg _)))

theorem Regular.bulk (h : P.Regular Q X Y b v a) :
    P.total ≤ 2 * P.event (central Q X Y a (2*b*v)) := by
  have hb : 0 < b := by linarith [h.bound]
  have hv := h.scale
  have he := P.eval_mono (f := fun _ => (2*b*v)^2)
    (g := fun u => (2*b*v)^2 * flag (central Q X Y a (2*b*v) u) + scatter Q X Y a u)
    (fun u _ => central_or_cost Q X Y a (by positivity) u)
  rw [eval_const,eval_add,eval_mul,← event_flag] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by positivity : 0 < 2*b*v))
  have hh : 2 * b * v^2 ≤ (2*b*v)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right h.bound (by positivity : 0 ≤ 2*b*v^2)]
  linarith [mul_le_mul_of_nonneg_right hh P.total_nonneg,h.moment]

def centralCost (b : ℝ) := 12 * b * Real.exp (penalty b * (2*b))

theorem centralCost_pos (hb : 1 ≤ b) : 0 < centralCost b :=
  mul_pos (by linarith) (Real.exp_pos _)

theorem Regular.lower (h : P.Regular Q X Y b v a) (hl : 2*b*spread b < v) (hv' : 1 ≤ v) :
    P.total ≤ centralCost b * v * P.level Q 0 := by
  have hb : 0 < b := by linarith [h.bound]
  have hv := h.scale
  have hr : 1 ≤ 2*b*v := one_le_mul_of_one_le_of_one_le (by linarith [h.bound]) hv'
  have he := P.split_level Q (central Q X Y a (2*b*v)) (window (2*b*v))
    (fun u _ hu => window_mem.mpr hu.1)
  refine h.bulk.trans ?_
  rw [he]
  let C := Real.exp (penalty b * (2*b)) * P.level Q 0
  have hc : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (P.level_nonneg _ _)
  calc
    _ ≤ 2 * ∑ _k ∈ window (2*b*v), C := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun k hk => ?_
      have hab : (k.natAbs : ℝ) ≤ 2*b*v := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact window_mem.mp hk
      have hd : 2*b*v + b*k.natAbs ≤ spread b * v := by
        unfold spread; nlinarith [mul_le_mul_of_nonneg_left hab hb.le]
      refine le_trans (P.event_mono (B := band Q X Y a k (2*b*v))
        (fun u _ hu => ⟨hu.1,hu.2.2⟩)) ((h.walk hl k _ hd).trans ?_)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (P.level_nonneg _ _)
      rw [div_mul_eq_mul_div, div_le_iff₀ hv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hab (penalty_pos h.bound).le
    _ ≤ 2 * (3*(2*b*v) * C) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (window_card hr) hc)
        (by norm_num)
    _ = _ := by unfold C centralCost; ring

theorem Regular.ratio (h : P.Regular Q X Y b v a) (hl : 2*b*spread b < v)
    (hv : 1 ≤ v) (k : ℤ) :
    P.level Q k ≤ spread b * centralCost b * P.level Q 0 := by
  apply le_of_mul_le_mul_left _ h.scale
  refine (h.upper k).trans ?_
  convert mul_le_mul_of_nonneg_left (h.lower hl hv) (spread_pos h.bound).le using 1
  ring

end Mott.Weighted
