module

public import Mott.Gauge
public import Mott.OpenDecay
public import Mott.Replacement

/-! # The total winding probe has a uniform canonical moment bound -/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h a : ℝ}


theorem small_tail (hL : 48 * (m+1) ≤ L) :
    (((univ : Finset (Cell (Site L) m)).card):ℝ) * Real.exp (-(L:ℝ)) ≤ 1/2 := by
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,site_card,Nat.cast_mul,Nat.cast_pow,
    Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he := Real.pow_div_factorial_le_exp L (by positivity) 4
  norm_num [Nat.factorial] at he
  have hd : 48 * ((m+1:ℕ):ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (L:ℝ)^3)]

theorem tilt_coeff_bound (hL : 3 ≤ L) (htail : 48 * (m+1) ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ rateRadius w) (hw : 512 ≤ w) (hh : |h| ≤ 1/8)
    (i : Axis) (ha : |a| ≤ 3) {C : ℝ}
    (hc : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤ C) :
    sector K n m (tiltedRates L r i a) h (w / ((n+1:ℕ):ℝ)) 0 ≤ 2*C := by
  let F := catalog (cubicGraph L) K n m
  have hs := tilt_light (K := K) (n := n) (m := m) hL hr hr' hw
    (hh.trans (by norm_num)) i ha
  have ht : 0 ≤ w / ((n+1:ℕ):ℝ) := div_nonneg (by linarith) (by positivity)
  have hu := closedW_nonneg (S := Site L) (h := h) (K := K) (n := n) (m := m) (tilted_nonneg hr i a) ht
  have hb := closedW_nonneg (S := Site L) (h := h) (K := K) (n := n) (m := m) (cubic_positive hr) ht
  have hd := F.rare_large hu cylinder_card hs univ L
  rw [sector_coeff (B := tiltedRates L r i a) (supported_traffic _) (traffic_diag (by omega) _)]
  refine F.replace_le hu hb (filter_subset _ _) ?_ (hd.trans (small_tail htail)) _ ?_ _
  · intro p hp hn
    exact tilt_small (by omega) r h _ a p i
      (lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hp,hh⟩)))
  intro q
  rw [← sector_coeff (B := cubicRates L r) (supported_traffic _) (traffic_diag (by omega) _)]
  exact hc q

theorem tilt_mesh_decay (hL : 3 ≤ L) (htail : 48 * (m+1) ≤ L) (hk : 2 ≤ K) (hr : 0 ≤ r)
    (hr' : r ≤ rateRadius w) (hw : 512 ≤ w)
    (hv : largeEnough m (((m+1:ℕ):ℝ)*w) (rootVol L)) (n : ℕ) (i : Axis) (ha : |a| ≤ 3) :
    boardSum K n m (L^3) (tiltedRates L r i a) 0 w glue /
      boardSum K n m (L^3) (cubicRates L r) 0 w glue ≤ 2 * compareCost m (((m+1:ℕ):ℝ)*w) := by
  obtain ⟨h,hh,hq,_⟩ := cubic_sectors hL hk hr hr' hw hv n
  have hb := tilt_coeff_bound hL htail hr hr' hw hh i ha hq
  rw [sector_board,sector_board,boardSum_center K n m _ 0 h,boardSum_center K n m _ 0 h,
    site_card,← mul_assoc] at hb
  exact (div_le_iff₀ (zero_lt_one.trans_le (closed_board_one hL hr (by linarith) 0))).mpr hb

theorem large_tilt (hL : 3 ≤ L) (htail : 48 * (m+1) ≤ L) (hr : 0 ≤ r)
    (hr' : r ≤ rateRadius w) (hw : 512 ≤ w)
    (hv : largeEnough m (((m+1:ℕ):ℝ)*w) (rootVol L)) (i : Axis) (ha : |a| ≤ 3) :
    tiltRatio L r (((m+1:ℕ):ℝ)*w) i a ≤ 2 * compareCost m (((m+1:ℕ):ℝ)*w) := by
  have hK : 2 ≤ L^3 := (show 2 ≤ 3^3 by norm_num).trans (Nat.pow_le_pow_left hL 3)
  have : NeZero (L^3) := ⟨by omega⟩
  exact le_of_tendsto (board_tilt (K := L^3) hL le_rfl m 0 hr (by linarith) i a)
    (Eventually.of_forall fun n => tilt_mesh_decay hL htail hK hr hr' hw hv n i ha)

theorem large_stiffness (hL : 3 ≤ L) (htail : 48 * (m+1) ≤ L) (hr : 0 ≤ r)
    (hr' : r ≤ rateRadius w) (hw : 512 ≤ w)
    (hv : largeEnough m (((m+1:ℕ):ℝ)*w) (rootVol L)) (i : Axis) :
    let β := ((m+1:ℕ):ℝ)*w
    stiffness L r β i ≤ (4 * compareCost m β / β) * Real.exp (-(L:ℝ)) := by
  have hw' : 0 < w := by linarith
  have hb : 0 < ((m+1:ℕ):ℝ)*w := by positivity
  refine (stiffness_le_tilt (by omega) hr hb i).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hb.le) (Real.exp_pos _).le)
  linarith [large_tilt hL htail hr hr' hw hv i (show |(3:ℝ)| ≤ 3 by norm_num),
    large_tilt hL htail hr hr' hw hv i (show |(-3:ℝ)| ≤ 3 by norm_num)]

end Mott
