module

public import Winding.TiltGrade
public import Winding.Projection
public import Winding.Physical

/-! # Total winding at fixed exchange time, uniformly for 0 < r ≤ strength -/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {s r w h a : ℝ}

open Catalogue

theorem root_one (hL : 3 ≤ L) : 1 ≤ rootVol L := by
  rw [rootVol, Real.one_le_sqrt]
  exact_mod_cast Nat.one_le_pow 3 L (by omega)

theorem cubic_uniform (T : MeshSize s r w m) (hL : 3 ≤ L) (hk : 2 ≤ K) (n : ℕ) :
    let t := w / ((n+1:ℕ):ℝ)
    let B := cubicRates L r
    ∃ h : ℝ, |h| ≤ 1/8 ∧
      (∀ q : ℤ, sector K n m B h t q ≤ comparison * sector K n m B h t 0) ∧
      (particles L K n m).partition (closedW B h t) univ ≤
        comparison * rootVol L * sector K n m B h t 0 :=
  (cubic_dilute hL T.pos.le (T.small.trans (strength_le T.upper)) T.lower).uniform_sectors
    hk (supported_traffic _) (root_one hL) (rootVol_sq L)

theorem tilt_sector (T : MeshSize s r w m) (hL : 3 ≤ L)
    (htail : 48 * (s / strength^2) ≤ (L:ℝ))
    (hh : |h| ≤ 1/8) (i : Axis) (ha : |a| ≤ 3) {C : ℝ}
    (hc : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤ C) :
    sector K n m (tiltedRates L r i a) h (w / ((n+1:ℕ):ℝ)) 0 ≤ 2*C := by
  let F := particles L K n m
  have ht : 0 ≤ w / ((n+1:ℕ):ℝ) := div_nonneg (by linarith [T.lower]) (by positivity)
  have hu := closedW_nonneg (S := Site L) (h := h) (K := K) (n := n) (m := m)
    (tilted_nonneg T.pos.le i a) ht
  have hb := closedW_nonneg (S := Site L) (h := h) (K := K) (n := n) (m := m)
    (cubic_positive T.pos.le) ht
  rw [sector_coeff (B := tiltedRates L r i a) (supported_traffic _) (traffic_diag (by omega) _)]
  refine F.replace_le hu hb (filter_subset _ _) ?_
    ((change_sum T hL hh i ha).trans (tail_cut htail)) _ ?_ _
  · intro p hp hn
    exact tilt_change (by omega) r h _ a i p (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
  intro q
  rw [← sector_coeff (B := cubicRates L r) (supported_traffic _) (traffic_diag (by omega) _)]
  exact hc q

theorem tilt_mesh (T : MeshSize s r w m) (hL : 3 ≤ L)
    (htail : 48 * (s / strength^2) ≤ (L:ℝ)) (hk : 2 ≤ K) (n : ℕ)
    (i : Axis) (ha : |a| ≤ 3) :
    boardSum K n m (L^3) (tiltedRates L r i a) 0 w glue /
      boardSum K n m (L^3) (cubicRates L r) 0 w glue ≤ 2 * comparison := by
  obtain ⟨h,hh,hq,_⟩ := cubic_uniform T hL hk n
  have hb := tilt_sector T hL htail hh i ha hq
  rw [sector_board,sector_board,boardSum_center K n m _ 0 h,boardSum_center K n m _ 0 h,
    site_card,← mul_assoc] at hb
  exact (div_le_iff₀ (zero_lt_one.trans_le
    (closed_board_one hL T.pos.le (by linarith [T.lower]) 0))).mpr hb

theorem tilt_uniform (T : MeshSize s r w m) (hL : 3 ≤ L)
    (htail : 48 * (s / strength^2) ≤ (L:ℝ)) (i : Axis) (ha : |a| ≤ 3) :
    tiltRatio L r (beta s r) i a ≤ 2 * comparison := by
  have hK : 2 ≤ L^3 := (show 2 ≤ 3^3 by norm_num).trans (Nat.pow_le_pow_left hL 3)
  have : NeZero (L^3) := ⟨by omega⟩
  rw [T.length]
  exact le_of_tendsto (board_tilt (K := L^3) hL le_rfl m 0 T.pos.le
    (by linarith [T.lower]) i a)
    (Eventually.of_forall fun n => tilt_mesh T hL htail hK n i ha)

theorem mesh_exists (hs : 2048 ≤ s) (hr : 0 < r) (hu : r ≤ strength) :
    ∃ m w, MeshSize s r w m := by
  have h₁ : r ≤ 1 := by
    have h := Real.exp_le_one_iff.mpr (by norm_num : -((1024:ℝ)/8) - 3 ≤ 0)
    exact hu.trans (by unfold strength rateRadius; linarith only [h])
  have hb : 512 ≤ beta s r := by
    rw [beta,le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨m,w,hw,hw',he⟩ := choose_layers (by norm_num) hb
  exact ⟨m,w,hs,hr,hu,hw,by linarith,he⟩

theorem total_point (hs : 2048 ≤ s) (hr : 0 < r) (hu : r ≤ strength)
    (hL : 3 ≤ L) (htail : 48 * (s / strength^2) ≤ (L:ℝ)) (i : Axis) :
    0 ≤ I L r (beta s r) i + J L r (beta s r) i ∧
    I L r (beta s r) i + J L r (beta s r) i ≤
      (4 * comparison) * Real.exp (-(L:ℝ)) := by
  obtain ⟨m,w,T⟩ := mesh_exists hs hr hu
  have hb := (beta_pos (by linarith : 0 < s) hr).le
  rw [split L hr.le hb i]
  refine ⟨W₂_nonneg _ hr.le hb i, ?_⟩
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine (W₂_le_tilt (by omega) hr.le hb i).trans ?_
  linarith [tilt_uniform T hL htail i (show |(3:ℝ)| ≤ 3 by norm_num),
    tilt_uniform T hL htail i (show |(-3:ℝ)| ≤ 3 by norm_num)]

theorem uniform_total (hs : 2048 ≤ s) :
    ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ strength → ∀ i : Axis,
      0 ≤ (I L r (beta s r) i + J L r (beta s r) i) / L ∧
      (I L r (beta s r) i + J L r (beta s r) i) / L ≤
        (4 * comparison) * s * Real.exp (-(1:ℝ) * L) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (48 * (s / strength ^ 2))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3] with L hn hL
  intro r hr hu i
  obtain ⟨h₁,h₂⟩ := total_point hs hr hu hL (hN.trans (Nat.cast_le.mpr hn)) i
  rw [neg_mul,one_mul]
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  exact ⟨div_nonneg h₁ (by positivity), (div_le_self h₁ hl).trans
    (h₂.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (mul_pos (by norm_num) comparison_pos).le (by linarith)) (Real.exp_pos _).le))⟩

end Mott.Wind
