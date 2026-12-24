module

public import Mott.Coefficient

/-! # Uniform canonical coefficient estimates for the cubic model -/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h a : ℝ}


theorem cubic_positive (hr : 0 ≤ r) (x y : Site L) : 0 ≤ cubicRates L r x y :=
  traffic_nonneg (fun _ => hr) _ _

theorem tilt_light (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (hw : 512 ≤ w) (hh : |h| ≤ 3/8) (i : Axis) (ha : |a| ≤ 3) :
    (catalog (cubicGraph L) K n m).Light (closedW (tiltedRates L r i a) h
      (w / ((n+1:ℕ):ℝ))) := by
  intro A
  have he := (activity_bound (K := K) n hL hr hr' hw hh A i ha glue_mild).2
  have ht : -(w/32) * A.card ≤ -16 * (A.card:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  simp only [activity,board_eq] at he
  exact he.trans (Real.exp_le_exp.mpr ht)

theorem cubic_dilute (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w) (hw : 512 ≤ w) :
    Dilute (cubicGraph L) K n m (cubicRates L r) (w / ((n+1:ℕ):ℝ)) := by
  refine ⟨cylinder_card,traffic_diag (by omega) _,cubic_positive hr,
    div_nonneg (by linarith) (by positivity),?_,?_⟩
  · rw [elapsed_eq,mul_comm]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  intro h hh
  rw [← tilted_zero L r 0]
  exact tilt_light (a := 0) hL hr hr' hw hh 0 (by norm_num)

def rootVol (L : ℕ) := Real.sqrt ((L^3:ℕ) : ℝ)

theorem rootVol_sq (L : ℕ) : rootVol L ^ 2 = Fintype.card (Site L) := by
  rw [site_card,rootVol,Real.sq_sqrt (by positivity)]

theorem large_eventually (m : ℕ) (β : ℝ) :
    ∀ᶠ L : ℕ in atTop, largeEnough m β (rootVol L) := by
  let b := comparisonScale m β
  obtain ⟨M,hM⟩ := exists_nat_gt (2*b*Weighted.spread b)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with L hL h1
  have h1' : (1:ℝ) ≤ L := by exact_mod_cast h1
  have h : (L:ℝ) ≤ rootVol L := by
    unfold rootVol
    apply Real.le_sqrt_of_sq_le
    rw [Nat.cast_pow]; exact pow_le_pow_right₀ h1' (by norm_num)
  exact ⟨h1'.trans h,hM.trans_le ((Nat.cast_le.mpr hL).trans h)⟩

theorem cubic_sectors (hL : 3 ≤ L) (hk : 2 ≤ K) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (hw : 512 ≤ w) (hv : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol L)) (n : ℕ) :
    let t := w / ((n+1:ℕ):ℝ)
    let C := compareCost m (((m+1:ℕ):ℝ) * w)
    let B := cubicRates L r
    ∃ h : ℝ, |h| ≤ 1/8 ∧
      (∀ q : ℤ, sector K n m B h t q ≤ C * sector K n m B h t 0) ∧
      (catalog (cubicGraph L) K n m).partition (closedW B h t) univ ≤
        C * rootVol L * sector K n m B h t 0 := by
  let t := w / ((n+1:ℕ):ℝ)
  let β := ((m+1:ℕ):ℝ)*w
  have hd := cubic_dilute (K := K) (m := m) (n := n) hL hr hr' hw
  have he := hd.sectors hk (supported_traffic _) (v := rootVol L)
    (by rw [elapsed_eq]; exact hv) (rootVol_sq L)
  rw [elapsed_eq] at he
  obtain ⟨h,hh,hq,hz⟩ := he
  refine ⟨h,hh,hq,hz.trans ?_⟩
  have hn := hd.nonneg h
  have ha : 0 ≤ sector K n m (cubicRates L r) h t 0 :=
    sum_nonneg fun p _ => mul_nonneg (hn p) (flag_nonneg _)
  have hs := scale_one m β
  have hu : 1 ≤ Weighted.spread (comparisonScale m β) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Weighted.centralCost_pos hs).le hu)
    (Real.sqrt_nonneg _)) ha

theorem grand_board (hL : 3 ≤ L) (K n m : ℕ) [NeZero K] (r h w : ℝ) :
    (∑ z : Film (Site L) K n m, board (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) glue z) =
      (catalog (cubicGraph L) K n m).partition
        (closedW (cubicRates L r) h (w / ((n+1:ℕ):ℝ))) univ := by
  have he := film_gas (K := K) (n := n) (m := m) (h := h) (t := w / ((n+1:ℕ):ℝ))
    (B := cubicRates L r) (supported_traffic _) (traffic_diag (by omega) _) univ (fun _ _ => 1)
  simp only [subset_univ,ite_true,mul_one,Catalogue.massOn_const] at he
  simp only [board_eq]
  exact he

theorem sector_particle (K n m p : ℕ) (L : ℕ) (r h w : ℝ) :
    boardSum K n m p (cubicRates L r) h w glue =
      sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) ((p:ℤ) - L^3) := by
  unfold boardSum sector
  refine sum_congr rfl fun z _ => ?_
  have he : excess z = (p:ℤ) - L^3 ↔ ∑ x, initial z x = p := by
    rw [excess,site_card,Nat.cast_pow,← Nat.cast_sum,sub_left_inj,Nat.cast_inj]
  rw [board_eq,closedW]
  split
  · rename_i h; rw [flag_one (he.mpr h),mul_one]
  · rename_i h; rw [flag_zero (mt he.mp h),mul_zero]

def allBoard (K n m : ℕ) {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℝ)
    (h w : ℝ) := ∑ z : Film S K n m, board B h (w / ((n+1:ℕ):ℝ)) glue z

/-- At fixed temperature one can center the auxiliary finite sum without changing
the unit-filling coefficient. The bounds are uniform in both capacities and meshes. -/
theorem projection_uniform (m : ℕ) (w r : ℝ) (hw : 512 ≤ w) (hr : 0 ≤ r)
    (hr' : r ≤ rateRadius w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ K n : ℕ, 2 ≤ K →
      let B := cubicRates L r
      let D := boardSum K n m (L^3) B 0 w glue
      1 ≤ D ∧ ∃ h : ℝ, |h| ≤ 1/8 ∧
        boardSum K n m (L^3) B h w glue = D ∧
        (∀ p : ℕ, boardSum K n m p B h w glue ≤ C * D) ∧
        allBoard K n m B h w ≤ C * Real.sqrt ((L^3:ℕ):ℝ) * D :=
  by
    refine ⟨compareCost m (((m+1:ℕ):ℝ) * w), compareCost_pos _ _, ?_⟩
    filter_upwards [large_eventually m (((m+1:ℕ):ℝ) * w), eventually_ge_atTop 3] with L hv hL
    intro K n hk
    have : NeZero K := ⟨by omega⟩
    obtain ⟨h,hh,hq,hz⟩ := cubic_sectors hL hk hr hr' hw hv n
    have hd := cubic_dilute (K := K) (m := m) (n := n) hL hr hr' hw
    have he := boardSum_center K n m (cubicRates L r) 0 h w glue
    rw [site_card] at he
    have hd' := sector_board K n m (cubicRates L r) h w
    rw [site_card,he] at hd'
    refine ⟨?_,h,hh,he,fun p => ?_,?_⟩
    · rw [← hd',sector_coeff (B := cubicRates L r) (supported_traffic _) hd.diag]
      exact Catalogue.coeff_zero _ (hd.nonneg _) _ _
    · rw [sector_particle,← hd']
      exact hq _
    · rw [allBoard,grand_board hL,← hd']
      exact hz

end Mott
