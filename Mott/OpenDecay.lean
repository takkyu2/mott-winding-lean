module

public import Mott.Charge
public import Mott.DistanceFilm
public import Mott.OpenSum
public import Mott.Insertion

/-! # The uniform open-correlation bound on large tori -/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h a : ℝ}


theorem attach_fiber (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (hw : 512 ≤ w) (hh : |h| ≤ 1/8) (x y : Site L) (A : Finset (Cell (Site L) m)) :
    (∑ z : Film (Site L) K n m with support z = A,
      attached (cubicGraph L) (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) x y z) ≤
      (if ((cubicGraph L).cylinder m).Rooted A (rim m x y)
       then (1/4096:ℝ)^A.card else 0) * Real.exp (-(separation x y : ℝ)) := by
  by_cases he : ((cubicGraph L).cylinder m).Rooted A (rim m x y)
  · rw [ite_eq_left he]
    by_cases hd : separation x y ≤ A.card
    · have hb := (activity_bound (K := K) n hL hr hr' hw
        (hh.trans (by norm_num)) A 0 (a := 0) (by norm_num) (openJoin_mild x y)).2
      rw [tilted_zero,activity,← sum_filter] at hb
      simp only [board_eq] at hb
      refine le_trans (le_trans ?_ hb) ?_
      · exact sum_le_sum fun z hz => by
          rw [attached,ite_eq_left (by rwa [(mem_filter.mp hz).2])]
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.exp_pos _).le Catalogue.exp_minus14 A.card)
            (Real.exp_pos _).le)
        rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
        nlinarith [show (separation x y:ℝ) ≤ A.card from Nat.cast_le.mpr hd,
          Nat.cast_nonneg (α := ℝ) A.card]
    rw [sum_eq_zero]
    · positivity
    intro z hz
    rw [attached,ite_eq_left (by rwa [(mem_filter.mp hz).2])]
    by_contra hn
    exact hd ((open_distance (B := cubicRates L r) (supported_traffic _) hn).trans_eq
      (congrArg Finset.card (mem_filter.mp hz).2))
  · rw [ite_eq_right he,zero_mul,sum_eq_zero]
    intro z hz; rw [attached,ite_eq_right (by rwa [(mem_filter.mp hz).2])]

theorem attach_sum (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (hw : 512 ≤ w) (hh : |h| ≤ 1/8) (x y : Site L) :
    (∑ z : Film (Site L) K n m,
      attached (cubicGraph L) (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) x y z) ≤
      2 * Real.exp (-(separation x y : ℝ)) := by
  have he := ((cubicGraph L).cylinder m).rooted_bound cylinder_card
    (by norm_num : (0:ℝ) ≤ 1/4096) (by norm_num) univ (rim m x y)
  have hh' := he.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+2*(1/4096))
    (rim_card m x y)).trans (show (1+2*(1/4096:ℝ))^4 ≤ 2 by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le)
  rw [← sum_fiberwise_of_maps_to (t := univ.powerset) (g := support)
    (fun _ _ => mem_powerset.mpr (subset_univ _)),Vicinity.rootedSum,sum_mul]
  exact sum_le_sum fun A _ => attach_fiber hL hr hr' hw hh x y A

theorem closed_board_one (hL : 3 ≤ L) (hr : 0 ≤ r) (hw : 0 ≤ w) (h : ℝ) :
    1 ≤ boardSum K n m (L^3) (cubicRates L r) h w glue := by
  have he := sector_board K n m (cubicRates L r) h w
  rw [site_card] at he
  rw [← he,sector_coeff (B := cubicRates L r) (supported_traffic _) (traffic_diag (by omega) _)]
  exact Catalogue.coeff_zero _ (closedW_nonneg (cubic_positive hr) (by positivity)) _ _

theorem open_mesh_decay (hL : 3 ≤ L) (hk : 2 ≤ K) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (hw : 512 ≤ w) (hv : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol L)) (n : ℕ)
    (x y : Site L) :
    boardSum K n m (L^3) (cubicRates L r) 0 w (openJoin y x) /
      boardSum K n m (L^3) (cubicRates L r) 0 w glue ≤
      (2 * compareCost m (((m+1:ℕ):ℝ)*w)) * Real.exp (-(separation x y : ℝ)) := by
  obtain ⟨h,hh,hq,_⟩ := cubic_sectors hL hk hr hr' hw hv n
  have hw' : 0 ≤ w := by linarith
  have hb := open_sector_bound (B := cubicRates L r) (supported_traffic _)
    (traffic_diag (by omega) _) (cubic_positive hr) hw' y x hq
  rw [site_card] at hb
  have hp : 0 < boardSum K n m (L^3) (cubicRates L r) h w glue :=
    zero_lt_one.trans_le (closed_board_one hL hr hw' h)
  have hc := compareCost_pos m (((m+1:ℕ):ℝ)*w)
  have he (g : Join (Site L)) := boardSum_center K n m (cubicRates L r) h 0 w g
  simp only [site_card] at he
  rw [he (openJoin _ _),he glue,div_le_iff₀ hp, sep_symm x y]
  refine hb.trans ?_
  convert mul_le_mul_of_nonneg_right (attach_sum (K := K) (n := n) (m := m)
    hL hr hr' hw hh y x) (mul_pos hc hp).le using 1
  ring

theorem large_G (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (hw : 512 ≤ w) (hv : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol L))
    (x y : Site L) :
    |G r (((m+1:ℕ):ℝ)*w) x y| ≤
      (2 * compareCost m (((m+1:ℕ):ℝ)*w)) * Real.exp (-(separation x y : ℝ)) := by
  have hw' : 0 ≤ w := by linarith
  have hK : 2 ≤ L^3 := by exact (show 2 ≤ 3^3 by norm_num).trans (Nat.pow_le_pow_left hL 3)
  have : NeZero (L^3) := ⟨by omega⟩
  rw [abs_of_nonneg (G_nonneg hr (by positivity) x y)]
  exact le_of_tendsto (board_open (K := L^3) hL le_rfl m 0 hr hw' x y)
    (Eventually.of_forall fun n => open_mesh_decay hL hK hr hr' hw hv n x y)

end Mott
