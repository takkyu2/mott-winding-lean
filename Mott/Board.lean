module

public import Mott.FilmBound
public import Mott.TiltBound
public import Mott.LayerSum

/-! # The explicit finite measure, independent of transfer matrices -/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter
open scoped Topology

namespace Mott
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}

def board (B : Matrix S S ℝ) (h t : ℝ) (g : Join S) (z : Film S K n m) : ℝ :=
  if Matched z ∧ ∀ j, Linked (z j) then
    (∏ j, ∏ i, drawWeight B h t (z j i)) * g (finalCount z) (initial z) else 0

def boardSum (K n m p : ℕ) (B : Matrix S S ℝ) (h w : ℝ) (g : Join S) : ℝ :=
  ∑ z : Film S K n m, if ∑ x, initial z x = p then
    board B h (w / ((n+1:ℕ):ℝ)) g z else 0

def activity (K : ℕ) [NeZero K] (n : ℕ) (B : Matrix S S ℝ) (h w : ℝ)
    (g : Join S) (A : Finset (Cell S m)) : ℝ :=
  ∑ z : Film S K n m, if support z = A then
    board B h (w / ((n+1:ℕ):ℝ)) g z else 0

theorem board_eq (B : Matrix S S ℝ) (h t : ℝ) (g : Join S) (z : Film S K n m) :
    board B h t g z = filmWeight B h t g z := by
  rw [filmWeight_eq]
  simp only [strip_eq, prod_ite_zero, mem_univ, true_implies, board, ite_and, ite_mul, zero_mul]

theorem boardSum_eq (K n m p : ℕ) (B : Matrix S S ℝ) (h w : ℝ) (g : Join S) :
    boardSum K n m p B h w g = filmSum K n m p B h (w / ((n+1:ℕ):ℝ)) g := by
  simp only [boardSum, board_eq, filmSum_as_filter]

theorem activity_eq [NeZero K] (B : Matrix S S ℝ) (h w : ℝ)
    (g : Join S) (A : Finset (Cell S m)) :
    activity K n B h w g A = supportSum K n B h (w / ((n+1:ℕ):ℝ)) g A := by
  simp only [activity, board_eq, supportSum]

variable {L : ℕ} {r h w a : ℝ}

theorem activity_bound [NeZero K] (n : ℕ) (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (hw : 512 ≤ w) (hh : |h| ≤ 3 / 8) (A : Finset (Cell (Site L) m))
    (i : Axis) (ha : |a| ≤ 3) {g : Join (Site L)} (hg : Mild g) :
    0 ≤ activity K n (tiltedRates L r i a) h w g A ∧
      activity K n (tiltedRates L r i a) h w g A ≤ Real.exp (-(w / 32) * A.card) := by
  have ht : 0 ≤ w / ((n+1:ℕ):ℝ) := div_nonneg (by linarith) (by positivity)
  rw [activity_eq]
  refine ⟨sum_nonneg fun z _ => ?_, tilted_support (by omega) hr hr' i ha ht
    (mul_div_cancel₀ _ (by positivity)).symm hw hh A hg⟩
  split
  · exact filmWeight_nonneg (tilted_nonneg hr _ _) ht (fun _ _ => (hg _ _).1) _
  · exact le_rfl

theorem board_partition (hL : 3 ≤ L) (hk : L^3 ≤ K) (m : ℕ) (r h w : ℝ) :
    Tendsto (fun n => boardSum K n m (L^3) (cubicRates L r) h w glue)
      atTop (𝓝 (Z L r ((m+1:ℕ) * w))) := by
  simp only [boardSum_eq, filmSum_glue hk]
  exact (mesh_partition (by omega : 0 < L) (m+1) r h w).comp (tendsto_add_atTop_nat 1)

theorem board_open (hL : 3 ≤ L) (hk : L^3 ≤ K) (m : ℕ) (h : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (x y : Site L) :
    Tendsto (fun n => boardSum K n m (L^3) (cubicRates L r) h w (openJoin y x) /
      boardSum K n m (L^3) (cubicRates L r) h w glue)
      atTop (𝓝 (G r ((m+1:ℕ) * w) x y)) := by
  simp only [boardSum_eq, filmSum_insert hk, filmSum_glue hk]
  exact (mesh_G (by omega : 0 < L) (m+1) r h w hr hw x y).comp (tendsto_add_atTop_nat 1)

theorem board_tilt (hL : 3 ≤ L) (hk : L^3 ≤ K) (m : ℕ) (h : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) (a : ℝ) :
    Tendsto (fun n => boardSum K n m (L^3) (tiltedRates L r i a) h w glue /
      boardSum K n m (L^3) (cubicRates L r) h w glue)
      atTop (𝓝 (tiltRatio L r ((m+1:ℕ) * w) i a)) := by
  simp only [boardSum_eq, filmSum_glue hk]
  exact (mesh_tilt (by omega : 0 < L) (m+1) r h w hr hw i a).comp (tendsto_add_atTop_nat 1)

end Mott
