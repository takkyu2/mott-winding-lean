module

public import Winding.Total
public import Mott.ProjectedMesh

/-! # Canonical price on the same mesh as the switching estimates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
open Catalogue
variable {L n m : ℕ} {s r w : ℝ}

def price (L : ℕ) := 2 * comparison * (L:ℝ)^2

theorem project_uniform (T : MeshSize s r w m) [NeZero L] (hL : 3 ≤ L) (n : ℕ) :
    ∃ h : ℝ, ∃ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) := by
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  obtain ⟨h,hh,_,hc⟩ := cubic_uniform T hL hk n
  let P := T.law hL (hh.trans (by norm_num)) n
  refine ⟨h,P,?_⟩
  rw [MeshLaw.Projected,price]
  have hx := P.histories_pos (le_refl (L^3))
  have hd := comparison_pos
  refine le_trans (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← P.histories_sector,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rootVol_upper (by omega)) (by positivity)) hx.le

end Mott.Wind
