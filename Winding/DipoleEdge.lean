module

public import Winding.DipolePower

/-! # The collapsed potential is controlled by the signed current even at either source -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Dipole
set_option synthInstance.maxSize 512

open Probe Level Detect Mobile
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (P : Switches ι α) {x y z p : α} {U T : Finset α} {a c : Toss ι}
  {C v w d : ℝ}

theorem hide (hx : x ∈ T) (hy : y ∈ T) (p z : α) :
    let u := raw P T p x y
    pinch (u x) (u y-1) (entering P T p (centered T p (load x y)) z) =
      clipped P T p x y z := by
  intro u
  change pinch _ _ (u z + centered T p (load x y) z) = pinch (u x) (u y-1) (u z)
  rw [center hx hy]
  by_cases he : x = y
  · simp [load,he]
  by_cases hz : x = z
  · subst z
    rw [load,flag_one rfl,flag_zero (Ne.symm he),sub_zero]
    exact pinch_left _ _
  by_cases hz' : y = z
  · subst z
    rw [load,flag_zero he,flag_one rfl,show u y+(0-1) = u y-1 by ring]
    simpa using (pinch_right (u x) (u y-1)).symm
  rw [load,flag_zero hz,flag_zero hz',sub_zero,add_zero]

theorem edge (hb : P.Built) (ht : loop (P.run c) p = T)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hz' : P.run a z ∈ T) :
    |clipped P T p x y z - clipped P T p x y (P.run a z)| ≤
      |signed P T (rooted P (load x y) p T) z| := by
  have hp : p ∈ T := ht ▸ own _ _
  rw [rooted,edge_current P hb ht (centered_sum hp (load x y)) hz hz',← hide P hx hy p z]
  exact pinch_gap _ _ _ _

theorem sides (hx : x ∈ T) (hy : y ∈ T) (p : α) (i : ι) :
    |clipped P T p x y (P.left i) - clipped P T p x y (P.right i)| ≤
      2*|rooted P (load x y) p T i| := by
  rw [← hide P hx hy p (P.left i),← hide P hx hy p (P.right i)]
  refine le_trans (pinch_gap _ _ _ _) ?_
  rw [rooted,gap,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith

end Mott.Wind.Dipole
