module

public import Winding.BeltRate

/-! # The integer change of gauge on a translated chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}


def chartJump (R : ℕ) (i : Axis) (s t : Site L) : ℝ :=
  if (t i).val + R < (s i).val then 1 else if (s i).val + R < (t i).val then -1 else 0

def gauge (i : Axis) (δ s : Site L) : ℝ := flag ((s i).val < (δ i).val)

omit [NeZero L] in
theorem wrap_split (a b : Fin L) :
    (a+b).val = a.val+b.val ∧ b.val ≤ (a+b).val ∨
    (a+b).val + L = a.val+b.val ∧ (a+b).val < b.val := by
  rw [Fin.val_add]
  by_cases h : a.val+b.val < L
  · rw [Nat.mod_eq_of_lt h]; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

omit [NeZero L] in
theorem chartJump_add (h : Near R (coords s) (coords t)) (hr : 2*R < L) (δ : Site L)
    (i : Axis) :
    chartJump R i (s+δ) (t+δ) = gauge i δ (t+δ) - gauge i δ (s+δ) := by
  have hh := h i
  unfold coords at hh
  simp only [chartJump,gauge,flag,Pi.add_apply]
  rcases wrap_split (s i) (δ i) with h₁|h₁ <;>
    rcases wrap_split (t i) (δ i) with h₂|h₂ <;>
    split_ifs <;> first | omega | norm_num

theorem chartJump_sub (h : Near R (coords (s-δ)) (coords (t-δ))) (hr : 2*R < L)
    (i : Axis) : chartJump R i s t = gauge i δ t - gauge i δ s := by
  simpa only [sub_add_cancel] using chartJump_add h hr δ i

theorem seam_sub (h : Near 1 (coords (s-δ)) (coords (t-δ))) (hL : 3 ≤ L)
    (i : Axis) : seam i s t = gauge i δ t - gauge i δ s := chartJump_sub h hL i

def cushioned (R : ℕ) (δ s : Site L) :=
  ∀ j, R ≤ ((s-δ) j).val ∧ ((s-δ) j).val + R < L

theorem separated_local (h : cushioned R δ s) (he : separation s t ≤ R) :
    Near R (coords (s-δ)) (coords (t-δ)) := by
  have hh : separation (s-δ) (t-δ) = separation s t := by
    simpa only [sub_add_cancel] using (translation (s-δ) (t-δ) δ).symm
  intro j
  have hi := ((ring_le _ _ j).trans_eq hh).trans he
  have := h j
  unfold coords
  unfold ringSep Nat.dist at hi
  omega

theorem cushioned.move (h : cushioned (R+n) δ s) (he : separation s t ≤ n) :
    cushioned R δ t := by
  have hf : cushioned n δ s := fun j => by have := h j; omega
  intro j
  have hi := separated_local hf he j
  unfold coords at hi
  have := h j
  omega

theorem seam_at (hL : 3 ≤ L) (hs : cushioned 1 δ s) (ht : t ∈ (cubicGraph L).hood s)
    (i : Axis) : seam i s t = gauge i δ t - gauge i δ s :=
  seam_sub (separated_local hs (by simpa only [sep_self,zero_add] using
    (cubic_sep s ht).2)) hL i

theorem gauge_flat (hz : Zone H L X) (p : Site (3*H)) (g : Garden H L)
    (δ : Site L) : cushioned H δ ((sceneAt g δ X).loc p) := by
  intro j
  have he := congrFun (local_flat (δ := δ) (g := g) hz p) j
  unfold coords at he
  rw [he]
  exact hz.bounds p j

end Mott.Wind
