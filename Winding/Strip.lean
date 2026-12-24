module

public import Winding.Prune

/-! # Fitting every neighborhood of a periodic strip into a chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
variable {d n : ℕ} {G : Point → Prop}
variable {g c z : ℕ} [NeZero L]

def bottom (ℓ : Layout H) := 2*ℓ.sideAt ℓ.d + stepSize ℓ

def strip (ℓ : Layout H) (i : Axis) (s : Site L) :=
  ∀ j ≠ i, bottom ℓ ≤ (s j).val ∧ (s j).val ≤ bottom ℓ + stepSize ℓ

def middle (ℓ : Layout H) (s δ : Site L) :=
  ∀ j, bottom ℓ ≤ ((s-δ) j).val ∧ ((s-δ) j).val ≤ bottom ℓ + stepSize ℓ

omit [NeZero L] in
theorem width_margin (h : Climb ℓ g c z L) : 16384 * extent H ℓ.b ℓ.n ≤ stepSize ℓ := by
  rw [stepSize,extent,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (overlap_room h)

omit [NeZero L] in
theorem width_min (h : Climb ℓ g c z L) : 16384 * H ≤ stepSize ℓ :=
  (Nat.mul_le_mul_left _ (extent_base (by have := h.radix.wide; omega) _ _)).trans (width_margin h)

omit [NeZero L] in
theorem width_pos (h : Climb ℓ g c z L) : 8 ≤ stepSize ℓ := by
  have := width_min h
  have := ℓ.width
  omega

omit [NeZero L] in
theorem bottom_room (h : Climb ℓ g c z L) : bottom ℓ + 2*stepSize ℓ < L := by
  have := (step_fits h).1
  have := h.short
  have := width_pos h
  unfold bottom; omega

theorem fin_sum (u v : ℕ) :
    Fin.ofNat L (u+v) = Fin.ofNat L u + Fin.ofNat L v := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_ofNat]
  exact Nat.add_mod _ _ _

theorem roll (h : Climb ℓ g c z L) (x : Fin L) :
    ∃ a ≤ chartCount ℓ.b, bottom ℓ ≤ (x - Fin.ofNat L (a*stepSize ℓ)).val ∧
      (x - Fin.ofNat L (a*stepSize ℓ)).val ≤ bottom ℓ + stepSize ℓ := by
  let r := x - Fin.ofNat L (bottom ℓ)
  let a := r.val / stepSize ℓ
  have h₁ := width_pos h
  have ht := Nat.mod_lt r.val (by omega : 0 < stepSize ℓ)
  have ha : a ≤ chartCount ℓ.b := by
    have he : a * stepSize ℓ ≤ r.val := Nat.div_mul_le_self _ _
    exact le_of_mul_le_mul_right (he.trans (r.isLt.le.trans (charts_cover h))) (by omega)
  have he : x - Fin.ofNat L (a*stepSize ℓ) = Fin.ofNat L (bottom ℓ + r.val % stepSize ℓ) := by
    rw [sub_eq_iff_eq_add,fin_sum,add_assoc,← fin_sum]
    have hx : r.val % stepSize ℓ + a*stepSize ℓ = r.val := by
      rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
    have hv : Fin.ofNat L r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    rw [hx,hv]
    exact (add_sub_cancel _ _).symm
  refine ⟨a,ha,?_⟩
  rw [he,Fin.val_ofNat,Nat.mod_eq_of_lt (by have := bottom_room h; omega)]
  omega

theorem choose_chart (h : Climb ℓ g c z L) (hs : strip ℓ i s) :
    ∃ a ≤ chartCount ℓ.b, middle ℓ s (sh L ℓ i a) := by
  obtain ⟨a,ha,hx⟩ := roll h (s i)
  refine ⟨a,ha,fun j => ?_⟩
  by_cases hj : j = i
  · subst j; simpa only [sh,offset,wrap,Pi.sub_apply,ite_true] using hx
  simpa [sh,offset,wrap,hj] using hs j hj

omit [NeZero L] in
theorem middle.pad (h : Climb ℓ g c z L) (hs : middle ℓ s δ) :
    cushioned (stepSize ℓ) δ s := by
  intro j
  have := bottom_room h
  have := hs j
  unfold bottom at *
  omega

omit [NeZero L] in
theorem middle.inside (h : Climb ℓ g c z L) (ho : ℓ.o = fun _ => 2)
    (hs : middle ℓ s δ) (hx : Near (stepSize ℓ / 2) (coords (s-δ)) x) :
    parent H x ∈ ℓ.blocks := by
  apply Layout.plot_bottom.mp
  apply cube_mem.mpr
  intro j
  have := (step_fits h).1
  have := width_pos h
  have he := hs j
  have ht := hx j
  unfold bottom at he
  unfold coords at ht
  simp only [ho]
  omega

end Passage
end Mott.Wind
