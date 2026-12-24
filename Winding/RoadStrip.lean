module

public import Winding.RoadCharge
public import Winding.ParallelSlices

/-! # Auxiliary jumps of four box widths and the physical height profile -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Road
open Probe BoxGrid Chime Atlas Passage
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι]
  {L H g c z n k : ℕ} [NeZero L] {ℓ : Layout H} {i : Axis}
  {x y s t : Site L} {Q : Finset α → Site L → ℕ} {J C K : ℝ}
  {T A : Finset α} {u : ℕ → Site L}


def jump (ℓ : Layout H) (i : Axis) (x y : Site L) :=
  Passage.strip ℓ i x ∧ Passage.strip ℓ i y ∧ separation x y ≤ 4*H

def target (ℓ : Layout H) (i : Axis) (x : Site L) :=
  min (stepSize ℓ/4) ((x (transverse i)).val - (bottom ℓ + stepSize ℓ/4))

def scale (H : ℕ) := 128*H

def allowance (ℓ : Layout H) : ℝ := (stepSize ℓ:ℝ)/(1024*H)

def profile (ℓ : Layout H) (i : Axis) (Q : Finset α → Site L → ℕ) :=
  height (jump ℓ i) Q (target ℓ i) (scale H)

def duty (ℓ : Layout H) (i : Axis) (Q : Finset α → Site L → ℕ) (K : ℝ) :=
  dimmer (jump ℓ i) Q (allowance ℓ) (K*Fintype.card (Site L))

omit [NeZero L] in
theorem allowed (ℓ : Layout H) : 0 ≤ allowance ℓ := by unfold allowance; positivity

omit [Fintype α] [NeZero L] in
theorem profile_zero (hx : (x (transverse i)).val = bottom ℓ) :
    profile ℓ i Q T x = 0 := by
  have ht : target ℓ i x = 0 := by unfold target; omega
  have hv := ceiling (jump ℓ i) (Q T) (target ℓ i) (scale H) x
  rw [ht] at hv
  rw [profile,height,Nat.eq_zero_of_le_zero hv,Nat.cast_zero]

omit [NeZero L] in
theorem target_mild (h : Climb ℓ g c z L) (i : Axis) :
    mild (jump (L := L) ℓ i) (target ℓ i) (scale H) := by
  rintro x y ⟨hx,hy,hd⟩
  have h₁ := (ring_le _ _ (transverse i)).trans hd
  have hx' := hx _ (transverse_ne i)
  have hy' := hy _ (transverse_ne i)
  have := bottom_room h
  have := width_min h
  unfold ringSep Nat.dist at h₁
  unfold target scale
  omega

omit [NeZero L] in
theorem Reduced.spread (hu : Reduced (jump ℓ i) u n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    separation (u a) (u b) ≤ 4*H*(b-a) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    refine (sep_triangle _ (u b) _).trans ((Nat.add_le_add (ih (by omega))
      (hu.moves b hb).2.2).trans_eq ?_)
    rw [Nat.succ_sub h,Nat.mul_succ]

omit [Fintype α] [NeZero L] in
theorem profile_upper (h : Climb ℓ g c z L) (hk : 0 ≤ K)
    (ht : duty ℓ i Q K T ≠ 0)
    (hx : (x (transverse i)).val = bottom ℓ + stepSize ℓ) :
    profile ℓ i Q T x = ((stepSize ℓ/4:ℕ):ℝ) := by
  unfold profile height
  suffices level (jump ℓ i) (Q T) (target ℓ i) (scale H) x = stepSize ℓ / 4 by rw [this]
  apply le_antisymm ((ceiling (jump ℓ i) (Q T) (target ℓ i) (scale H) x).trans (min_le_left _ _))
  by_contra! hsmall
  obtain ⟨u,n,hu,hr,he⟩ := route (jump ℓ i) (Q T) (target ℓ i) (scale H) x
  have hd := hr.spread (Nat.zero_le n) le_rfl
  rw [hu,Nat.sub_zero] at hd
  have hw := (ring_le _ _ (transverse i)).trans hd
  have hh := local_limit (allowed ℓ) (mul_nonneg hk (Nat.cast_nonneg _)) ht hr
  have hv : (0:ℝ) < 1024*H := mul_pos (by norm_num) (Nat.cast_pos.mpr ℓ.width)
  rw [allowance,tolls,← sub_le_iff_le_add',le_div_iff₀ hv] at hh
  have hn : 64*H*n ≤ 1024*H*toll (Q T) u n + stepSize ℓ := by
    have hn' : 64*(H:ℝ)*n ≤ 1024*H*(toll (Q T) u n:ℝ) + stepSize ℓ := by linarith only [hh]
    exact_mod_cast hn'
  rw [he] at hsmall
  have hi : 64*H*n = 16*(4*H*n) := by ring
  have hj : 1024*H*toll (Q T) u n = 8*(128*H*toll (Q T) u n) := by ring
  have := bottom_room h
  unfold scale target at hsmall
  unfold ringSep Nat.dist at hw
  omega

end Mott.Wind.Road
