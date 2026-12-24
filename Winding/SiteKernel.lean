module

public import Mott.MeshLaw

/-! # A labelled kernel for a parcel, extended by the identity off its sites

Intermediate states need not be injective.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}


structure Inside (R : Finset S) (f : S → S) : Prop where
  mem : ∀ s ∈ R, f s ∈ R
  fix : ∀ s ∉ R, f s = s

variable {f g : S → S} {π : Perm S}

omit [Fintype S] [DecidableEq S] in
theorem inside_id (R : Finset S) : Inside R id := ⟨fun _ hs => hs,fun _ _ => rfl⟩

omit [Fintype S] in
theorem inside_swap (hx : x ∈ R) (hy : y ∈ R) : Inside R (swap x y : Perm S) where
  mem s hs := by
    by_cases h : s = x
    · simpa only [h,swap_apply_left] using hy
    by_cases h' : s = y
    · simpa only [h',swap_apply_right] using hx
    rwa [swap_apply_of_ne_of_ne h h']
  fix s hs := swap_apply_of_ne_of_ne (fun h => hs (h.symm ▸ hx)) (fun h => hs (h.symm ▸ hy))

omit [Fintype S] [DecidableEq S] in
theorem Inside.comp (hg : Inside R g) (hf : Inside R f) : Inside R (g ∘ f) :=
  ⟨fun s hs => hg.mem _ (hf.mem s hs),fun s hs => by rw [Function.comp_apply,hf.fix s hs,hg.fix s hs]⟩

omit [Fintype S] [DecidableEq S] in
theorem Inside.back (hp : Inside R π) (hx : x ∈ R) : π.symm x ∈ R := by
  by_contra h
  exact h ((show π.symm x = x from (hp.fix _ h).symm.trans (apply_symm_apply π x)).symm ▸ hx)

def count (f : S → S) (x : S) : ℕ := ∑ s, if f s = x then 1 else 0

def onsite (R : Finset S) (h : ℝ) (f : S → S) :=
  ∑ x ∈ R, atom h (count f x)

def K (R : Finset S) (h t : ℝ) (B : Matrix S S ℝ) : Matrix (S → S) (S → S) ℝ :=
  Matrix.of fun f g => if Inside R g then
    Real.exp (-t*onsite R h f) * ∏ s ∈ R, leg B t (f s) (g s) else 0

theorem K_nonneg (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (R : Finset S) (h : ℝ) (f g : S → S) :
    0 ≤ K R h t B f g := by
  rw [K,of_apply]
  split
  · exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => leg_nonneg hb ht _ _)
  exact le_rfl

theorem count_perm (π : Perm S) (x : S) : count π x = 1 := by
  rw [count,Equiv.sum_comp π (fun s => if s = x then (1:ℕ) else 0)]
  simp

theorem onsite_perm (R : Finset S) (h : ℝ) (π : Perm S) : onsite R h π = 0 := by
  simp [onsite,count_perm]

theorem onsite_id (R : Finset S) (h : ℝ) : onsite R h id = 0 :=
  onsite_perm R h (1:Perm S)

theorem rest (hf : Inside R f) (hd : ∀ x, B x x = 0) (h t : ℝ) :
    K R h t B f f = Real.exp (-t*onsite R h f) := by
  simp [K,hf,leg,hd]

theorem perm_rest (hp : Inside R π) (hd : ∀ x, B x x = 0) (h t : ℝ) :
    K R h t B π π = 1 := by rw [rest hp hd,onsite_perm,mul_zero,Real.exp_zero]

def spike (π : Perm S) (x y : S) : S → S :=
  fun s => if π s = x then y else π s

omit [Fintype S] in
theorem inside_spike (hp : Inside R π) (hx : x ∈ R) (hy : y ∈ R) :
    Inside R (spike π x y) where
  mem s hs := by unfold spike; split; exact hy; exact hp.mem _ hs
  fix s hs := by rw [spike,hp.fix s hs,ite_eq_right (fun he : s = x => hs (he.symm ▸ hx))]

theorem count_spike (π : Perm S) (x y v : S) :
    count (spike π x y) v + (if x = v then 1 else 0) =
      1 + (if y = v then 1 else 0) := by
  have he (s : S) :
      (if spike π x y s = v then 1 else 0) +
        (if π s = x then (if x = v then 1 else 0) else 0) =
      (if π s = v then 1 else 0) +
        (if π s = x then (if y = v then 1 else 0) else 0) := by
    by_cases ha : π s = x <;> simp [spike,ha,add_comm]
  have hg (n : ℕ) : (∑ s, if π s = x then n else 0) = n := by
    rw [Equiv.sum_comp π (fun s => if s = x then n else 0)]
    simp
  have h := sum_congr (s₁ := univ) rfl (fun s _ => he s)
  rw [sum_add_distrib,sum_add_distrib,hg,hg,← count,← count,count_perm] at h
  exact h

theorem onsite_spike (π : Perm S) (hx : x ∈ R) (hy : y ∈ R) (hn : x ≠ y) (h : ℝ) :
    onsite R h (spike π x y) = 1 := by
  have hu : ({x,y} : Finset S) ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
  rw [onsite,← sum_subset hu,sum_pair hn]
  · have he := count_spike π x y x
    have hf := count_spike π x y y
    simp only [hn,hn.symm,ite_false,ite_true] at he hf
    rw [show count (spike π x y) x = 0 by omega,show count (spike π x y) y = 2 by omega]
    norm_num [atom]
  intro v _ hv
  have he := count_spike π x y v
  simp only [mem_insert,mem_singleton,not_or] at hv
  simp only [Ne.symm hv.1,Ne.symm hv.2,ite_false,add_zero] at he
  rw [he,atom_one]

end Mott.Wind.Exchange
