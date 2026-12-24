module

public import Winding.PlacePath

/-! # Exact factorization of the local and external action -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}

variable [NeZero p] {w : Occ S p} {f g : S → S} {l m : Config S p}
  {d : Path S T}


theorem over_places (hu : ∀ x ∈ R, number w x = 1) (b : S → ℕ) :
    ∑ i, (if place w i ∈ R then b (place w i) else 0) = ∑ s ∈ R, b s := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => place w i) (fun _ h => (mem_filter.mp h).2) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j _ he
    have h := hu _ (mem_filter.mp hi).2
    exact ((resident_place h).mp rfl).trans ((resident_place h).mp he.symm).symm
  intro s hs
  have h := place_resident (hu s hs)
  exact ⟨resident w s,mem_filter.mpr ⟨mem_univ _,h.symm ▸ hs⟩,h⟩

theorem mul_places (hu : ∀ x ∈ R, number w x = 1) (b : S → ℝ) :
    ∏ i, (if place w i ∈ R then b (place w i) else 1) = ∏ s ∈ R, b s := by
  rw [← prod_filter]
  refine prod_bij (fun i _ => place w i) (fun _ h => (mem_filter.mp h).2) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j _ he
    have h := hu _ (mem_filter.mp hi).2
    exact ((resident_place h).mp rfl).trans ((resident_place h).mp he.symm).symm
  intro s hs
  have h := place_resident (hu s hs)
  exact ⟨resident w s,mem_filter.mpr ⟨mem_univ _,h.symm ▸ hs⟩,h⟩

theorem local_count (hu : ∀ x ∈ R, number w x = 1) (hl : Frozen R w l)
    (hf : Inside R f) (hx : x ∈ R) :
    number (occupation (applySites w f l)) x = count f x := by
  rw [number_eq_sum,count]
  have he (s : S) (hs : s ∉ R) : f s ≠ x :=
    fun h => hs (((hf.fix s hs).symm.trans h).symm ▸ hx)
  rw [← sum_subset (subset_univ R) (f := fun s => if f s = x then (1:ℕ) else 0)
    (fun s _ hs => ite_eq_right (he s hs)),← over_places hu]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : place w i ∈ R
  · rw [hl.inside hi,ite_eq_left hi]
  rw [apply_out hf hi,ite_eq_right hi,ite_eq_right
    (show l i ≠ x from fun h => hi (((hl _ _ hx).mp h).symm ▸ hx))]

theorem local_energy (hu : ∀ x ∈ R, number w x = 1) (hl : Frozen R w l)
    (hf : Inside R f) (h : ℝ) :
    diagonalEnergy h (occupation (applySites w f l)) =
      onsite R h f + diagonalEnergy h (occupation l) := by
  rw [← sub_eq_iff_eq_add,diagonalEnergy,diagonalEnergy,← sum_sub_distrib,onsite]
  symm
  refine (sum_congr (s₁ := R) rfl (g := fun x =>
    atom h (number (occupation (applySites w f l)) x) - atom h (number (occupation l) x))
      (fun x hx => ?_)).trans (sum_subset (subset_univ _) (fun x _ hx => ?_))
  · have hh : number (occupation l) x = number (occupation (place w)) x :=
      number_congr (fun i => hl i x hx)
    rw [local_count hu hl hf hx,hh,occupation_place,hu _ hx,atom_one,sub_zero]
  rw [number_congr (outside_eq hf hx l),sub_self]

theorem local_kinetic (hu : ∀ x ∈ R, number w x = 1) (hl : Frozen R w l) (hm : Frozen R w m)
    (hf : Inside R f) (hg : Inside R g) (hd : ∀ x, B x x = 0) (t : ℝ) :
    parallelStep p B t (applySites w f l) (applySites w g m) =
      (∏ s ∈ R, leg B t (f s) (g s)) * parallelStep p B t l m := by
  change ∏ i, leg B t (applySites w f l i) (applySites w g m i) =
    (∏ s ∈ R, leg B t (f s) (g s)) * ∏ i, leg B t (l i) (m i)
  rw [← mul_places hu,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : place w i ∈ R
  · rw [hl.inside hi,hm.inside hi,ite_eq_left hi,(hl i _ hi).mpr rfl,(hm i _ hi).mpr rfl]
    simp [leg,hd]
  rw [apply_out hf hi,apply_out hg hi,ite_eq_right hi,one_mul]

theorem local_slice (hu : ∀ x ∈ R, number w x = 1) (hl : Frozen R w l) (hm : Frozen R w m)
    (hf : Inside R f) (hg : Inside R g) (hd : ∀ x, B x x = 0) (h t : ℝ) :
    slice p h B t (applySites w f l) (applySites w g m) =
      K R h t B f g * slice p h B t l m := by
  rw [slice_apply,slice_apply,local_energy hu hl hf,local_kinetic hu hl hm hf hg hd,
    mul_add,Real.exp_add,K,of_apply,ite_eq_left hg]
  ring

end Mott.Wind.Exchange
