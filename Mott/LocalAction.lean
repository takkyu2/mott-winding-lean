module

public import Mott.TrackWeight

/-! # A rate observable depending only on the contents of one parcel -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

namespace Parcel
variable {D E : Parcel S} {d e : PathsIn S T} {z : Strip S p T} {i : Fin p}

def reset (D : Parcel S) (u : Occ S p) (f : Config S p) : Config S p :=
  fun i => if D.Ends (place u i) then place u i else f i

def Local (D : Parcel S) (h : ℝ) (f : Config S p) :=
  ∑ x ∈ D.region, atom h (number (occupation f) x)

def extra (D : Parcel S) (h : ℝ) (z : Strip S p T) :=
  ∑ j, (D.Local h (atSlot z j) - D.Local h (D.reset z.1.1 (atSlot z j)))

def load (D : Parcel S) (t : ℝ) (z : Strip S p T) :=
  t * ∑ j, ∑ x ∈ D.region, (number (occupation (atSlot z j)) x : ℝ)

theorem atSlot_same (hi : ¬D.Ends (place z.1.1 i)) (d : PathsIn S T) (j : Fin T) :
    atSlot (D.put d z) j i = atSlot z j i := by
  rw [atSlot_col,column_same hi,put_occ,atSlot_col]

theorem Quiet.reset (hq : D.Quiet z) (d : PathsIn S T) (j : Fin T) :
    D.reset z.1.1 (atSlot (D.put d z) j) = atSlot z j := by
  funext i
  rw [Parcel.reset]
  split
  next hi => rw [atSlot_col z,hq _ hi,Steps.start,Steps.at_const]
  next hi => exact atSlot_same hi d j

theorem patch_out (hd : d ∈ D.menu T) (hx : x ∉ D.region) (j : Fin T) (y : S) :
    D.patch d j y x = x := by
  unfold patch
  split
  next hy =>
    subst y
    exact swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ D.first))
      (fun h => hx (h.symm ▸ (mem_menu.mp hd).1.1 j))
  split
  next hy =>
    subst y
    exact swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ D.second))
      (fun h => hx (h.symm ▸ (mem_menu.mp hd).2.1 j))
  rfl

theorem same_out (hd : d ∈ D.menu T) (hx : x ∉ D.region) (z : Strip S p T)
    (j : Fin T) (i : Fin p) :
    atSlot (D.put d z) j i = x ↔ atSlot z j i = x := by
  unfold atSlot Steps.start
  generalize j.castSucc = k
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    change D.patch d k (place z.1.1 i) (z.2 k i) = x ↔ z.2 k i = x
    nth_rw 1 [← patch_out hd hx k (place z.1.1 i)]
    exact (D.patch d k _).injective.eq_iff

omit [NeZero p] in
theorem number_congr {f g : Config S p} (he : ∀ i, f i = x ↔ g i = x) :
    number (occupation f) x = number (occupation g) x := by
  simp only [number_eq_sum,he]

theorem load_same (h : Disjoint D.region E.region) (hd : d ∈ D.menu T)
    (t : ℝ) (z : Strip S p T) : E.load t (D.put d z) = E.load t z := by
  unfold load
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun x hx => ?_
  rw [number_congr (same_out hd (disjoint_right.mp h hx) z j)]

theorem extra_same (ha : Disjoint D.region E.region) (hd : d ∈ D.menu T)
    (h : ℝ) (z : Strip S p T) : E.extra h (D.put d z) = E.extra h z := by
  unfold extra Local
  refine sum_congr rfl fun j _ => congrArg₂ (· - ·) ?_ ?_
  · refine sum_congr rfl fun x hx => ?_
    rw [number_congr (same_out hd (disjoint_right.mp ha hx) z j)]
  refine sum_congr rfl fun x hx => congrArg (atom h) (number_congr fun i => ?_)
  rw [put_occ,reset,reset]
  split
  · rfl
  exact same_out hd (disjoint_right.mp ha hx) z j i

theorem extra_put (hq : D.Quiet z) (hd : d ∈ D.menu T) (h : ℝ) :
    D.extra h (D.put d z) = action h (D.put d z) - action h z := by
  rw [extra,action,action,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [put_occ,hq.reset,Local,Local,diagonalEnergy,diagonalEnergy,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  rw [number_congr (same_out hd hx z j),sub_self]

end Parcel
end Mott
