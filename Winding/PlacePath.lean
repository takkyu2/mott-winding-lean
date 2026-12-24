module

public import Winding.BlockMenu
public import Winding.Touch

/-! # Installing a site-labelled path in a parcel at time zero -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}

variable {w : Occ S p} {f : S → S} {g : Config S p} {i : Fin p} {d e : Path S T}

def Frozen (R : Finset S) (w : Occ S p) (g : Config S p) :=
  ∀ i, ∀ x ∈ R, g i = x ↔ place w i = x

def applySites (w : Occ S p) (f : S → S) (g : Config S p) : Config S p :=
  fun i => swap (place w i) (f (place w i)) (g i)

theorem Frozen.inside (hg : Frozen R w g) (hi : place w i ∈ R) (f : S → S) :
    applySites w f g i = f (place w i) := by
  rw [applySites,(hg i _ hi).mpr rfl,swap_apply_left]

theorem apply_out (hf : Inside R f) (hi : place w i ∉ R) (g : Config S p) :
    applySites w f g i = g i := by
  rw [applySites,hf.fix _ hi,swap_self]; rfl

theorem outside_eq (hf : Inside R f) (hx : x ∉ R) (g : Config S p) (i : Fin p) :
    applySites w f g i = x ↔ g i = x := by
  by_cases hi : place w i ∈ R
  · have he : swap (place w i) (f (place w i)) x = x :=
      swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ hi))
        (fun h => hx (h.symm ▸ hf.mem _ hi))
    rw [applySites]
    nth_rw 1 [← he]
    exact (swap (place w i) (f (place w i))).injective.eq_iff
  rw [apply_out hf hi]

omit [DecidableEq S] in
theorem Clean.at_step (hc : Clean R z) (j : Fin (T+1)) :
    Frozen R z.1.1 (Steps.atStep (place z.1.1) z.2 j) := by
  cases j using Fin.cases with
  | zero => exact fun i x _ => Iff.rfl
  | succ j => exact hc.2 j

variable [NeZero p]

def placePath (D : Parcel S) (d : Path S T) (z : Strip S p T) : Strip S p T :=
  (D.act z.1,fun j => applySites z.1.1 (d j) (z.2 j))

@[simp] theorem placePath_occ (D : Parcel S) (d : Path S T) (z : Strip S p T) :
    (placePath D d z).1.1 = z.1.1 := rfl

theorem placePath_rev (D : Parcel S) (d : Path S T) :
    Function.Involutive (placePath (p := p) D d) := by
  intro z
  refine Prod.ext (D.act_rev z.1) ?_
  funext j i
  simp only [placePath,act,applySites,swap_apply_self]

theorem placePath_step (D : Parcel S) (d : Path S T) (z : Strip S p T) (j : Fin (T+1)) :
    Steps.atStep (place z.1.1) (placePath D d z).2 j =
      applySites z.1.1 (Steps.atStep id d j) (Steps.atStep (place z.1.1) z.2 j) := by
  cases j using Fin.cases with
  | zero =>
    funext i
    simp [Steps.atStep,applySites]
  | succ j => rfl

theorem clean_iff (h : Disjoint D.region E.region) (hd : d ∈ paths D T) (z : Strip S p T) :
    Clean E.region (placePath D d z) ↔ Clean E.region z := by
  rw [Clean,Clean,placePath_occ]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun i =>
    forall_congr' fun x => forall_congr' fun hx => ?_
  rw [show (placePath D d z).2 j = applySites z.1.1 (d j) (z.2 j) from rfl,
    outside_eq ((in_paths.mp hd).1 j) (disjoint_right.mp h hx)]

theorem placePath_commute (h : Disjoint D.region E.region) (hd : d ∈ paths D T)
    (he : e ∈ paths E T) : Function.Commute (placePath (p := p) D d) (placePath E e) := by
  intro z
  refine Prod.ext (act_commute h z.1) ?_
  funext j i
  change applySites z.1.1 (d j) (applySites z.1.1 (e j) (z.2 j)) i =
    applySites z.1.1 (e j) (applySites z.1.1 (d j) (z.2 j)) i
  by_cases hi : place z.1.1 i ∈ D.region
  · have hn := disjoint_left.mp h hi
    simp only [applySites,((in_paths.mp he).1 j).fix _ hn,swap_self,refl_apply]
  simp only [applySites,((in_paths.mp hd).1 j).fix _ hi,swap_self,refl_apply]

theorem placePath_read (hc : Clean D.region z) (d : Path S T) (j : Fin T) (hx : x ∈ D.region) :
    (placePath D d z).2 j (resident z.1.1 x) = d j x := by
  have hi := place_resident (hc.1 x hx)
  change applySites z.1.1 (d j) (z.2 j) _ = _
  rw [Frozen.inside (hc.2 j) (by rwa [hi]),hi]

theorem placePath_unique (hd : d ∈ paths D T) (he : e ∈ paths D T)
    (h : Clean D.region (placePath D d z)) (h' : Clean D.region (placePath D e z)) : d = e := by
  funext j x
  by_cases hx : x ∈ D.region
  · have h₁ := placePath_read h d j hx
    have h₂ := placePath_read h' e j hx
    rw [placePath_rev D d z,placePath_occ] at h₁
    rw [placePath_rev D e z,placePath_occ] at h₂
    exact h₁.symm.trans h₂
  rw [((in_paths.mp hd).1 j).fix _ hx,((in_paths.mp he).1 j).fix _ hx]

theorem place_op (ha : D.Active w) (i : Fin p) :
    place w (D.op w i) = swap D.left D.right (place w i) := by
  by_cases h : place w i = D.left
  · rw [h,swap_apply_left,(resident_place ha.1).mp h,op,ite_eq_left ha,
      swap_apply_left,place_resident ha.2.1]
  by_cases k : place w i = D.right
  · rw [k,swap_apply_right,(resident_place ha.2.1).mp k,op,ite_eq_left ha,
      swap_apply_right,place_resident ha.1]
  rw [op_same (show ¬D.Ends (place w i) from not_or.mpr ⟨h,k⟩),swap_apply_of_ne_of_ne h k]

theorem finish_path (ha : D.Active z.1.1) (hc : Clean D.region z) (hd : d ∈ paths D T) :
    Steps.finish (place z.1.1) (placePath D d z).2 =
      Steps.finish (place z.1.1) z.2 ∘ D.op z.1.1 := by
  change Steps.atStep _ _ (Fin.last T) = _
  rw [placePath_step,(show Steps.atStep id d (Fin.last T) = ⇑(swap D.left D.right)
    from (in_paths.mp hd).2)]
  funext i
  rw [Function.comp_apply]
  by_cases hi : place z.1.1 i ∈ D.region
  · rw [Frozen.inside (hc.at_step _) hi,← place_op ha]
    exact ((hc.at_step (Fin.last T) _ _ (op_in hi)).mpr rfl).symm
  rw [apply_out (inside_swap D.first D.second) hi,op_out hi]
  rfl

end Mott.Wind.Exchange
