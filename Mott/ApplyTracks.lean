module

public import Mott.Parcel

/-! # Simultaneous trajectory and seam changes. Only columns based at the two ends move. -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

namespace Parcel
variable {D E : Parcel S} {d e : PathsIn S T} {z : Strip S p T} {i : Fin p}

def patch (D : Parcel S) (d : PathsIn S T) (j : Fin T) (x : S) : Perm S :=
  if x = D.left then swap x (d.1 j)
  else if x = D.right then swap x (d.2 j) else 1

def put (D : Parcel S) (d : PathsIn S T) (z : Strip S p T) : Strip S p T :=
  (D.act z.1,fun j i => D.patch d j (place z.1.1 i) (z.2 j i))

def column (z : Strip S p T) (i : Fin p) := fun j => z.2 j i

def Quiet (D : Parcel S) (z : Strip S p T) :=
  ∀ i, D.Ends (place z.1.1 i) → column z i = fun _ => place z.1.1 i

@[simp] theorem put_occ (D : Parcel S) (d : PathsIn S T) (z : Strip S p T) :
    (D.put d z).1.1 = z.1.1 := rfl

omit [Fintype S] in
theorem patch_rev (D : Parcel S) (d : PathsIn S T) (j : Fin T) (x : S) :
    Function.Involutive (D.patch d j x) := by
  intro y
  unfold patch; split_ifs <;> simp

omit [Fintype S] in
theorem patch_same (hx : ¬ D.Ends x) (d : PathsIn S T) (j : Fin T) :
    D.patch d j x = 1 := by
  rw [patch,ite_eq_right (fun h => hx (.inl h)),ite_eq_right (fun h => hx (.inr h))]

theorem put_rev (D : Parcel S) (d : PathsIn S T) : Function.Involutive (D.put (p := p) d) := by
  intro z
  refine Prod.ext (D.act_rev z.1) ?_
  funext j i
  exact D.patch_rev d j _ _

theorem put_commute (h : Disjoint D.region E.region) (d e : PathsIn S T) :
    Function.Commute (D.put (p := p) d) (E.put e) := by
  intro z
  refine Prod.ext (act_commute h z.1) ?_
  funext j i
  by_cases hi : D.Ends (place z.1.1 i)
  · have hn : ¬E.Ends (place z.1.1 i) := fun he =>
      disjoint_left.mp h (contained hi) (contained he)
    simp only [put,act,patch_same hn,Perm.one_apply]
  simp only [put,act,patch_same hi,Perm.one_apply]

theorem column_same (hi : ¬D.Ends (place z.1.1 i)) (d : PathsIn S T) :
    column (D.put d z) i = column z i := by
  funext j
  change D.patch d j (place z.1.1 i) (z.2 j i) = _
  rw [patch_same hi]; rfl

theorem quiet_iff (h : Disjoint D.region E.region) (d : PathsIn S T) (z : Strip S p T) :
    E.Quiet (D.put d z) ↔ E.Quiet z := by
  have he (i) (hi : E.Ends (place z.1.1 i)) : column (D.put d z) i = column z i :=
    column_same (fun hc => disjoint_left.mp h (contained hc) (contained hi)) d
  simp only [Quiet,put_occ]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [he _ hi]

theorem Quiet.first_column (hq : D.Quiet z) (ha : D.Active z.1.1) (d : PathsIn S T) :
    column (D.put d z) (resident z.1.1 D.left) = d.1 := by
  have hi := place_resident ha.1
  have hh := hq _ (.inl hi)
  funext j
  change D.patch _ _ _ (column z _ j) = _
  rw [hh,hi,patch,ite_eq_left rfl,swap_apply_left]

theorem Quiet.second_column (hq : D.Quiet z) (ha : D.Active z.1.1) (d : PathsIn S T) :
    column (D.put d z) (resident z.1.1 D.right) = d.2 := by
  have hi := place_resident ha.2.1
  have hh := hq _ (.inr hi)
  funext j
  change D.patch _ _ _ (column z _ j) = _
  rw [hh,hi,patch,ite_eq_right ha.2.2.symm,ite_eq_left rfl,swap_apply_left]

theorem put_unique (ha : D.Active z.1.1) (hd : D.Quiet (D.put d z)) (he : D.Quiet (D.put e z)) :
    d = e := by
  have h₁ (f : PathsIn S T) (hf : D.Quiet (D.put f z)) : column z (resident z.1.1 D.left) = f.1 := by
    simpa only [put_rev D f z,put_occ] using hf.first_column ha f
  have h₂ (f : PathsIn S T) (hf : D.Quiet (D.put f z)) : column z (resident z.1.1 D.right) = f.2 := by
    simpa only [put_rev D f z,put_occ] using hf.second_column ha f
  exact Prod.ext ((h₁ d hd).symm.trans (h₁ e he)) ((h₂ d hd).symm.trans (h₂ e he))

omit [DecidableEq S] [NeZero p] in
theorem finish_column (z : Strip S p T) (i : Fin p) :
    Steps.finish (place z.1.1) z.2 i = Steps.finish (place z.1.1 i) (column z i) :=
  Steps.at_map (fun v => v i) (place z.1.1) z.2 _

theorem finish_put (ha : D.Active z.1.1) (hq : D.Quiet z) (hd : d ∈ D.menu T) :
    Steps.finish (place z.1.1) (D.put d z).2 = Steps.finish (place z.1.1) z.2 ∘ D.op z.1.1 := by
  funext i
  rw [← put_occ D d z,finish_column,put_occ,Function.comp_apply,finish_column z]
  by_cases hi : D.Ends (place z.1.1 i)
  · rcases hi with hi|hi
    · rw [(resident_place ha.1).mp hi,hq.first_column ha d,place_resident ha.1,
        (mem_menu.mp hd).1.2,op,ite_eq_left ha,swap_apply_left,
        hq _ (.inr (place_resident ha.2.1)),place_resident ha.2.1,Steps.finish,Steps.at_const]
    rw [(resident_place ha.2.1).mp hi,hq.second_column ha d,place_resident ha.2.1,
      (mem_menu.mp hd).2.2,op,ite_eq_left ha,swap_apply_right,
      hq _ (.inl (place_resident ha.1)),place_resident ha.1,Steps.finish,Steps.at_const]
  rw [column_same hi,op_same hi]

end Parcel
end Mott
