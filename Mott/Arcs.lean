module

public import Mott.Cycles

/-! # Cutting a fixed permutation at a set of pins
The segment from a pin contains the starting port and stops just before the next pin. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {α : Type} {f g : Perm α} {P T E : Finset α} {i j x y a b : α}


/-- Membership in the half-open segment of i. -/
inductive Arc (f : Perm α) (P : Finset α) (i : α) : α → Prop
  | start (hi : i ∈ P) : Arc f P i i
  | pass {x : α} (h : Arc f P i x) (hn : f x ∉ P) : Arc f P i (f x)

/-- j is the first subsequent pin after i, allowing a full turn back to i. -/
def Arrival (f : Perm α) (P : Finset α) (i j : α) :=
  j ∈ P ∧ Arc f P i (f.symm j)

def Live (f : Perm α) (P : Finset α) (x : α) :=
  ∃ p ∈ P, f.SameCycle p x

theorem Arc.mem (h : Arc f P i x) : i ∈ P := by
  induction h with
  | start hi => exact hi
  | pass _ _ ih => exact ih

theorem Arc.stop (h : Arc f P i x) (hx : x ∈ P) : i = x := by
  cases h with
  | start => rfl
  | pass _ he => exact (he hx).elim

theorem Arc.same (h : Arc f P i x) : f.SameCycle i x := by
  induction h with
  | start => exact .rfl
  | pass _ _ ih => exact Perm.sameCycle_apply_right.mpr ih

theorem Arc.live (h : Arc f P i x) : Live f P x := ⟨_,h.mem,h.same⟩

theorem Arc.back (h : Arc f P i (f x)) (hn : f x ∉ P) : Arc f P i x := by
  generalize he : f x = y at h hn
  cases h with
  | start hi => exact (hn hi).elim
  | pass h _ => rwa [f.injective he]

theorem Arc.unique (h : Arc f P i x) (h' : Arc f P j x) : i = j := by
  induction h with
  | start hi => exact (h'.stop hi).symm
  | pass _ hn ih => exact ih (h'.back hn)

theorem Arc.reverse (h : Arc f P i x) (h' : Arc f.symm P j (f x)) :
    Arc f.symm P j (f i) := by
  induction h with
  | start _ => exact h'
  | @pass x h hn ih =>
    have he : f.symm (f (f x)) = f x := f.symm_apply_apply _
    apply ih
    simpa only [he] using h'.pass (by rwa [he])

theorem Arrival.flip (h : Arrival f P i j) : Arrival f.symm P j i := by
  refine ⟨h.2.mem,h.2.reverse ?_⟩
  rw [apply_symm_apply]
  exact .start h.1

theorem Arrival.same (h : Arrival f P i j) : f.SameCycle i j :=
  Perm.sameCycle_symm_apply_right.mp h.2.same

theorem Arrival.unique (h : Arrival f P i j) (h' : Arrival f P i x) : j = x :=
  h.flip.2.unique h'.flip.2

theorem Arc.transfer (h : Arc f P i x)
    (he : ∀ y, Arc f P i y → f y = g y) : Arc g P i x := by
  induction h with
  | start hi => exact .start hi
  | @pass y hy hn ih =>
    rw [he y hy] at hn ⊢
    exact ih.pass hn

theorem Arrival.transfer (h : Arrival f P i j)
    (he : ∀ y, Arc f P i y → f y = g y) : Arrival g P i j := by
  have h' : f.symm j = g.symm j := by
    apply g.injective
    rw [← he _ h.2,apply_symm_apply,apply_symm_apply]
  exact ⟨h.1, h' ▸ h.2.transfer he⟩

variable [Finite α]

theorem follow {A : α → Prop} (ha : A x) (h : f.SameCycle x y)
    (hs : ∀ z, A z → A (f z)) : A y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ha
  | succ n ih => rw [pow_succ',Perm.mul_apply]; exact hs _ ih

theorem Live.arc (h : Live f P x) : ∃ i, Arc f P i x := by
  obtain ⟨p,hp,he⟩ := h
  refine follow (A := fun x => ∃ i, Arc f P i x) ⟨_,.start hp⟩ he ?_
  rintro y ⟨i,hi⟩
  by_cases hy : f y ∈ P
  · exact ⟨_,.start hy⟩
  exact ⟨i,hi.pass hy⟩

theorem hasArrival (hi : i ∈ P) (f : Perm α) : ∃ j, Arrival f P i j := by
  have hl : Live f.symm P (f i) :=
    ⟨i,hi, by rw [show f.symm = f⁻¹ from rfl,Perm.sameCycle_inv,
      Perm.sameCycle_apply_right]⟩
  obtain ⟨j,hj⟩ := hl.arc
  exact ⟨j, (show Arrival f.symm P j i from ⟨hi,hj⟩).flip⟩

def nextAt (f : Perm α) (P : Finset α) (x : α) :=
  if hx : x ∈ P then (hasArrival hx f).choose else x

theorem arrival_next (f : Perm α) (hx : x ∈ P) : Arrival f P x (nextAt f P x) := by
  rw [nextAt,dite_eq_left hx]
  exact (hasArrival hx f).choose_spec

theorem nextAt_inv (f : Perm α) (P : Finset α) (x : α) :
    nextAt f.symm P (nextAt f P x) = x := by
  by_cases hx : x ∈ P
  · have h := arrival_next f hx
    exact (arrival_next _ h.1).unique h.flip
  simp [nextAt,hx]

def nextPin (f : Perm α) (P : Finset α) : Perm α where
  toFun := nextAt f P
  invFun := nextAt f.symm P
  left_inv := nextAt_inv _ _
  right_inv := nextAt_inv f.symm _

theorem next_arrival (f : Perm α) (hi : i ∈ P) : Arrival f P i (nextPin f P i) :=
  arrival_next _ hi

theorem next_mem (f : Perm α) (hi : i ∈ P) : nextPin f P i ∈ P :=
  (next_arrival f hi).1

theorem next_same (f : Perm α) (P : Finset α) (i : α) : f.SameCycle i (nextPin f P i) := by
  by_cases hi : i ∈ P
  · exact (next_arrival _ hi).same
  change f.SameCycle i (nextAt f P i)
  rw [nextAt,dite_eq_right hi]

theorem next_transfer (hi : i ∈ P) (he : ∀ y, Arc f P i y → f y = g y) :
    nextPin f P i = nextPin g P i :=
  ((next_arrival _ hi).transfer he).unique (next_arrival _ hi)

end Mott
