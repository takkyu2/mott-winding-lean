module

public import Mott.Given
public import Mott.Switches

/-! # Currents on a fixed permutation cut at pins -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {α : Type} {f g : Perm α} {P T E : Finset α} {i j x y a b : α}


def sent (f : Perm α) (P T : Finset α) (x : α) :=
  flag (∃ i ∈ T, Arc f P i x)

def received (f : Perm α) (P T : Finset α) (x : α) :=
  sent f P T (f.symm x)

theorem Arc.sent_eq (h : Arc f P i x) (T : Finset α) : sent f P T x = flag (i ∈ T) := by
  refine congrArg flag (propext ⟨?_,fun hi => ⟨i,hi,h⟩⟩)
  rintro ⟨j,hj,he⟩
  exact h.unique he ▸ hj

theorem sent_pin (hx : x ∈ P) (f : Perm α) (T : Finset α) :
    sent f P T x = flag (x ∈ T) := (Arc.start hx).sent_eq T

theorem sent_dead (hx : ¬ Live f P x) (T : Finset α) : sent f P T x = 0 := by
  refine flag_zero ?_
  rintro ⟨_,_,h⟩; exact hx h.live

theorem relay (hx : x ∉ P) (f : Perm α) (T : Finset α) : received f P T x = sent f P T x := by
  obtain ⟨y,rfl⟩ := f.surjective x
  rw [received,symm_apply_apply]
  refine congrArg flag (propext ⟨?_,?_⟩)
  · rintro ⟨i,hi,h⟩; exact ⟨i,hi,h.pass hx⟩
  rintro ⟨i,hi,h⟩; exact ⟨i,hi,h.back hx⟩

theorem received_eq (h : f x = y) (P T : Finset α) : received f P T y = sent f P T x := by
  subst y; rw [received,symm_apply_apply]

theorem flag_unit (a : Prop) : flag a ∈ Set.Icc (0:ℝ) 1 := by
  unfold flag; split <;> simp

variable [Finite α]

theorem received_pin (hx : x ∈ P) (f : Perm α) (T : Finset α) :
    received f P T x = flag ((nextPin f P).symm x ∈ T) := by
  have hi : (nextPin f P).symm x ∈ P := next_mem f.symm hx
  have h := next_arrival f hi
  rw [apply_symm_apply] at h
  exact h.2.sent_eq T

variable [DecidableEq α]

def returns (f : Perm α) (P T : Finset α) := (T.filter (fun x => nextPin f P x ∈ T)).card

theorem returns_eq (f : Perm α) (P T : Finset α) :
    (returns f P T : ℝ) = ∑ i ∈ T, flag (nextPin f P i ∈ T) := by
  rw [returns,← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases h : nextPin f P i ∈ T <;> simp [flag,h]

theorem returns_in (f : Perm α) (ht : T ⊆ P) :
    (returns f P T : ℝ) = ∑ i ∈ T, received f P T i := by
  rw [returns_eq]
  have he (i) (hi : i ∈ T) : received f P T i =
      if i ∈ (T.image (nextPin f P)) then (1:ℝ) else 0 := by
    rw [received_pin (ht hi)]
    have hh : i ∈ T.image (nextPin f P) ↔ (nextPin f P).symm i ∈ T := by
      rw [mem_image]
      constructor
      · rintro ⟨j,hj,rfl⟩; rwa [symm_apply_apply]
      exact fun h => ⟨_,h,apply_symm_apply _ _⟩
    by_cases h : (nextPin f P).symm i ∈ T <;> simp [hh,flag,h]
  rw [sum_congr rfl he,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
  have h1 := sum_image (s := T) (f := fun i => flag (i ∈ T))
    (nextPin f P).injective.injOn
  rw [← h1]
  have ha (i) : flag (i ∈ T) = if i ∈ T then (1:ℝ) else 0 := by
    by_cases h : i ∈ T <;> simp [flag,h]
  simp only [ha,← sum_filter,filter_mem_eq_inter,inter_comm T,sum_const,nsmul_eq_mul,mul_one]

end Mott
