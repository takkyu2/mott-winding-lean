module

public import Winding.Circuit
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Determinant of a weighted transition permutation over a commutative ring -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α R : Type} [Fintype α] [CommRing R] {f : Perm α} {w : α → R} {A : Finset α}

def transition (f : Perm α) (w : α → R) : Matrix α α R :=
  Matrix.of fun x y => (if x = y then 1 else 0) - (if f x = y then w x else 0)

def factors (f : Perm α) (w : α → R) : R :=
  ∏ A ∈ loops f, (1 - ∏ x ∈ A, w x)

theorem det_col_zero (M : Matrix α α R) (u : α → R) (x : α) (hu : u x = 1)
    (hz : ∀ y, ∑ j, u j * M y j = 0) : M.det = 0 := by
  have ht := det_updateCol_sum M x u
  rw [hu,one_smul] at ht
  rw [← ht]
  exact det_eq_zero_of_column_eq_zero x fun y => by
    simpa only [updateCol_self,smul_eq_mul] using hz y

theorem det_row_zero (M : Matrix α α R) [Nonempty α] (hz : ∀ y, ∑ j, M j y = 0) :
    M.det = 0 := by
  rw [← det_transpose]
  exact det_col_zero Mᵀ (fun _ => 1) (Classical.arbitrary α) rfl
    (fun y => by simp only [one_mul,transpose_apply,hz])

theorem det_has_loop (ha : A ∈ loops f) (hw : ∀ x ∈ A, w x = 1) :
    (transition f w).det = 0 := by
  obtain ⟨x,_,he⟩ := mem_image.mp ha
  have hx : x ∈ A := he ▸ own _ _
  refine det_col_zero _ (fun y => if y ∈ A then 1 else 0) x (ite_eq_left hx) ?_
  intro y
  simp only [transition,of_apply,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true,loop_closed ha]
  by_cases hy : y ∈ A
  · simp [hy,hw y hy]
  simp [hy]

theorem det_broken (h : ∀ A ∈ loops f, ∃ x ∈ A, w x = 0) :
    (transition f w).det = 1 := by
  have he {x : α} (hx : f x = x) : w x = 0 := by
    obtain ⟨z,hz,hz'⟩ := h _ (listed f x)
    have h' := follow (A := fun z => z = x) rfl (mem_loop.mp hz) (fun z h => h.symm ▸ hx)
    exact h' ▸ hz'
  rw [← det_transpose,det_apply]
  refine (sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hn
    suffices ht : ∏ i, transition f w i (σ i) = 0 by
      simp only [transpose_apply,ht,smul_zero]
    by_contra ht
    have hv (i) : transition f w i (σ i) ≠ 0 :=
      fun hi => ht (prod_eq_zero (mem_univ i) hi)
    have hu (i) (hi : σ i ≠ i) : f i = σ i ∧ w i ≠ 0 := by
      by_cases hf : f i = σ i
      · exact ⟨hf,fun hw => hv i (by simp [transition,hi.symm,hw])⟩
      exact (hv i (by simp [transition,hf,hi.symm])).elim
    obtain ⟨x,hx⟩ := not_forall.mp (mt Equiv.ext hn)
    obtain ⟨z,hz,hz'⟩ := h _ (listed f x)
    have hi (i) (hi : σ i ≠ i) : σ (f i) ≠ f i := by
      rw [(hu i hi).1]
      exact fun h' => hi (σ.injective h')
    exact (hu z (follow (A := fun i => σ i ≠ i) hx (mem_loop.mp hz) hi)).2 hz'
  · simp
  simp only [map_one,one_smul,transpose_apply,Perm.one_apply]
  refine prod_eq_one fun x _ => ?_
  by_cases hf : f x = x
  · simp [transition,hf,he hf]
  simp [transition,hf]

theorem det_boolean (f : Perm α) (hw : ∀ x, w x = 0 ∨ w x = 1) :
    (transition f w).det = factors f w := by
  by_cases h : ∀ A ∈ loops f, ∃ x ∈ A, w x = 0
  · rw [det_broken h]
    symm
    refine prod_eq_one fun A ha => ?_
    obtain ⟨x,hx,hh⟩ := h A ha
    rw [prod_eq_zero hx hh,sub_zero]
  push Not at h
  obtain ⟨A,ha,h⟩ := h
  have hu (x) (hx : x ∈ A) := (hw x).resolve_left (h _ hx)
  rw [det_has_loop ha hu]
  exact (prod_eq_zero ha (by rw [prod_eq_one hu,sub_self])).symm

end Mott.Wind.Probe
