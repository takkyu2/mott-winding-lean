module

public import Winding.AxisTour

/-! # Independent three-dimensional winding adjustments on distinct permutation cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {r B β U t : ℝ} {x y : Named L} {v w : List (Hop L)}

theorem loop_concat (hv : legal x v) (he : endpoint x v = x)
    (hw : legal x w) (hf : endpoint x w = x) :
    legal x (v ++ w) ∧ endpoint x (v ++ w) = x :=
  ⟨concatenate hv (by rwa [he]),by rwa [end_append,he]⟩

variable [NeZero L]

theorem vector_tours (x : Named L) (a : Particle L) (k : Axis → ℤ) :
    ∃ v : List (Hop L), legal x v ∧ endpoint x v = x ∧
      ∀ j A, net v j A = if a ∈ A then (L:ℤ)*k j else 0 := by
  obtain ⟨u,hu,he,hm⟩ := tours x a 0 (k 0)
  obtain ⟨v,hv,hf,hn⟩ := tours x a 1 (k 1)
  obtain ⟨w,hw,hg,hq⟩ := tours x a 2 (k 2)
  obtain ⟨ht,hy⟩ := loop_concat hu he hv hf
  obtain ⟨hs,hz⟩ := loop_concat ht hy hw hg
  refine ⟨u ++ v ++ w,hs,hz,fun j A => ?_⟩
  rw [net_append,net_append,hm,hn,hq]
  fin_cases j <;> simp

theorem set_tours (x : Named L) (σ : Wiring (L^3))
    (k : Finset (Particle L) → Axis → ℤ) {S : Finset (Finset (Particle L))}
    (hs : S ⊆ cycles σ) :
    ∃ v : List (Hop L), legal x v ∧ endpoint x v = x ∧
      ∀ A ∈ cycles σ, ∀ i, net v i A = if A ∈ S then (L:ℤ)*k A i else 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],trivial,rfl,fun A _ _ => by simp [net]⟩
  | @insert C S hc ih =>
    have hz := hs (mem_insert_self C S)
    obtain ⟨a,_,ha⟩ := mem_image.mp hz
    obtain ⟨v,hv,he,hn⟩ := ih (fun _ hj => hs (mem_insert_of_mem hj))
    obtain ⟨w,hw,hf,hm⟩ := vector_tours x a (k C)
    obtain ⟨ht,hy⟩ := loop_concat hv he hw hf
    refine ⟨v ++ w,ht,hy,fun A hA i => ?_⟩
    have h : a ∈ A ↔ C = A := by
      conv_lhs => rw [← fiber hA]
      simp [ha]
    rw [net_append,hn A hA,hm]
    by_cases h' : C = A
    · subst A
      simp [h,hc]
    simp [h,h',Ne.symm h']

theorem cycle_tours (x : Named L) (σ : Wiring (L^3)) (k : Finset (Particle L) → Axis → ℤ) :
    ∃ v : List (Hop L), legal x v ∧ endpoint x v = x ∧
      ∀ A ∈ cycles σ, ∀ i, net v i A = (L:ℤ)*k A i := by
  obtain ⟨v,hv,he,h⟩ := set_tours x σ k (Subset.refl _)
  exact ⟨v,hv,he,fun A ha i => by rw [h A ha,ite_eq_left ha]⟩

end Mott.Wind.Time
