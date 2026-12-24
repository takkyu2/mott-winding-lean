module

public import Winding.TagMeasure
public import Winding.TagStatement
public import Winding.TagReflection

/-! # Cycle supports, signed winding and label sets transform together -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Tags
set_option synthInstance.maxSize 512

open Spec Time MeasureTheory
variable {L : ℕ} {U t β s δ b a p : ℝ} {i : Axis}
  {τ : Wiring (L^3)} {g : Perm (Site L)} {d : Perm (Edge L)}
  {x : Named L} {v : List (Hop L)} {z : Timed L} {q : Spec.Path L}
  {A P : Finset (Particle L)}

theorem image_mem (τ : Wiring (L^3)) (j : Particle L) (A : Finset (Particle L)) :
    τ j ∈ A.image τ ↔ j ∈ A := by simp

theorem image_inc (τ : Wiring (L^3)) (P A : Finset (Particle L)) :
    P.image τ ⊆ A.image τ ↔ P ⊆ A := by
  refine ⟨fun h j hj => (image_mem τ j A).mp (h (mem_image_of_mem _ hj)), fun h => image_mono τ h⟩

theorem image_inj (τ : Wiring (L^3)) :
    Function.Injective (fun A : Finset (Particle L) => A.image τ) := by
  intro A B h
  change A.image τ = B.image τ at h
  ext j
  rw [← image_mem τ j A,← image_mem τ j B,h]

theorem cycles_change (τ : Wiring (L^3)) (q : Spec.Path L) :
    cycles (τ * q.1 * τ⁻¹) =
      (cycles q.1).image (fun A => A.image τ) := by
  have ho (j : Particle L) : (orbit q.1 j).image τ = orbit (τ * q.1 * τ⁻¹) (τ j) := by
    ext k
    obtain ⟨k,rfl⟩ := τ.surjective k
    simp [orbit,Perm.sameCycle_conj]
  ext B
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,rfl⟩ := τ.surjective j
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ j),ho j⟩
  intro h
  obtain ⟨A,hA,rfl⟩ := mem_image.mp h
  obtain ⟨j,_,rfl⟩ := mem_image.mp hA
  rw [ho]
  exact mem_image_of_mem _ (mem_univ _)

variable {m : ℤ}

theorem lift_change (τ : Wiring (L^3)) (g : Perm (Site L)) (hd : ∀ e i, step (d e) i = m * step e i)
    (i : Axis) (q : Spec.Path L) (A : Finset (Particle L)) :
    pathLift i (change τ g d q) (A.image τ) = m * pathLift i q A := by
  obtain ⟨σ,x,v⟩ := q
  induction v with
  | nil => simp [change,pathLift]
  | cons e v ih =>
    simp only [change,pathLift,List.map_cons,List.sum_cons] at ih ⊢
    rw [mul_add,ih]
    simp only [moveHop,image_mem,hd,mul_ite,mul_zero]

theorem turns_change (τ : Wiring (L^3)) (g : Perm (Site L)) (hd : ∀ e i, step (d e) i = m * step e i)
    (i : Axis) (q : Spec.Path L) (A : Finset (Particle L)) :
    pathTurns i (change τ g d q) (A.image τ) = m * pathTurns i q A := by
  rw [pathTurns,pathTurns,lift_change τ g hd,Int.cast_mul,mul_div_assoc]

theorem total_change (τ : Wiring (L^3)) (g : Perm (Site L)) (hd : ∀ e i, step (d e) i = m * step e i)
    (i : Axis) (q : Spec.Path L) :
    totalTurns i (change τ g d q) = m * totalTurns i q := by
  unfold totalTurns
  rw [show (change τ g d q).1 = τ*q.1*τ⁻¹ from rfl, cycles_change,
    sum_image (image_inj τ).injOn,mul_sum]
  exact sum_congr rfl fun A _ => turns_change τ g hd i q A

end Mott.Wind.Tags
