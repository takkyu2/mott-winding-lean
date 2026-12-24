module

public import Winding.TagPath

/-! # Seam compatibility and invariance of the physical path mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Tags
set_option synthInstance.maxSize 512

open Spec MeasureTheory
variable {L : ℕ} {U t β s δ b a p : ℝ} {i : Axis}
  {τ : Wiring (L^3)} {g : Perm (Site L)} {d : Perm (Edge L)}
  {x : Named L} {v : List (Hop L)} {z : Timed L} {q : Spec.Path L}
  {A P : Finset (Particle L)}

theorem closure_change (τ : Wiring (L^3)) (hd : ∀ e, dst (d e) = g (dst e))
    (q : Spec.Path L) :
    endpoint (change τ g d q).2.1 (change τ g d q).2.2 =
      (change τ g d q).2.1 ∘ (change τ g d q).1 ↔
    endpoint q.2.1 q.2.2 = q.2.1 ∘ q.1 := by
  simp only [change,end_change τ hd]
  constructor
  · intro h
    funext j
    apply g.injective
    simpa only [Function.comp_apply, Perm.mul_apply, (show ∀ j, τ⁻¹ (τ j) = j by simp), seats_apply]
      using congrFun h (τ j)
  intro h
  funext j
  obtain ⟨k,rfl⟩ := τ.surjective j
  simp only [Function.comp_apply, Perm.mul_apply, (show ∀ j, τ⁻¹ (τ j) = j by simp), seats_apply,h]

theorem mass_change (τ : Wiring (L^3)) (hs : ∀ e, src (d e) = g (src e))
    (hd : ∀ e, dst (d e) = g (dst e)) (U t β : ℝ) (q : Spec.Path L) :
    pathMass U t β (change τ g d q) = pathMass U t β q := by
  unfold pathMass
  simp only [closure_change τ hd]
  simp only [change,ordered_change τ hs hd]

theorem back (τ : Wiring (L^3)) (g : Perm (Site L)) (d : Perm (Edge L))
    (q : Spec.Path L) :
    change τ⁻¹ g⁻¹ d⁻¹ (change τ g d q) = q := by
  have he : moveHop τ⁻¹ d⁻¹ ∘ moveHop τ d = id := by
    funext e
    simp [moveHop]
  have hx : seats τ⁻¹ g⁻¹ (seats τ g q.2.1) = q.2.1 := by
    funext j
    simp [seats]
  simp only [change,inv_inv,hx,List.map_map,he,List.map_id,← mul_assoc,inv_mul_cancel,
    one_mul,inv_mul_cancel_right]

def action (τ : Wiring (L^3)) (g : Perm (Site L)) (d : Perm (Edge L)) :
    Perm (Spec.Path L) where
  toFun := change τ g d
  invFun := change τ⁻¹ g⁻¹ d⁻¹
  left_inv := back τ g d
  right_inv := by
    intro z
    simpa only [inv_inv] using back τ⁻¹ g⁻¹ d⁻¹ z

end Mott.Wind.Tags
