module

public import Winding.TimedStatement

/-! # Transport of the ordered real-hop integrals under label and site symmetries -/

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

def seats (τ : Wiring (L^3)) (g : Perm (Site L)) (x : Named L) : Named L := fun j => g (x (τ⁻¹ j))

def moveHop (τ : Wiring (L^3)) (d : Perm (Edge L)) (e : Hop L) : Hop L :=
  (d e.1, τ e.2)

def change (τ : Wiring (L^3)) (g : Perm (Site L)) (d : Perm (Edge L))
    (q : Spec.Path L) : Spec.Path L :=
  (τ * q.1 * τ⁻¹, seats τ g q.2.1, q.2.2.map (moveHop τ d))

theorem seats_apply (τ : Wiring (L^3)) (g : Perm (Site L)) (x : Named L) (j : Particle L) :
    seats τ g x (τ j) = g (x j) := by simp [seats]

theorem seats_price (τ : Wiring (L^3)) (g : Perm (Site L)) (x : Named L) :
    potential (occupation (seats τ g x)) = potential (occupation x) := by
  symm
  refine Fintype.sum_equiv g _ _ fun u => ?_
  have h : number (occupation x) u = number (occupation (seats τ g x)) (g u) := by
    rw [number_eq_sum, number_eq_sum]
    refine Fintype.sum_equiv τ _ _ fun j => ?_
    simp only [seats_apply, g.injective.eq_iff]
  rw [h]

theorem updated (τ : Wiring (L^3)) (hd : ∀ e, dst (d e) = g (dst e))
    (x : Named L) (e : Hop L) :
    updateLabel (seats τ g x) (moveHop τ d e) = seats τ g (updateLabel x e) := by
  funext j
  obtain ⟨k,rfl⟩ := τ.surjective j
  by_cases h : k = e.2
  · simp [h,updateLabel,moveHop,seats_apply,hd]
  simp [updateLabel,moveHop,seats_apply,h,τ.injective.eq_iff]

theorem end_change (τ : Wiring (L^3)) (hd : ∀ e, dst (d e) = g (dst e))
    (x : Named L) (v : List (Hop L)) :
    endpoint (seats τ g x) (v.map (moveHop τ d)) = seats τ g (endpoint x v) := by
  induction v generalizing x with
  | nil => rfl
  | cons e v ih =>
    simp only [endpoint,List.map_cons,List.foldl_cons,updated τ hd]
    exact ih _

theorem ordered_change (τ : Wiring (L^3)) (hs : ∀ e, src (d e) = g (src e))
    (hd : ∀ e, dst (d e) = g (dst e)) (U t β : ℝ) (x : Named L) (v : List (Hop L)) :
    ordered U t β (seats τ g x) (v.map (moveHop τ d)) = ordered U t β x v := by
  induction v generalizing x β with
  | nil => simp only [List.map_nil,ordered,seats_price]
  | cons e v ih =>
    simp only [List.map_cons,ordered,updated τ hd,ih,seats_price]
    simp only [moveHop,seats_apply,hs,g.injective.eq_iff]

end Mott.Wind.Tags
