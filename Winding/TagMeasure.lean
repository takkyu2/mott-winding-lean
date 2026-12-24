module

public import Winding.TagMass
public import Winding.TimedLaw

/-! # Invariance after integration over all actual hopping times -/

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

theorem law_change (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (τ : Wiring (L^3)) (hs : ∀ e, src (d e) = g (src e))
    (hd : ∀ e, dst (d e) = g (dst e)) :
    (pathGibbs L U t β).map (change τ g d) = pathGibbs L U t β := by
  obtain ⟨hμ,hq,_⟩ := path_law L hl U t β hu ht hb
  let := hμ
  have hm : Measurable (change τ g d) := fun _ _ => trivial
  apply Measure.ext_of_singleton
  intro q
  obtain ⟨q,rfl⟩ := (action τ g d).surjective q
  have hi : Function.Injective (change τ g d) := (action τ g d).injective
  rw [Measure.map_apply hm (by trivial)]
  change pathGibbs L U t β ((change τ g d) ⁻¹' {change τ g d q}) =
    pathGibbs L U t β {change τ g d q}
  have he : (change τ g d) ⁻¹' {change τ g d q} = {q} := Set.ext fun _ => hi.eq_iff
  rw [he,← measureReal_eq_measureReal_iff]
  rw [hq,hq,mass_change τ hs hd]

theorem event_change (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (τ : Wiring (L^3)) (hs : ∀ e, src (d e) = g (src e))
    (hd : ∀ e, dst (d e) = g (dst e)) (F G : Spec.Path L → Prop)
    (h : ∀ q, F q ↔ G (change τ g d q)) :
    (timedGibbs L U t β).real {z | F z.1} =
      (timedGibbs L U t β).real {z | G z.1} := by
  have he (P : Spec.Path L → Prop) :
      (timedGibbs L U t β).real {z | P z.1} =
      (pathGibbs L U t β).real {q | P q} := by
    rw [measureReal_def,measureReal_def,← forget_map hl hu ht hb,
      Measure.map_apply (forget_measurable L) (by trivial)]
    rfl
  have hm : Measurable (change τ g d) := fun _ _ => trivial
  rw [he,he,measureReal_def,measureReal_def]
  conv_rhs => rw [← law_change hl hu ht hb τ hs hd,Measure.map_apply hm (by trivial)]
  have he' : {q | F q} = change τ g d ⁻¹' {q | G q} := Set.ext fun q => h q
  rw [he']

end Mott.Wind.Tags
