module

public import Winding.TagCycle

/-! # Exchangeability and equality of the two signed probabilities -/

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

variable {m : ℤ} {u w : ℝ}

theorem tag_change (τ : Wiring (L^3)) (g : Perm (Site L)) (hd : ∀ e i, step (d e) i = m * step e i)
    (hm : (m : ℝ) ≠ 0) (hu : u = w * m) (δ b : ℝ) (i : Axis)
    (P : Finset (Particle L)) (q : Spec.Path L) :
    Spec.tagged δ b i P u q ↔ Spec.tagged δ b i (P.image τ) w (change τ g d q) := by
  have hn : pathNeutral q ↔ pathNeutral (change τ g d q) := by
    simp only [pathNeutral,total_change τ g hd,mul_eq_zero,hm,false_or]
  have hA (A : Finset (Particle L)) :
      w * pathTurns i (change τ g d q) (A.image τ) = u * pathTurns i q A := by
    rw [turns_change τ g hd, ← mul_assoc,hu]
  unfold Spec.tagged
  rw [hn,show (change τ g d q).1 = τ*q.1*τ⁻¹ from rfl,cycles_change]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨A,hB,hP,hc,hw⟩
    refine ⟨_,mem_image_of_mem _ hB,(image_inc τ P A).mpr hP,?_,?_⟩
    · rwa [card_image_of_injective _ τ.injective]
    rwa [hA]
  rintro ⟨C,hC,hP,hc,hw⟩
  obtain ⟨A,hB,rfl⟩ := mem_image.mp hC
  rw [card_image_of_injective _ τ.injective] at hc
  rw [hA] at hw
  exact ⟨A,hB,(image_inc τ P A).mp hP,hc,hw⟩

theorem same_labels (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (τ : Wiring (L^3)) (δ b : ℝ) (i : Axis) (P : Finset (Particle L)) (u : ℝ) :
    (timedGibbs L U t β).real (taggedEvent δ b i P u) =
      (timedGibbs L U t β).real (taggedEvent δ b i (P.image τ) u) := by
  refine event_change (g := 1) (d := 1) hl hu ht hb τ (fun _ => rfl) (fun _ => rfl)
    (Spec.tagged δ b i P u) (Spec.tagged δ b i (P.image τ) u) ?_
  exact tag_change (m := 1) τ 1 (fun _ _ => (one_mul _).symm) (by norm_num) (by simp)
    δ b i P

theorem opposite (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (δ b : ℝ) (i : Axis) (P : Finset (Particle L)) :
    (timedGibbs L U t β).real (taggedEvent δ b i P 1) =
      (timedGibbs L U t β).real (taggedEvent δ b i P (-1)) := by
  refine event_change hl hu ht hb 1 inv_src inv_dst
    (Spec.tagged δ b i P 1) (Spec.tagged δ b i P (-1)) ?_
  have he : P.image (1 : Wiring (L^3)) = P := by simp
  intro q
  simpa only [he] using tag_change (m := -1) (d := edgeInv L) (u := 1) (w := -1) 1
    (spaceInv L) (fun e j => by rw [inv_step,neg_one_mul]) (by norm_num) (by norm_num)
    δ b i P q

end Mott.Wind.Tags
