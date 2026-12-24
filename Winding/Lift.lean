module

public import Winding.Observable

/-! # Lifting each particle and closing its orbit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {L n N : ℕ} {r B : ℝ}

theorem fiber {σ : Wiring N} {C : Finset (Fin N)} (hc : C ∈ cycles σ) :
    univ.filter (fun j => orbit σ j = C) = C := by
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl
    exact orbit_self σ j
  · obtain ⟨k, _, rfl⟩ := mem_image.mp hc
    exact fun h => orbit_const h

theorem sum_cycles {A : Type*} [AddCommMonoid A] (σ : Wiring N) (f : Fin N → A) :
    ∑ C ∈ cycles σ, ∑ j ∈ C, f j = ∑ j, f j := by
  have hm : ∀ i ∈ univ, orbit σ i ∈ cycles σ := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm f]
  exact sum_congr rfl fun C hc => by rw [fiber hc]

theorem cycle_map {σ : Wiring N} {C : Finset (Fin N)} (hc : C ∈ cycles σ) :
    C.image σ = C := by
  apply eq_of_subset_of_card_le _ (card_image_of_injective C σ.injective).ge
  obtain ⟨k, _, rfl⟩ := mem_image.mp hc
  rintro j hj
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.apply_right⟩

theorem step_particle (x : Named L) (e : Event L) (he : rate r B x e ≠ 0)
    (i : Axis) (j : Particle L) :
    ((advance x e j i).val : ℤ) - (x j i).val +
      L * part (fun a => crossing a i) j e = part (fun a => increment a i) j e := by
  cases e with
  | none => simp [advance, part]
  | some p =>
    have hs : x p.2 = src p.1 := by
      by_contra hn
      exact he (by simp [rate, hn])
    by_cases h : j = p.2
    · subst j
      simpa [advance, part, hs, crossing, increment] using edge_lift p.1 i
    · simp [advance, part, h]

theorem particle_lift (x : Named L) (w : Word L n) (hw : weight r B x w ≠ 0)
    (i : Axis) (j : Particle L) :
    ((finish x w j i).val : ℤ) - (x j i).val + L * seamHops w i j = signedHops w i j := by
  induction n generalizing x with
  | zero => simp [seamHops, signedHops]
  | succ n ih =>
    obtain ⟨⟨e, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    simp only [Fin.consEquiv_apply, weight_cons, ne_eq, mul_eq_zero, not_or] at hw
    have he := step_particle x e hw.1 i j
    have hv := ih (advance x e) v hw.2
    simp only [Fin.consEquiv_apply, finish_cons, seamHops, signedHops, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, mul_add] at hv ⊢
    omega

theorem cycle_lift (h : History L n) (hh : mass r B h ≠ 0) (i : Axis)
    (C : Finset (Particle L)) (hc : C ∈ cycles h.1) :
    lift h.2.2 i C = L * turn h.2.2 i C := by
  have hclose : finish h.2.1 h.2.2 = h.2.1 ∘ h.1 := by
    by_contra hn
    exact hh (by simp [mass, raw, hn])
  have hw : weight r B h.2.1 h.2.2 ≠ 0 := by
    intro hw
    exact hh (by simp [mass, raw, hw])
  have he : (∑ j ∈ C, ((h.2.1 (h.1 j) i).val : ℤ)) = ∑ j ∈ C, ((h.2.1 j i).val : ℤ) := by
    rw [← sum_image (f := fun j => ((h.2.1 j i).val : ℤ)) h.1.injective.injOn, cycle_map hc]
  unfold lift turn
  simp_rw [← particle_lift _ _ hw i, hclose, Function.comp_apply]
  rw [sum_add_distrib, sum_sub_distrib, he, sub_self, zero_add, mul_sum]

theorem turn_sum (σ : Wiring (L^3)) (w : Word L n) (i : Axis) :
    ∑ C ∈ cycles σ, turn w i C = winding w i := by
  unfold turn
  rw [sum_cycles]
  unfold seamHops winding
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  cases w k <;> simp [part, crossing]

theorem lift_sum (σ : Wiring (L^3)) (w : Word L n) (i : Axis) :
    ∑ C ∈ cycles σ, lift w i C = displacement w i := by
  unfold lift
  rw [sum_cycles]
  unfold signedHops displacement
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  cases w k <;> simp [part, increment]

theorem quad_split {A : Type*} [DecidableEq A] (S : Finset A) (w : A → ℝ) :
    (∑ a ∈ S, w a ^ 2) + (∑ a ∈ S, ∑ b ∈ S.erase a, w a * w b) =
      (∑ a ∈ S, w a) ^ 2 := by
  rw [← sum_add_distrib, sq, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [sq, mul_sum]
  exact add_sum_erase S (fun b => w a * w b) ha

theorem square_split (i : Axis) (h : History L n) :
    selfTerm i h + crossTerm i h = (winding h.2.2 i : ℝ) ^ 2 := by
  rw [selfTerm, crossTerm, quad_split, ← Int.cast_sum, turn_sum]

end Mott.Wind
