module

public import Winding.TagCount

/-! # Prescribing an additional label costs a factor at most two over the mass cutoff -/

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

theorem swapped (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (δ b : ℝ) (i : Axis) (u : ℝ) {j k : Particle L} (hj : j ∉ P) (hk : k ∉ P) :
    (timedGibbs L U t β).real (taggedEvent δ b i (insert j P) u) =
      (timedGibbs L U t β).real (taggedEvent δ b i (insert k P) u) := by
  have hP : P.image (Equiv.swap j k) = P := by
    have he (x : Particle L) (hx : x ∈ P) : Equiv.swap j k x = x :=
      swap_apply_of_ne_of_ne (fun he => hj (he ▸ hx)) (fun he => hk (he ▸ hx))
    simpa only [image_id] using image_congr (f := Equiv.swap j k) (g := id) (s := P) he
  simpa only [image_insert,hP,swap_apply_left] using
    same_labels hl hu ht hb (Equiv.swap j k) δ b i (insert j P) u

theorem extend (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (hP : (P.card : ℝ) ≤ δ * (L:ℝ)^3 / 2) (b : ℝ) (i : Axis) (u : ℝ)
    {j : Particle L} (hj : j ∉ P) :
    (timedGibbs L U t β).real (taggedEvent δ b i P u) * (δ/2) ≤
      (timedGibbs L U t β).real (taggedEvent δ b i (insert j P) u) := by
  let := timed_probability hl hu ht hb
  let μ := timedGibbs L U t β
  let M := μ.real (taggedEvent δ b i (insert j P) u)
  have hm : 0 ≤ M := measureReal_nonneg
  have hn : (↑(univ \ P).card : ℝ) ≤ (L:ℝ)^3 := by
    exact_mod_cast (show (univ \ P).card ≤ L^3 by simpa [Particle] using card_le_univ (univ \ P))
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hl : (0:ℝ) < L) 3)
  calc
    _ = (δ/2*(L:ℝ)^3) * μ.real (taggedEvent δ b i P u) := by unfold μ; ring
    _ ≤ _ := count_mean (μ := μ) hP b i u
    _ = ∑ _k ∈ univ \ P, M := sum_congr rfl fun k hk =>
      swapped hl hu ht hb δ b i u (mem_sdiff.mp hk).2 hj
    _ ≤ (L:ℝ)^3 * M := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn hm

theorem prescribe (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (hδ : 0 < δ) (h : p ≤ (timedGibbs L U t β).real (taggedEvent δ b i ∅ 1))
    (hP : (P.card : ℝ) ≤ δ * (L:ℝ)^3 / 2) :
    p * (δ/2)^P.card ≤ (timedGibbs L U t β).real (taggedEvent δ b i P 1) := by
  induction P using Finset.induction_on with
  | empty => simpa only [card_empty,pow_zero,mul_one] using h
  | @insert j S hj ih =>
    have hs : (S.card : ℝ) ≤ δ * (L:ℝ)^3 / 2 :=
      (Nat.cast_le.mpr (card_le_card (subset_insert j S))).trans hP
    rw [card_insert_of_notMem hj,pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih hs) (half_pos hδ).le).trans (extend hl hu ht hb hs b i 1 hj)

end Mott.Wind.Tags
