module

public import Winding.Direct

/-! # Opposite signs in distinct cycles on histories with zero total winding -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C K b q : ℝ}

theorem one_increment (e : Event L) (i : Axis) :
    (∑ j : Particle L, |(part (fun a => increment a i) j e : ℝ)|) ≤
      if e.isSome then 1 else 0 := by
  cases e with
  | none => simp [part]
  | some p =>
    rw [sum_eq_single p.2]
    · simp only [part, Option.elim_some, Option.isSome_some, ↓reduceIte, increment, step]
      split_ifs <;> norm_num
    · intro j _ hj
      simp [part, hj]
    · simp

theorem variation_lift (σ : Wiring (L ^ 3)) (w : Word L n) (i : Axis) :
    (∑ C ∈ cycles σ, |(lift w i C : ℝ)|) ≤ hops w := by
  calc
    _ ≤ ∑ C ∈ cycles σ, ∑ j ∈ C, |(signedHops w i j : ℝ)| := by
      refine sum_le_sum fun C _ => ?_
      rw [lift, Int.cast_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Particle L, ∑ k, |(part (fun a => increment a i) j (w k) : ℝ)| := by
      rw [sum_cycles]
      refine sum_le_sum fun j _ => ?_
      rw [signedHops, Int.cast_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm, hops, Nat.cast_sum]
      refine sum_le_sum fun k _ => ?_
      simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using one_increment (w k) i

theorem bound_within (hl : 0 < L) (i : Axis) (z : Sample L) :
    withinCycle i z ≤ ((hops z.2.2.2:ℝ) / L)^2 := by
  let f := fun A => |turns i z.2.2.2 A|
  have hh := sum_sq_le_sq_sum_of_nonneg (s := cycles z.2.1) (f := f) (fun _ _ => abs_nonneg _)
  simp only [f,sq_abs] at hh
  refine hh.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) ?_ 2)
  simp only [turns,abs_div,Nat.abs_cast,← sum_div]
  exact div_le_div_of_nonneg_right (variation_lift _ _ _) (by positivity)

theorem within_nonneg (i : Axis) (z : Sample L) : 0 ≤ withinCycle i z :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem neutral_missing (hl : 0 < L) (i : Axis) (z : Sample L)
    (hz : density r B z ≠ 0) (hn : neutral z) (ho : ¬opposed i z) :
    withinCycle i z = 0 := by
  have hsum := total_quotient hl i z hz
  rw [hn i,Int.cast_zero] at hsum
  let f := turns i z.2.2.2
  have hv : ∀ A ∈ cycles z.2.1, f A = 0 := by
    by_cases hp : ∃ A ∈ cycles z.2.1, 0 < f A
    · obtain ⟨A,ha,hp⟩ := hp
      refine (sum_eq_zero_iff_of_nonneg ?_).mp hsum
      intro D hd
      by_contra! h
      have hne : D ≠ A := fun he => (he ▸ h : f A < 0).not_ge hp.le
      exact ho ⟨hn,A,ha,D,mem_erase.mpr ⟨hne,hd⟩,hp,h⟩
    push Not at hp
    exact (sum_eq_zero_iff_of_nonpos hp).mp hsum
  exact sum_eq_zero fun A ha => by rw [show turns i z.2.2.2 A = 0 from hv A ha]; norm_num

theorem outside_le (z : Sample L) :
    (if neutral z then 0 else (1:ℝ)) ≤ ∑ i : Axis, (winding z.2.2.2 i : ℝ)^2 := by
  split
  · exact sum_nonneg fun _ _ => sq_nonneg _
  next h =>
    unfold neutral at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine le_trans ?_ (single_le_sum (fun j _ => sq_nonneg (winding z.2.2.2 j : ℝ)) (mem_univ i))
    have hh : 1 ≤ |(winding z.2.2.2 i : ℝ)| := by
      exact_mod_cast (show 1 ≤ |winding z.2.2.2 i| by have := abs_pos.mpr hi; omega)
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hh 2

end Mott.Wind
