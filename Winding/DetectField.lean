module

public import Winding.DetectSum

/-! # A field observable supported on long, realizable parents through the root -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

structure Screen (p : α) (ρ : α → ℝ) (δ : ℝ) (χ : Finset α → ℝ) : Prop where
  low : ∀ T, 0 ≤ χ T
  high : ∀ T, χ T ≤ 1
  long : ∀ T, χ T ≠ 0 → 3*δ < netCharge ρ T
  real : ∀ T, χ T ≠ 0 → ∃ c, loop (D.run c) p = T

variable {D}

omit [Fintype ι] in
theorem Screen.absent (hs : Screen D p ρ δ χ) (hx : p ∉ T) : χ T = 0 := by
  by_contra hn
  obtain ⟨c,hc⟩ := hs.real T hn
  exact hx (hc ▸ own _ _)

variable (D)

def beam (χ : Finset α → ℝ) (p : α) (d : ℝ) (T : Finset α) :=
  fun j => χ T * Level.field d (voltageGap D q p T) j

theorem beam_zero (d : ℝ) (h0 : χ T = 0) : beam D q χ p d T = 0 := by
  ext j
  simp only [beam,h0,zero_mul,Pi.zero_apply]

theorem beam_sum (χ : Finset α → ℝ) (p : α) (d : ℝ) (T B : Finset α) :
    flow D T (beam D q χ p d T) B =
      χ T * (amp d (powerAt D q p T) * flow D T (rooted D q p T) B) := by
  rw [flow,flow,mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [beam,Level.field,powerAt,voltageGap,extend,ite_eq_left hj]
  ring

theorem beam_between (hb : D.Built) (hs : Screen D p ρ δ χ)
    (ha : p ∈ A) (hB : B ∈ loops (D.run c)) (hd : Disjoint A B) (d : ℝ) :
    between D (beam D q χ p d) A B =
      -(χ (A ∪ B) * (amp d (powerAt D q p (A ∪ B)) * netCharge q B)) := by
  rw [between,bridge_swap D _ B A,← bridge_flow D _ hd.symm,union_comm B A,beam_sum]
  by_cases h0 : χ (A ∪ B) = 0
  · rw [h0,zero_mul,zero_mul]
  obtain ⟨a,hc⟩ := hs.real _ h0
  rw [rooted_closed D q hb hc hB subset_union_right (disjoint_left.mp hd ha)]
  rfl

def reading (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (δ d : ℝ) (A B : Finset α) :=
  (fraction δ ρ A B * longTest ρ q δ d A -
   fraction δ ρ B A * longTest ρ q δ d B -
   spend δ ρ A B * longTest ρ q δ d (A ∪ B)) * between D (beam D q χ p d) A B

theorem reading_swap (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (δ d : ℝ)
    (A B : Finset α) :
    reading D q ρ χ p δ d B A = reading D q ρ χ p δ d A B := by
  rw [reading,reading,between_swap D _ A B,spend_skew δ ρ B A,union_comm B A]
  ring

theorem reading_zero (hs : Screen D p ρ δ χ) (d : ℝ) (ha : p ∉ A) (hb : p ∉ B) :
    reading D q ρ χ p δ d A B = 0 := by
  have hz := hs.absent (show p ∉ A ∪ B by simp [ha,hb])
  rw [reading,between,beam_zero D q d hz]
  simp [bridge]

end Mott.Wind.Detect
