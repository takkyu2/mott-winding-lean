module

public import Winding.TagLaw
public import Winding.TimedEvent

/-! # Counting the labels that can be prescribed next -/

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

variable {u : ℝ}

theorem measurable_tagged (δ b : ℝ) (i : Axis) (P : Finset (Particle L)) (u : ℝ) :
    MeasurableSet (taggedEvent δ b i P u) := preimage_timed _

theorem count_tags (hP : (P.card : ℝ) ≤ δ * (L:ℝ)^3 / 2) (b : ℝ)
    (i : Axis) (u : ℝ) (z : Timed L) :
    (δ/2*(L:ℝ)^3) * (taggedEvent δ b i P u).indicator 1 z ≤
      ∑ k ∈ univ \ P, (taggedEvent δ b i (insert k P) u).indicator (1 : Timed L → ℝ) z := by
  have hn (k : Particle L) :
      0 ≤ (taggedEvent δ b i (insert k P) u).indicator (1 : Timed L → ℝ) z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : z ∈ taggedEvent δ b i P u
  · rw [Set.indicator_of_mem h,Pi.one_apply,mul_one]
    obtain ⟨hs,A,hA,hPA,hc,hw⟩ := h
    have hcount : (↑(A \ P).card : ℝ) = A.card - (P.card : ℝ) := by
      rw [card_sdiff_of_subset hPA,Nat.cast_sub (card_le_card hPA)]
    calc
      δ/2 * (L:ℝ)^3 ≤ ↑(A \ P).card := by linarith only [hc,hcount,hP]
      _ = ∑ k ∈ A \ P, (taggedEvent δ b i (insert k P) u).indicator
              (1 : Timed L → ℝ) z := by
        symm
        apply Eq.trans _ (show (∑ _k ∈ A \ P, (1:ℝ)) = ↑(A \ P).card by simp)
        refine sum_congr rfl fun k hk => ?_
        have hx : z ∈ taggedEvent δ b i (insert k P) u :=
          ⟨hs,A,hA,insert_subset (mem_sdiff.mp hk).1 hPA,hc,hw⟩
        exact Set.indicator_of_mem hx _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)) (fun k _ _ => hn k)
  rw [Set.indicator_of_notMem h,mul_zero]
  exact sum_nonneg fun k _ => hn k

theorem count_mean (hP : (P.card : ℝ) ≤ δ * (L:ℝ)^3 / 2)
    {μ : Measure (Timed L)} [IsFiniteMeasure μ] (b : ℝ) (i : Axis) (u : ℝ) :
    (δ/2*(L:ℝ)^3) * μ.real (taggedEvent δ b i P u) ≤
      ∑ k ∈ univ \ P, μ.real (taggedEvent δ b i (insert k P) u) := by
  let f := fun S : Finset (Particle L) => (taggedEvent δ b i S u).indicator
    (1 : Timed L → ℝ)
  have hi (S) : MeasureTheory.Integrable (f S) μ :=
    (integrable_const (1 : ℝ)).indicator (measurable_tagged δ b i S u)
  have hg : ∀ k ∈ univ \ P, MeasureTheory.Integrable (f (insert k P)) μ := fun k _ => hi _
  have h := integral_mono ((hi P).const_mul _) (integrable_finsetSum _ hg) (count_tags hP b i u)
  rw [integral_const_mul,integral_finsetSum _ hg] at h
  simpa only [f,integral_indicator_one (measurable_tagged _ _ _ _ _)] using h

end Mott.Wind.Tags
