module

public import Winding.WaveAverage
public import Winding.RecordTime

/-! # Detecting the large-turn event on a fine mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Recorder
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {L N p K : ℕ} {r w d : ℝ}

def hit (δ d : ℝ) (u : Fin p ↪ α) (q : α → ℝ) (f : Perm α) :=
  ∃ A ∈ loops f, δ*p ≤ (sectionLabels u A).card ∧ d ≤ |∑ x ∈ A, q x|

def signal (N : ℕ) (δ d : ℝ) (u : Fin p ↪ α) (q : α → ℝ) (f : Perm α) :=
  (N:ℝ)⁻¹ * ∑ k ∈ range N,
    through (waves (freq N d k)) (sizeCut p δ) u q f

theorem hit_signal (hn : 0 < N) (hd : 0 < d) (δ : ℝ) (u : Fin p ↪ α) (q : α → ℝ)
    (f : Perm α) :
    (1/2) * flag (hit δ d u q f) ≤ signal N δ d u q f + (N*d)⁻¹^2 * self q f := by
  have hq (k : ℕ) (A : Finset α) :
      0 ≤ sizeCut p δ (sectionLabels u A).card * (waves (freq N d k)).read
        (∑ x ∈ A, q x) 0 2 := mul_nonneg (cut_pos _ _ _) (waves_pos _ _)
  by_cases h : hit δ d u q f
  · rw [flag_one h,mul_one]
    obtain ⟨A,ha,hs,hw⟩ := h
    refine (detect hn hd hw).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
      have ht := single_le_sum (f := fun C => sizeCut p δ (sectionLabels u C).card *
        (waves (freq N d k)).read (∑ x ∈ C, q x) 0 2) (fun C _ => hq k C) ha
      exact le_trans (by rw [sizeCut,ite_eq_left hs,one_mul]) ht
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := cost q) (fun C _ => cost_nonneg q C) ha) (by positivity)
  rw [flag_zero h,mul_zero]
  exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun k _ =>
    sum_nonneg fun A _ => hq k A)) (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => cost_nonneg _ _))

def meshHit (L K : ℕ) (δ d : ℝ) (hp : L^3 ≤ K) (n m : ℕ) {r w : ℝ} (h : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :=
  (actual hp n m h (cubic_positive (L := L) hr) (div_nonneg hw (by positivity :
    0 ≤ ((n+1:ℕ):ℝ)))).eval (fun a =>
      flag (hit δ d (sectionAt (0,0)) (filmD hp (seam i) a.1) (dial a.2)))

theorem mesh_detect (hn : 0 < N) (hd : 0 < d) (δ : ℝ) (hp : L^3 ≤ K) (n m : ℕ) (h : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :
    (1/2) * meshHit L K δ d hp n m h hr hw i ≤
      (N:ℝ)⁻¹ * (∑ k ∈ range N, meshMean (waves (freq N d k)) (sizeCut (L^3) δ)
        L K hp n m h hr hw i) + (N*d)⁻¹^2 * meshI L K hp n m h hr hw i := by
  let μ := actual hp n m h (cubic_positive (L := L) hr)
    (div_nonneg hw (by positivity : 0 ≤ ((n+1:ℕ):ℝ)))
  have hx := μ.eval_mono fun a _ =>
    hit_signal hn hd δ (sectionAt (0,0)) (filmD hp (seam i) a.1) (dial a.2)
  unfold signal at hx
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,Weighted.eval_mul,
    μ.eval_sum (range N) (fun k a =>
      through (waves (freq N d k)) (sizeCut (L^3) δ) (sectionAt (0,0))
        (filmD hp (seam i) a.1) (dial a.2))] at hx
  exact hx

end Mott.Wind.Recorder
