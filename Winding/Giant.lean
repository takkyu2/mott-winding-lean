module

public import Specification
public import Winding.Physical

/-! # Pushing the history law to the seam, including a macroscopic-cycle event -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C : ℝ}

theorem seam_expectation (hr : 0 ≤ r) (hb : 0 ≤ B) (f : Wiring (L^3) → ℝ) :
    HasSum (fun z : Sample L => density r B z * f z.2.1) (average (prob L r B) f) := by
  have hs : Summable fun z : Sample L => density r B z * f z.2.1 := by
    refine Summable.of_norm_bounded
      ((probability L hr hb).summable.mul_right (∑ σ, |f σ|)) ?_
    intro z
    have hm : 0 ≤ density r B z := mass_nonneg hr hb z.2
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun σ _ => abs_nonneg (f σ))
      (mem_univ _)) hm
  have ht : HasSum (fun n => ∑ y : History L n, mass r B y * f y.1) (average (prob L r B) f) := by
    simp only [Fintype.sum_prod_type,average]
    exact hasSum_sum fun σ _ => by
      simpa only [sum_mul] using (mass_marginal L r B σ).mul_right (f σ)
  exact ht.sigma_of_hasSum (fun _ => hasSum_fintype _) hs

theorem seam_support (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ B) (σ : Wiring (L^3)) :
    ∃ z : Sample L, z.2.1 = σ ∧ 0 < density r B z := by
  let x : Named L := fun _ _ => ⟨0,hL⟩
  let w : Word L 0 := fun _ => none
  refine ⟨⟨0,σ,x,w⟩,rfl,?_⟩
  change 0 < mass r B (σ,x,w)
  have he : finish x w = x ∘ σ := finish_nil x w
  rw [mass,raw]
  dsimp only
  rw [ite_eq_left he,weight_nil,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,mul_one]
  exact div_pos (Real.exp_pos _) (mul_pos (by positivity) (Z_pos _ hr hb))

theorem giant_sum (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (d : ℝ) :
    HasSum (fun z : Sample L => if giant d z.2.1 then density r B z else 0)
      (average (prob L r B) (fun σ => if giant d σ then 1 else 0)) := by
  simpa only [mul_ite,mul_one,mul_zero] using
    seam_expectation hr hb (L := L) (fun σ => if giant d σ then 1 else 0)

theorem pair_by_giant (hN : 2 ≤ N) (hd : 0 ≤ d) (hu : d ≤ 1) (σ : Wiring N) :
    pair σ ≤ d + (if giant d σ then 1 else 0) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := zero_lt_one.trans hn
  split
  · exact (pair_le_one hN σ).trans (le_add_of_nonneg_left hd)
  next he =>
    have ht : tag σ ≤ d*N := by
      rw [tag,div_le_iff₀ hp]
      refine le_trans (sum_le_sum (g := fun _ => d*N) fun i _ => ?_) ?_
      · exact le_of_not_gt fun h => he ⟨orbit σ i,mem_image_of_mem _ (mem_univ i),h⟩
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    rw [tag_eq hN] at ht
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linarith only [ht,hu]

theorem giant_bound (hL : 3 ≤ L) (hr : 0 ≤ r) (hb : 0 ≤ B) (hd : 0 ≤ d) (hu : d ≤ 1) :
    P₂ L r B ≤ d + giantMass L r B d := by
  have hN : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  rw [giantMass,(giant_sum L hr hb d).tsum_eq,P₂,average,average]
  refine (sum_le_sum (fun σ _ =>
    mul_le_mul_of_nonneg_left (pair_by_giant hN hd hu σ) (prob_nonneg hr hb σ))).trans_eq ?_
  rw [show (∑ σ, prob L r B σ * (d + if giant d σ then 1 else 0)) =
      (∑ σ, prob L r B σ)*d + ∑ σ, prob L r B σ * (if giant d σ then 1 else 0) by
        simp only [mul_add,sum_add_distrib,sum_mul],prob_total L hr hb,one_mul]

end Mott.Wind
