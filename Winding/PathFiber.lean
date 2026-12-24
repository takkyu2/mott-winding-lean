module

public import Winding.Duhamel
public import Winding.Gibbs

/-! # The probability of every prescribed pure hop record -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {r B β U t a d s C K b q : ℝ}

theorem reduced_raw (U t β : ℝ) (σ : Wiring (L^3)) (x : Named L)
    (v : List (Hop L)) (n : ℕ) :
    (∑ w : Word L n, if steps w = v then raw (t/U) (β*U) (σ,x,w) else 0) =
      if endpoint x v = x ∘ σ then term (coeff U t x v) n β else 0 := by
  rw [term,coeff,mul_sum]
  by_cases hc : endpoint x v = x ∘ σ
  · rw [ite_eq_left hc]
    refine sum_congr rfl fun w _ => ?_
    by_cases he : steps w = v
    · rw [ite_eq_left he,ite_eq_left he]
      have hf := (endpoint_steps x w).symm.trans (by rw [he,hc] : endpoint x (steps w) = x ∘ σ)
      simp only [raw,hf,ite_true,weight_scale]; ring
    rw [ite_eq_right he,ite_eq_right he,mul_zero]
  rw [ite_eq_right hc]
  refine sum_eq_zero (fun w _ => ?_)
  split
  next he =>
    have hf : finish x w ≠ x ∘ σ := by rw [← endpoint_steps,he]; exact hc
    simp only [raw,hf,↓reduceIte]
  rfl

theorem cell_sum (U t β : ℝ) (σ : Wiring (L^3)) (x : Named L)
    (v : List (Hop L)) (n : ℕ) :
    (∑ h : History L n, if record ⟨n,h⟩ = (σ,x,v) then mass (t/U) (β*U) h else 0) =
      Real.exp (-(offset L (β*U))) *
        (if endpoint x v = x ∘ σ then term (coeff U t x v) n β else 0) /
        (Nat.factorial (L^3) * Z L (t/U) (β*U)) := by
  simp only [History,Fintype.sum_prod_type,record,Prod.mk.injEq]
  rw [sum_eq_single σ]
  · rw [sum_eq_single x]
    · simp only [true_and,← reduced_raw,mul_sum,sum_div,mass,mul_ite,mul_zero,ite_div,zero_div]
    · intro y _ hy; simp [hy]
    simp
  · intro τ _ hd; simp [hd]
  simp

theorem path_fiber (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 ≤ β) (p : Spec.Path L) :
    HasSum (fun z : Sample L => if record z = p then density (t/U) (β*U) z else 0)
      (pathMass U t β p) := by
  have hp := probability L (div_nonneg ht hu.le) (mul_nonneg hb hu.le)
  have hs : Summable fun z : Sample L =>
      if record z = p then density (t/U) (β*U) z else 0 := by
    have hn (z : Sample L) : 0 ≤ density (t/U) (β*U) z :=
      mass_nonneg (div_nonneg ht hu.le) (mul_nonneg hb hu.le) _
    refine Summable.of_nonneg_of_le ?_ ?_ hp.summable
    all_goals intro z; split <;> first | exact le_rfl | exact hn z
  obtain ⟨σ,x,v⟩ := p
  have hh : HasSum (fun n => ∑ h : History L n,
      if record ⟨n,h⟩ = (σ,x,v) then mass (t/U) (β*U) h else 0)
      (pathMass U t β (σ,x,v)) := by
    simp only [cell_sum,pathMass]
    by_cases hc : endpoint x v = x ∘ σ
    · simp only [hc,ite_true,ordered_eq hu ht]
      exact ((generating_sum hu ht x v β).mul_left _).div_const _
    simp [hc]
  exact hh.sigma_of_hasSum (fun _ => hasSum_fintype _) hs

theorem record_sum (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 ≤ β) (f : Spec.Path L → ℝ)
    (a : ℝ) (hs : HasSum (fun z => density (t/U) (β*U) z * f (record z)) a) :
    HasSum (fun p => pathMass U t β p * f p) a := by
  have hh := hs.tsum_fiberwise record
  have he (p : Spec.Path L) :
      HasSum (fun z : record ⁻¹' {p} => density (t/U) (β*U) z.val * f (record z.val))
        (pathMass U t β p * f p) := by
    apply (hasSum_subtype_iff_indicator (s := record ⁻¹' {p})
      (f := fun z => density (t/U) (β*U) z * f (record z))).mpr
    have h := (path_fiber hu ht hb p).mul_right (f p)
    convert h using 1
    funext z
    by_cases hz : record z = p <;> simp [Set.indicator,hz]
  simpa only [fun p => (he p).tsum_eq] using hh

end Mott.Wind.Time
