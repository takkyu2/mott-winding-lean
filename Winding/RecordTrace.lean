module

public import Winding.RecordCount

/-! # Closing the recorder with a weight on each cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind
set_option synthInstance.maxSize 512

namespace Recorder


variable (P : Recorder)
variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}
variable {A' : Type} [Fintype A']

variable (g : ℕ → ℝ)

def measured (g : ℕ → ℝ) (J : Family S p) :=
  (∑ σ : Wiring p, ∑ C ∈ loops σ, g C.card * ∑ x : Config S p,
    J C (x,0) (x ∘ σ,2)) / (p.factorial:ℝ)

theorem read_factor (π τ : Wiring p) (d : Vector p) :
    (∑ σ : Wiring p, ∑ C ∈ loops σ, g C.card * factor P C π d τ (τ * σ) 0 2) =
      count P g d π := by
  rw [sum_eq_single_of_mem (τ⁻¹ * π * τ) (mem_univ _)]
  · simp only [factor,← mul_assoc,mul_inv_cancel,one_mul,ite_true]
    exact count_conj P g π τ d
  intro σ _ hn
  have hh : π * τ ≠ τ * σ := by
    intro he
    exact hn (by rw [mul_assoc,he,inv_mul_cancel_left])
  simp only [factor,ite_eq_right hh,sum_const_zero,mul_zero]

omit [DecidableEq S] in
theorem read_frame (R : Record S A) (π : A → Wiring p) (d : A → Vector p)
    (u : Occ S p) (τ : Wiring p) :
    (∑ σ : Wiring p, ∑ C ∈ loops σ, g C.card * transfer P R π d C ((u,τ),0) ((u,τ*σ),2)) =
      ∑ z, R.part u u z * count P g (d z) (π z) := by
  simp only [transfer,of_apply,mul_sum,mul_left_comm (g _) (R.part _ _ _)]
  conv_lhs =>
    enter [2,σ]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [← mul_sum,read_factor P g]

theorem measured_eq {R : Record S A} {π : A → Wiring p} {d : A → Vector p}
    (J : Family S p) (he : ∀ C, transfer P R π d C = framed (J C)) :
    measured g J = ∑ u : Occ S p, ∑ z, R.part u u z * count P g (d z) (π z) := by
  have hu (σ : Wiring p) (C : Finset (Fin p)) :
      (∑ x : Config S p, J C (x,0) (x ∘ σ,2)) =
        ∑ u, ∑ τ, transfer P R π d C ((u,τ),0) ((u,τ*σ),2) := by
    rw [he,sum_places]
    rfl
  have ht (σ : Wiring p) :
      (∑ C ∈ loops σ, g C.card * ∑ x : Config S p, J C (x,0) (x ∘ σ,2)) =
        ∑ u, ∑ τ, ∑ C ∈ loops σ, g C.card * transfer P R π d C ((u,τ),0) ((u,τ*σ),2) := by
    simp only [hu,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  rw [measured]
  simp_rw [ht]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp_rw [read_frame P g]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

def meshed (p n m : ℕ) (δ : S → S → ℝ) (B : Matrix S S ℝ) (h t : ℝ) : Family S p :=
  fun C => (addJet P δ C (slice p h B t) ^ (n+1)) ^ (m+1)

theorem mesh_square (hp : p ≤ K) (n m : ℕ) (δ : S → S → ℝ)
    (B : Matrix S S ℝ) (h t : ℝ) :
    measured g (meshed P p n m δ B h t) =
      ∑ z : Film S K n m, canonW p B h t z *
        (spool hp z).eval (fun π => through P g (sectionAt (0,0)) (filmD hp δ z) (dial π)) := by
  rw [measured_eq P g (meshed P p n m δ B h t) (fun C => show_jet P hp δ C B h t n m)]
  conv_lhs =>
    enter [2,u]
    rw [← windTogether.sum_comp]
  simp only [Fintype.sum_prod_type,symm_apply_apply,show_part]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm,Weighted.eval,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [dial_count]
  have hx := part_diag (period K n m B h t) p z (fun _ => (spool hp z).w π *
    (count P g (routeD hp δ z π) (Mott.turn π)))
  simp only [mul_assoc]
  exact hx

theorem actual_square (hp : p ≤ K) (n m : ℕ) (δ : S → S → ℝ)
    {B : Matrix S S ℝ} (h w : ℝ) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ w / ((n+1:ℕ):ℝ)) :
    (actual hp n m h hb ht).eval (fun a => through P g (sectionAt (0,0)) (filmD hp δ a.1) (dial a.2)) =
      measured g (meshed P p n m δ B h (w / ((n+1:ℕ):ℝ))) /
        symTrace (mesh p (m+1) (n+1) h w B) := by
  rw [actual_eval,fixed_eval,fixed_total hp,mesh_square P g hp]

end Recorder
end Mott.Wind
