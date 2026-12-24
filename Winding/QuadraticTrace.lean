module

public import Winding.Section

/-! # Closing every permutation and counting its cycles once -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}

abbrev Family (S : Type) (p : ℕ) :=
  Finset (Fin p) → Matrix (Store S p) (Store S p) ℝ

/-- Central functions retain, for instance, a cut on the size of the largest cycle. -/
def quadratic (g : Wiring p → ℝ) (J : Family S p) :=
  (∑ σ : Wiring p, g σ * ∑ C ∈ loops σ, ∑ x : Config S p,
    J C (x,0) (x ∘ σ,2)) / (p.factorial:ℝ)

variable {g : Wiring p → ℝ}

theorem square_factor (hg : Central g) (π τ : Wiring p) (d : Vector p) :
    (∑ σ : Wiring p, g σ * ∑ C ∈ loops σ, factor C π d τ (τ * σ) 0 2) = g π * self d π := by
  rw [sum_eq_single_of_mem (τ⁻¹ * π * τ) (mem_univ _)]
  · have hh := hg τ⁻¹ π
    rw [inv_inv] at hh
    rw [hh]
    simp only [factor,← mul_assoc,mul_inv_cancel,one_mul,ite_true,jet_square]
    exact congrArg (g π * ·) (self_conj π τ d)
  intro σ _ hn
  have hh : π * τ ≠ τ * σ := by
    intro he
    exact hn (by rw [mul_assoc,he,inv_mul_cancel_left])
  simp only [factor,ite_eq_right hh,sum_const_zero,mul_zero]

omit [DecidableEq S] in
theorem square_frame (hg : Central g) (R : Record S A) (π : A → Wiring p) (d : A → Vector p)
    (u : Occ S p) (τ : Wiring p) :
    (∑ σ : Wiring p, g σ * ∑ C ∈ loops σ, transfer R π d C ((u,τ),0) ((u,τ*σ),2)) =
      ∑ z, R.part u u z * (g (π z) * self (d z) (π z)) := by
  simp only [transfer,of_apply]
  conv_lhs =>
    enter [2,σ,2]
    rw [sum_comm]
  simp only [mul_sum,mul_left_comm (g _) (R.part _ _ _)]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [← mul_sum,square_factor hg]

theorem quadratic_eq (hg : Central g) {R : Record S A} {π : A → Wiring p} {d : A → Vector p}
    (J : Family S p) (he : ∀ C, transfer R π d C = framed (J C)) :
    quadratic g J = ∑ u : Occ S p, ∑ z, R.part u u z * (g (π z) * self (d z) (π z)) := by
  have hu (σ : Wiring p) (C : Finset (Fin p)) :
      (∑ x : Config S p, J C (x,0) (x ∘ σ,2)) =
        ∑ u, ∑ τ, transfer R π d C ((u,τ),0) ((u,τ*σ),2) := by
    rw [he,sum_places]
    rfl
  have ht (σ : Wiring p) :
      (∑ C ∈ loops σ, ∑ x : Config S p, J C (x,0) (x ∘ σ,2)) =
        ∑ u, ∑ τ, ∑ C ∈ loops σ, transfer R π d C ((u,τ),0) ((u,τ*σ),2) := by
    simp_rw [hu]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  rw [quadratic]
  simp_rw [ht]
  conv_lhs =>
    enter [1,2,σ]
    rw [mul_sum]
    enter [2,u]
    rw [mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp_rw [square_frame hg]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

def meshed (p n m : ℕ) (δ : S → S → ℝ) (B : Matrix S S ℝ) (h t : ℝ) : Family S p :=
  fun C => (addJet δ C (slice p h B t) ^ (n+1)) ^ (m+1)

theorem mesh_square (hg : Central g) (hp : p ≤ K) (n m : ℕ) (δ : S → S → ℝ)
    (B : Matrix S S ℝ) (h t : ℝ) :
    quadratic g (meshed p n m δ B h t) =
      ∑ z : Film S K n m, canonW p B h t z *
        (spool hp z).eval (fun π => g (Mott.turn π) * self (filmD hp δ z) (dial π)) := by
  rw [quadratic_eq hg (meshed p n m δ B h t) (fun C => show_jet hp δ C B h t n m)]
  conv_lhs =>
    enter [2,u]
    rw [← windTogether.sum_comp]
  simp only [Fintype.sum_prod_type,symm_apply_apply,show_part]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm,Weighted.eval,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [dial_self]
  have hx := part_diag (period K n m B h t) p z (fun _ => (spool hp z).w π *
    (g (Mott.turn π) * self (routeD hp δ z π) (Mott.turn π)))
  simp only [mul_assoc]
  exact hx

theorem actual_square (hg : Central g) (hp : p ≤ K) (n m : ℕ) (δ : S → S → ℝ)
    {B : Matrix S S ℝ} (h w : ℝ) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ w / ((n+1:ℕ):ℝ)) :
    (actual hp n m h hb ht).eval (fun a => g (Mott.turn a.2) * self (filmD hp δ a.1) (dial a.2)) =
      quadratic g (meshed p n m δ B h (w / ((n+1:ℕ):ℝ))) /
        symTrace (mesh p (m+1) (n+1) h w B) := by
  rw [actual_eval,fixed_eval,fixed_total hp,mesh_square hg hp]

end Mott.Wind
