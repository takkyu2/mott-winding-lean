module

public import Mott.Slots

/-! # The closing trace in the coordinates of the slots at the initial cut -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p : ℕ}

def Central (f : Wiring p → ℝ) := ∀ τ σ : Wiring p, f (τ * σ * τ⁻¹) = f σ

theorem pair_central (p : ℕ) : Central (pair (N := p)) := by
  intro τ σ
  unfold pair
  congr 1
  rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun i _ => ?_
  have he : ((orbit σ i).erase i).image τ = (orbit (τ * σ * τ⁻¹) (τ i)).erase (τ i) := by
    ext j
    obtain ⟨k,rfl⟩ := τ.surjective j
    simp [orbit, Perm.sameCycle_conj]
  rw [← he, card_image_of_injective _ τ.injective]

omit [Fintype S] [DecidableEq S] in
theorem central_change {K : LabelKernel S p} (hk : Anonymous K) {f : Wiring p → ℝ}
    (hf : Central f) (x : Config S p) (τ : Wiring p) :
    ∑ σ : Wiring p, K (x ∘ τ) ((x ∘ τ) ∘ σ) * f σ =
      ∑ σ : Wiring p, K x (x ∘ σ) * f σ := by
  rw [← Equiv.sum_comp (MulAut.conj τ).toEquiv (fun σ : Wiring p => K x (x ∘ σ) * f σ)]
  refine sum_congr rfl fun σ _ => ?_
  change _ = K x (x ∘ (τ * σ * τ⁻¹ : Wiring p)) * f (τ * σ * τ⁻¹)
  have he : (x ∘ (τ * σ * τ⁻¹ : Wiring p)) ∘ τ = (x ∘ τ) ∘ σ := by
    ext i; simp
  rw [hf, ← hk x _ τ, he]

theorem wire_trace {K : LabelKernel S p} (hk : Anonymous K) {f : Wiring p → ℝ}
    (hf : Central f) :
    (∑ σ, insertedTrace K σ * f σ) / p.factorial = ∑ u, ∑ σ, wire K u u σ * f σ := by
  simp only [insertedTrace, sum_mul]
  rw [sum_comm, sum_places, sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [central_change hk hf]
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hp, sum_div]
  simp only [wire, div_mul_eq_mul_div]

theorem symTrace_slot {K : LabelKernel S p} (hk : Anonymous K) :
    symTrace K = ∑ u, ∑ π, wire K u u π := by
  simpa only [symTrace, mul_one] using wire_trace hk (f := fun _ => 1) (fun _ _ => rfl)

theorem pairTrace_slot {K : LabelKernel S p} (hk : Anonymous K) :
    pairTrace K = ∑ u, ∑ π, wire K u u π * pair π := wire_trace hk (pair_central p)

theorem mesh_anonymous (p M n : ℕ) (h w : ℝ) (B : Matrix S S ℝ) :
    Anonymous (mesh p M n h w B) := ((slice_anonymous _ _ _ _).pow n).pow M

omit [Fintype S] in
theorem move_anonymous (p : ℕ) (x y : S) : Anonymous (move p x y) := by
  intro u v τ
  rw [move, of_apply, of_apply, ← Equiv.sum_comp τ.symm]
  refine sum_congr rfl fun i _ => ?_
  have he : Function.update (u ∘ τ) (τ.symm i) y = Function.update u i y ∘ τ := by
    funext j
    by_cases hj : j = τ.symm i
    · simp [hj]
    · have hj' : τ j ≠ i := fun h => hj (τ.eq_symm_apply.mpr h)
      simp [Function.update_of_ne, hj, hj']
  have hh : Function.update u i y ∘ τ = v ∘ τ ↔ Function.update u i y = v :=
    τ.surjective.injective_comp_right.eq_iff
  simp only [he, hh, Function.comp_apply, apply_symm_apply]

end Mott
