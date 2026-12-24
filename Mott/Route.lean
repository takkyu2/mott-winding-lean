module

public import Mott.Tape

/-! # A refinement of conserved records retaining the whole permutation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}


/-- A product in chronological order, with the first permutation acting first. -/
def cascade (w : Fin n → Wiring p) := (List.ofFn w).reverse.prod

@[simp] theorem cascade_cons (g : Wiring p) (w : Fin n → Wiring p) :
    cascade (Fin.cons g w) = cascade w * g := by simp [cascade,List.ofFn_succ]

@[simp] theorem cascade_one (w : Fin 1 → Wiring p) : cascade w = w 0 := by
  simp [cascade,List.ofFn_succ]

theorem wire_test_mul (K : LabelKernel S p) {J : LabelKernel S p} (hj : Anonymous J)
    (u v : Occ S p) (F : Wiring p → ℝ) :
    ∑ π, wire (K * J) u v π * F π =
      ∑ r, ∑ τ, wire K u r τ * ∑ σ, wire J r v σ * F (σ * τ) := by
  simp only [wire_mul K hj,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_sum,← Equiv.sum_comp (Equiv.mulRight τ)]
  simp only [Equiv.coe_mulRight,mul_assoc,mul_inv_cancel,mul_one]

namespace Record

def part (R : Record S A) (u v : Occ S p) (z : A) :=
  if R.first z = u.val ∧ R.last z = v.val then R.wt z else 0

def Carries (R : Record S A) (W : A → Wiring p) (J : LabelKernel S p) :=
  ∀ u v : Occ S p, ∀ F : Wiring p → ℝ,
    ∑ π, wire J u v π * F π = ∑ z, R.part u v z * F (W z)

variable {R : Record S A} {W : A → Wiring p} {J : LabelKernel S p}

theorem Carries.combine {B : Type} [Fintype B] {R' : Record S B}
    {W' : B → Wiring p} {J' : LabelKernel S p}
    (h : R.Carries W J) (h' : R'.Carries W' J') (hj : Anonymous J') (u v : Occ S p)
    (F : Wiring p → ℝ) :
    ∑ π, wire (J * J') u v π * F π =
      ∑ a, ∑ b, (∑ r, R.part u r a * R'.part r v b) * F (W' b * W a) := by
  rw [wire_test_mul J hj]
  have he (r : Occ S p) :
      (∑ τ, wire J u r τ * ∑ σ, wire J' r v σ * F (σ * τ)) =
        ∑ a, ∑ b, R.part u r a * R'.part r v b * F (W' b * W a) := by
    rw [h u r (fun τ => ∑ σ, wire J' r v σ * F (σ * τ))]
    refine sum_congr rfl fun a _ => ?_
    rw [h' r v (fun σ => F (σ * W a)),mul_sum]
    simp only [mul_assoc]
  simp only [he,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Carries.block (h : R.Carries W J) (hh : R.Preserves) (hj : Anonymous J) (n : ℕ) :
    (R.block n).Carries (fun z => cascade (W ∘ z)) (J ^ (n+1)) := by
  induction n with
  | zero =>
    intro u v F
    rw [pow_one,h u v F,← (Equiv.funUnique (Fin 1) A).symm.sum_comp]
    simp [part,Record.block, Match]
  | succ n ih =>
    intro u v F
    rw [pow_succ',h.combine ih (hj.pow _) u v F,
      ← (Fin.consEquiv (fun _ : Fin (n+2) => A)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => ?_
    have he : W ∘ Fin.cons a z = Fin.cons (W a) (W ∘ z) := by
      funext j; cases j using Fin.cases <;> simp
    change _ = (R.block (n+1)).part u v (Fin.cons a z) * F (cascade (W ∘ Fin.cons a z))
    rw [he,cascade_cons]
    exact congrArg (· * F (cascade (W ∘ z) * W a)) (join_sum hh u v a z)

end Record
end Mott
