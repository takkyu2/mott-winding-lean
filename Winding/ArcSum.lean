module

public import Winding.ArcShut

/-! # Summing over all ways to close the terminal arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

open Probe
variable {α : Type} [Fintype α] {f : Perm α} {p x y : α} {P T B : Finset α}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)


def lace (g : Perm α) : Switches ι α where
  run a := g * D.run a
  left := D.left
  right := D.right
  toggle i x y hx hy := by
    have h := D.toggle i x y hx hy
    exact ⟨congrArg g h.first,congrArg g h.second,fun z hz hw => congrArg g (h.other z hz hw)⟩

omit [Fintype ι] [Fintype α] in
theorem lace_built (hb : D.Built) (g : Perm α) : (lace D g).Built := by
  refine ⟨hb.first,hb.second,hb.separate,fun i => ?_,fun z hl hr x y =>
    congrArg g (hb.other z hl hr x y)⟩
  obtain ⟨a,b,he⟩ := hb.pair i
  refine ⟨g a,g b,fun y => ?_,fun y => ?_⟩
  · simp only [lace,Perm.mul_apply,he.left,apply_ite g]
  simp only [lace,Perm.mul_apply,he.right,apply_ite g]

def relaces (P : Finset α) : Finset (Perm α) := univ.filter (onPins P)

theorem sum_relace (P : Finset α) (f : Perm α) (F : Perm α → ℝ) :
    ∑ g ∈ relaces P, flag (solo (g*f) P) * F (g*f) = F (shut f P) := by
  have hi : (nextPin f P)⁻¹ ∈ relaces P :=
    mem_filter.mpr ⟨mem_univ _,(next_onPins f P).symm⟩
  rw [sum_eq_single_of_mem _ hi]
  · change flag (solo (shut f P) P) * _ = _
    rw [flag_one (shut_solo f P),one_mul]
    rfl
  intro g hg hn
  have he : ¬solo (g*f) P := by
    rw [solo_iff,next_relaced (mem_filter.mp hg).2]
    exact fun h => hn (eq_inv_of_mul_eq_one_left h)
  rw [flag_zero he,zero_mul]

theorem relace_mean (P : Finset α) (F : Perm α → ℝ) :
    (fair ι).law.eval (fun a => F (shut (D.run a) P)) =
      ∑ g ∈ relaces P, (fair ι).law.eval (fun a =>
        flag (solo ((lace D g).run a) P) * F ((lace D g).run a)) := by
  simp_rw [← sum_relace]
  exact Weighted.eval_sum _ _ (fun g a => flag (solo ((lace D g).run a) P) * F ((lace D g).run a))

end Mott.Wind.Pinned
