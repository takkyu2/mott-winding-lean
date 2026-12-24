module

public import Winding.ThreeVariation

/-! # Mean-square stability of the electric field under a random split -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (d : α → ℝ)
  {a c : Toss ι} {C₀ : Finset α}

theorem whole_twin (R : Finset α → ι → ℝ) (G : Finset α → ℝ)
    (he : e ∈ T) (f : Perm α) :
    boxed T (convolution (wholeTest D R) G) f =
      if Twin f T e then
        halfNorm D (R (loop f e)) (loop f e) * G (T \ loop f e) +
        halfNorm D (R (T \ loop f e)) (T \ loop f e) * G (loop f e) else 0 := by
  rw [boxed]
  by_cases ht : Twin f T e
  · have hs : sealed f T := ht.closed
    rw [ite_eq_left ht,ite_eq_left hs,twin_shape ht,whole_pair D R G (off_ne ht)]
  rw [ite_eq_right ht]
  split
  next hs => exact whole_vanish D R G fun hn => ht ((twin_iff he).mp ⟨hs,hn⟩)
  rfl

omit [Fintype α] in
theorem half_zero (A : Finset α) : halfNorm D 0 A = 0 := by simp [halfNorm]

theorem inside_variation (hb : D.Built) (hc : loop (D.run c) e = T) :
    twins D T e (fun B => halfNorm D
      (rooted D d e (T \ B) - rooted D d e T) (T \ B)) ≤
    2 * twins D T e (fun B => halfNorm D (rooted D d e T) B) := by
  have he : e ∈ T := hc ▸ own _ _
  have hi := (fair ι).law.eval_mono fun a _ => three_variation D d hb hc a
  rw [Weighted.eval_mul,← marked_replace D _ _ hb,← marked_replace D _ _ hb] at hi
  refine le_trans (le_of_eq ?_) (hi.trans_eq ?_)
  · refine Weighted.eval_congr _ fun a _ => ?_
    rw [whole_twin D _ _ he,off]
    split
    next ht =>
      have hn : e ∉ T \ loop (D.run a) e := fun h => (mem_sdiff.mp h).2 (own _ _)
      have hh : loop (D.run a) e ∈ possible D e := mem_image_of_mem _ (mem_univ a)
      dsimp only
      rw [Finset.sdiff_sdiff_eq_self ht.1,variation_zero D d hn,half_zero,zero_mul,
        add_zero,mul_one,variation,ite_eq_left hh]
    rfl
  congr 1
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [whole_twin D _ _ he,off]
  split
  next _ => simp [hasRoot,flag,Perm.SameCycle.rfl]
  rfl

end Mott.Wind.Probe
