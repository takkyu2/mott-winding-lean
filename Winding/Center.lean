module

public import Winding.Vacant

/-! # Drawing diagonal clusters deep inside the sampled boxes -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {Ω : Type} {A : Point → Prop} {P : Weighted Ω} {test : Ω → Point → Prop}
  {V U : Finset Point} {k l j n : ℕ} {θ : ℝ}

variable {p B t : ℕ} [NeZero p] [NeZero L] {a : Fin p} {q : Tip (Site L) p}


def center (H B : ℕ) (v : Site t) (X : Point) : Point :=
  fun i => X i * H + 36*B + (v i).val

theorem center_deep (h : 72*B+t ≤ H) (v : Site t) (X : Point) :
    Deep H (36*B) X (center H B v X) := by
  intro i
  unfold center
  have := (v i).isLt
  omega

theorem diag_mean [NeZero t] (h : 72*B+t ≤ H) (h' : H ≤ 8*t)
    (d : Fin (B+1)) (X : Point) (f : Site L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (unif (Site t)).eval (fun v => f (wrap L (fun i => center H B v X i + d.val))) ≤
      512 * (boxLaw L H X).eval f := by
  let G : Site t → Site H := fun v i => ⟨36*B + (v i).val + d.val, by
    have := (v i).isLt; omega⟩
  have hi : Function.Injective G := by
    intro v w hw
    ext i
    exact Nat.add_left_cancel (Nat.add_right_cancel (congrArg Fin.val (congrFun hw i)))
  have he (v : Site t) : (fun i => center H B v X i + d.val) = child H X (G v) := by
    funext i
    simp only [center,child,G,Nat.add_assoc]
  simp_rw [he]
  rw [unif_eval,site_card,Nat.cast_pow,boxLaw_eval,sum_tiles]
  let F : Site H → ℝ := fun u => f (wrap L (child H X u))
  have hs : ∑ v, F (G v) ≤ ∑ u, F u := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _
  have ht := NeZero.pos t
  have hp : 0 < H := by omega
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : (H:ℝ)^3 ≤ 512*(t:ℝ)^3 := by
    have hm := pow_le_pow_left₀ (Nat.cast_nonneg H)
      (by exact_mod_cast h' : (H:ℝ) ≤ 8*t) 3
    rwa [mul_pow,show (8:ℝ)^3 = 512 by norm_num] at hm
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (sum_nonneg (fun _ _ => hf _))

def claimed (a : Fin p) (q : Tip (Site L) p) (x : Site L) :=
  q.Seen x ∧ Live q.2 {a} (resident q.1 x)

def whole (L B : ℕ) [NeZero L] (a : Fin p) (q : Tip (Site L) p) (x : Point) :=
  ∀ y ∈ cluster B x, claimed a q (wrap L y)

theorem diag_failure [NeZero t] (h : 72*B+t ≤ H) (h' : H ≤ 8*t) (X : Point) :
    (unif (Site t)).event (fun v => ¬whole L B a q (center H B v X)) ≤
      ((B:ℝ)+1) * (512 * (boxLaw L H X).eval (fun x => flag (¬ claimed a q x))) := by
  let f (d : Fin (B+1)) (v : Site t) :=
    ¬ claimed a q (wrap L (fun i => center H B v X i + d.val))
  have hs (v : Site t) (_ : v ∈ (unif (Site t)).dom)
      (hv : ¬whole L B a q (center H B v X)) : ∃ d ∈ univ, f d v := by
    unfold whole at hv
    push Not at hv
    obtain ⟨x,hx,hx'⟩ := hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact ⟨d,hd,hx'⟩
  refine ((unif _).event_union univ f hs).trans ?_
  refine (sum_le_sum (fun d _ => diag_mean h h' d X
    (fun x => flag (¬ claimed a q x)) (fun _ => flag_nonneg _))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end Mott.Wind
