module

public import Mott.Band
public import Mott.Walker

/-! # Negative correction at a common exchange, tested against a peaked autocorrelation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable [NeZero L]
open Circle

theorem axis_laplace (f : Fin L → ℝ) (i : Axis) (x : Site L) :
    laplace (fun z => f (z i)) x =
      (f (x i+1) - f (x i)) + (f (x i-1) - f (x i)) := by
  rw [laplace,sum_eq_single_of_mem i (mem_univ i)]
  · simp [ahead,behind]
  intro j _ h
  simp [ahead,behind,Ne.symm h]

theorem joint_bound {f : Fin L → ℝ} (hf : ∀ d, f d ≤ f 0) (hxy : x ≠ y)
    (a : Ringing L) (i : Axis) :
    f (ringAct a x i - ringAct a y i) ≤
      f (ringAct a x i - y i) + f (x i - ringAct a y i) - f (x i - y i) := by
  by_cases hx : ringAct a x = x
  · rw [hx]; exact le_of_eq (by ring)
  by_cases hy : ringAct a y = y
  · rw [hy,add_sub_cancel_right]
  have he : ringAct a x = y ∧ ringAct a y = x := by
    obtain ⟨_|e,_|_⟩ := a <;> simp only [ringAct,act,exchange,Bool.false_eq_true,
      ite_false,ite_true,Perm.one_apply] at hx hy ⊢ <;> try contradiction
    have hs (z : Site L) (hz : swap (src e) (dst e) z ≠ z) :
        z = src e ∨ z = dst e := or_iff_not_imp_left.mpr fun h =>
      Classical.byContradiction fun g => hz (swap_apply_of_ne_of_ne h g)
    rcases hs x hx with h|h <;> rcases hs y hy with g|g <;> simp [h,g] at hxy ⊢
  rw [he.1,he.2,sub_self,sub_self]
  linarith only [hf (y i - x i),hf (x i - y i)]

theorem relative_step (hp : Full P ρ) {f : Fin L → ℝ} (hf : ∀ d, f d ≤ f 0)
    (hxy : x ≠ y) (i : Axis) :
    (ringing P).law.eval (fun a => f (ringAct a x i - ringAct a y i)) ≤
      Circle.step (2*ρ) f (x i - y i) := by
  refine ((ringing P).law.eval_mono (fun a _ => joint_bound hf hxy a i)).trans_eq ?_
  rw [Weighted.eval_sub,Weighted.eval_add,Weighted.eval_const,PM.total,mul_one,
    tag_step hp (fun z => f (z i - y i)),tag_step hp (fun z => f (x i - z i)),
    axis_laplace (fun d => f (d - y i)),axis_laplace (fun d => f (x i - d)),
    Circle.step]
  rw [show x i + 1 - y i = x i - y i + 1 by abel,
    show x i - 1 - y i = x i - y i - 1 by abel,
    show x i - (y i + 1) = x i - y i - 1 by abel,
    show x i - (y i - 1) = x i - y i + 1 by abel]
  ring

noncomputable def ride : List (Ringing L) → Perm (Site L)
  | [] => 1
  | a::w => ride w * ringAct a

omit [NeZero L] in
theorem ride_append (u v : List (Ringing L)) : ride (u++v) = ride v * ride u := by
  induction u with
  | nil => simp [ride]
  | cons a u ih => simp [ride,ih,mul_assoc]

theorem relative_heat (hp : Full P ρ) (hl : Lazy (2*ρ)) (hxy : x ≠ y)
    (f : Fin L → ℝ) (n : ℕ) (i : Axis) :
    ((ringing P).words n).eval (fun w =>
      Circle.overlap (2*ρ) 0 f (ride w x i - ride w y i)) ≤ Circle.overlap (2*ρ) n f (x i - y i) := by
  induction n generalizing x y with
  | zero => simp [ride]
  | succ n ih =>
    rw [PM.words_cons,overlap_step]
    exact le_trans ((ringing P).law.eval_mono (fun a _ =>
      ih ((ringAct a).injective.ne hxy))) (relative_step hp (hl.peak n f) hxy i)

theorem close_bound (hp : Full P ρ) (hl : Lazy (2*ρ)) (hxy : x ≠ y)
    {δ : ℝ} (hd : 0 < δ) (hk : k < L) (hm : 0 < m) (hL : m ≤ L)
    (h₁ : 8*((k+1:ℕ):ℝ) ≤ m*δ)
    (h₂ : 16*((k+1:ℕ):ℝ)*(m:ℝ)^2 ≤ n*ρ*δ^2) (i : Axis) :
    ((ringing P).words n).event (fun w =>
      ringSep (ride w x i) (ride w y i) ≤ k) ≤ 4*δ := by
  have h₃ := hl.band_upper (L := L) (n := n) hd hm hL h₁
    (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact h₂)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k+1:ℕ):ℝ))
  rw [Weighted.event_flag,← Weighted.eval_mul,mul_left_comm]
  refine le_trans ?_ ((relative_heat hp hl hxy (band L k) n i).trans ?_)
  · exact Weighted.eval_mono _ fun w _ => by rw [dist_difference]; exact lower_overlap _ hk _
  rw [← mul_assoc]; exact h₃ _

end Chime
end Mott
