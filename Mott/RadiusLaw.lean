module

public import Mott.Landing
public import Mott.Watch

/-! # Directional probability without coordinate independence or a central limit theorem -/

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
variable {f g : Site L → ℝ}


structure Zoom (ρ : ℝ) (L n k : ℕ) : Prop where
  pos : 0 < k
  big : 2^24*k < L
  slow : Lazy ρ
  low : 2^24 * (k:ℝ)^2 ≤ n*ρ
  high : n*ρ ≤ 2^30 * (k:ℝ)^2

omit [NeZero L] in
theorem Pace.zoom {b : ℕ} (ht : Pace b ρ) (hb : 16 ≤ b) (hk : 0 < k)
    (hL : 2^24*k < L) : Zoom ρ L (2^29*k^2*b) k := by
  refine ⟨hk,hL,⟨ht.nonneg,by linarith [ht.nonneg,(ht.lazy hb).small]⟩,?_,?_⟩
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left ht.minimum (sq_nonneg (k:ℝ))]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ht.maximum (sq_nonneg (k:ℝ))]

namespace Zoom
variable (h : Zoom ρ L n k) (hp : Full P ρ)
include h hp

theorem second (i : Axis) :
    (finish P n 0).eval (fun x => radius (x i)^2) ≤ 2^31 * (k:ℝ)^2 := by
  rw [finish_eval,walk_axis hp i 0 (fun u => radius u^2)]
  refine (h.slow.second n (0:Fin L)).trans ?_
  have he : radius (0:Fin L) = 0 := by simp [radius,ringSep]
  rw [he]; linarith only [h.high]

theorem near (i : Axis) :
    (finish P n 0).event (fun x => ringSep 0 (x i) ≤ 2*k) ≤ 1/16 := by
  rw [Weighted.event_flag,finish_eval]
  change walk P n (fun x => band L k (x i)) 0 ≤ _
  rw [walk_axis hp]
  exact h.slow.band_spread h.pos (by have := h.big; omega) h.low _

theorem far (i : Axis) :
    (finish P n 0).event (fun x => 2^23*k ≤ ringSep 0 (x i)) ≤ 1/16 := by
  have hk := h.pos
  apply le_of_mul_le_mul_left _ (show 0 < (2^23*(k:ℝ))^2 by positivity)
  refine le_trans ((Weighted.markov _ (fun _ _ => sq_nonneg _)
    (fun x _ hx => ?_)).trans (h.second hp i)) ?_
  · exact pow_le_pow_left₀ (by positivity) (by unfold radius; exact_mod_cast hx) 2
  linarith only [sq_nonneg (k:ℝ)]

theorem center : 1/2 ≤ (finish P n 0).event (central k) := by
  let bad := fun i (x : Site L) => ringSep 0 (x i) ≤ 2*k ∨ 2^23*k ≤ ringSep 0 (x i)
  have he : (finish P n 0).event (fun x => ¬central k x) ≤ ∑ _i : Axis, (1/16+1/16:ℝ) := by
    refine (Weighted.event_union _ _ bad ?_).trans (sum_le_sum fun i _ =>
      (Weighted.event_or _ _ _).trans (add_le_add (h.near hp i) (h.far hp i)))
    intro x _ hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact ⟨i,mem_univ _,by simpa only [bad,not_lt] using not_and_or.mp hi⟩
  rw [Weighted.event_compl,finish_total,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin] at he
  norm_num at he
  linarith

theorem mean_score (x : Site L) (o : Sign) :
    k/16 ≤ walk P n (fun y => score k (front o x y)) x := by
  rw [walk_front hp,front_same,← finish_eval]
  have he := (finish P n 0).eval_mono (fun z _ => score_sum k z)
  rw [Weighted.eval_mul,← Weighted.event_flag,
    Weighted.eval_sum _ _ (fun s z => score k (front s 0 z))] at he
  simp only [finish_front hp,sum_const,card_univ,eight_signs,nsmul_eq_mul,
    Nat.cast_ofNat] at he
  linarith only [he,mul_le_mul_of_nonneg_left (h.center hp) (Nat.cast_nonneg (α := ℝ) k)]

theorem first (i : Axis) :
    (finish P n 0).eval (fun x => radius (x i)) ≤ 2^16 * (k:ℝ) := by
  have hk := h.pos
  apply le_of_mul_le_mul_left _ (show 0 < 2^17*(k:ℝ) by positivity)
  rw [← Weighted.eval_mul]
  have he := (finish P n 0).eval_mono (g := fun x => radius (x i)^2 + 2^32*(k:ℝ)^2)
    (fun x _ => show 2^17*k*radius (x i) ≤ _ by
      nlinarith only [sq_nonneg (radius (x i) - 2^16*(k:ℝ))])
  rw [Weighted.eval_add,Weighted.eval_const,finish_total,mul_one] at he
  linarith only [h.second hp i,he,sq_nonneg (k:ℝ)]

end Zoom
end Chime
end Mott
