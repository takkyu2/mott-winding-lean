module

public import Mott.Toggle

/-! # A quantitative canonical projection for a finite gas -/

@[expose] public section
noncomputable section
open Classical Finset

namespace Mott.Weighted
variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y : Ω → ℝ} {a d v : ℝ}

theorem Slides.exchange_variance (h : P.Slides Q X Y d) :
    P.eval (fun u => (X u - Y u)^2) ≤ 2*d*P.eval X := by
  have hh := h.compare (fun u => X u - Y u - 2*d) (fun z => X z - Y z)
    (fun u _ z _ hs => by linarith [(abs_le.mp hs.2.1).2,(abs_le.mp hs.2.2).1])
  have he : P.eval (fun u => (X u-Y u)^2) =
      P.eval (fun u => X u * (X u-Y u-2*d)) - P.eval (fun u => Y u * (X u-Y u)) +
      2*d*P.eval X := by
    rw [← P.eval_mul,← P.eval_sub,← P.eval_add]
    exact P.eval_congr fun u _ => by ring
  linarith

theorem Slides.scatter_bound (h : P.Slides Q X Y d)
    {c : ℝ} (hd : 0 ≤ d)
    (hq : P.eval (fun u => (Q u : ℝ)^2) ≤ c * P.total)
    (hx : P.eval (fun u => (X u - a)^2) ≤ c * P.total)
    (hx' : P.eval X ≤ v^2 * P.total) :
    P.eval (scatter Q X Y a) ≤ (4*c + 4*d*v^2) * P.total := by
  calc
    _ ≤ P.eval (fun u => (Q u : ℝ)^2 + 3 * (X u - a)^2 + 2 * (X u - Y u)^2) := by
      refine P.eval_mono fun u _ => ?_
      unfold scatter
      nlinarith [sq_nonneg (2*X u - Y u - a)]
    _ ≤ _ := by
      rw [eval_add,eval_add,eval_mul,eval_mul]
      linarith [h.exchange_variance,mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*d by positivity)]

end Mott.Weighted

namespace Mott.Catalogue
variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w : Ω → ℝ} {D : Finset V} {R : Finset Ω}
  {Q : Ω → ℤ} {b d v : ℝ}

theorem regular_charge (hw : ∀ p, 0 ≤ w p) (hc : F.Candidates w D R d)
    (hq : ∀ p ∈ R, Q p = -1)
    (hs : F.Small w (fun p => (Q p : ℝ))) (hm : F.Small w (mark R))
    (hz : F.mean w (fun p => (Q p : ℝ)) D = 0)
    (hv : 0 < v) (hr : (R.card : ℝ) ≤ v^2) (hb : d ≤ b)
    (hsz : 4*(D.card:ℝ) + 4*d*v^2 ≤ b*v^2) (ha : v^2 ≤ b * F.mean w (mark R) D) :
    (F.law hw D).Regular (charge Q) (count R) (F.avail w D R) b v (F.mean w (mark R) D) := by
  refine ⟨F.slides hw hc hq hb, hc.bound.trans hb,hv,ha,?_⟩
  have hq' := F.variance_le hw hs D
  rw [hz] at hq'
  simp only [sub_zero,← Int.cast_sum] at hq'
  have hx : (F.law hw D).eval (count R) ≤ v^2 * (F.law hw D).total := by
    rw [← Weighted.eval_const]
    exact Weighted.eval_mono _ fun A _ => (count_le R A).trans hr
  have ht := F.slides hw hc hq le_rfl
  refine le_trans (ht.scatter_bound (a := F.mean w (mark R) D)
    (c := D.card) (by linarith [hc.bound]) hq' (F.variance_le hw hm D) hx) ?_
  exact mul_le_mul_of_nonneg_right hsz (F.law hw D).total_nonneg

end Mott.Catalogue
