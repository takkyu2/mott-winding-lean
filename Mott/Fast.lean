module

public import Mott.FaceCount
public import Mott.Scarce

/-! # Averaging the two-pin estimate over two subcubes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}
variable {l t j : ℕ}

namespace Realization
variable (h : F.Realization ℓ A u σ C S ε)
include h
variable {δ : ℝ} (hb : Bands ℓ j m)
  (hm : 0 < m) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ m*δ^2)
include hb hm hd hq

theorem fleeting (s y : Site L) (t : ℕ) :
    (fair ι).law.eval (fun c => Tip.brief (u,σ c) t s y) ≤
      δ + ℓ.noise j m (ε^15) + flag (Near (radius ℓ j m) (coords s) (coords y)) +
      flag (¬ℓ.clear j m A (coords s)) + (fair ι).law.eval (fun c => F.toll ℓ A u t c s) := by
  have hp := add_nonneg hd (ℓ.noise_nonneg j m (pow_nonneg h.costs.positive.le 15))
  have hn := (fair ι).law.eval_nonneg fun c _ => F.toll_nonneg ℓ A u t c s
  have hw := (fair ι).law.eval_upper (fair ι).total
    (f := fun c => Tip.brief (u,σ c) t s y) fun c _ => (flag_unit _).2
  by_cases hx : ℓ.clear j m A (coords s)
  swap
  · rw [flag_one hx]
    exact hw.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left
      (add_nonneg hp (flag_nonneg _))) hn)
  rw [flag_zero (not_not.mpr hx),add_zero]
  by_cases hy : Near (radius ℓ j m) (coords s) (coords y)
  · rw [flag_one hy]
    exact hw.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left hp) hn)
  rw [flag_zero hy,add_zero]
  by_cases hs : number u s = 1 ∧ number u y = 1
  swap
  · refine ((fair ι).law.eval_upper (fair ι).total (a := 0) ?_).trans (add_nonneg hp hn)
    intro c _
    exact (flag_zero fun he => hs ⟨he.1,he.2.1⟩).le
  have he := h.season.quick h.costs hb h.zone h.fence h.period hm hd hq t
    (resident u s) (resident u y) (by rwa [h.at_home hs.1])
    (by rwa [h.at_home hs.1,h.at_home hs.2])
  rw [Weighted.event_flag,Weighted.event_flag] at he
  simpa only [Tip.brief,Tip.Seen,toll,hs.1,hs.2,true_and] using he

variable (hl : l ≤ ℓ.d) (hk : k ≤ l)
include hl hk

theorem close_pair (i : ℓ.Index l) (v : ℓ.Offset l k) (s : Site L) (t : ℕ) :
    (fair ι).law.eval (fun c => (ℓ.small L l k v i).eval (Tip.brief (u,σ c) t s)) ≤
      δ + ℓ.noise j m (ε^15) + ℓ.bulk j m / (ℓ.sideAt k:ℝ)^3 +
      flag (¬ℓ.clear j m A (coords s)) + (fair ι).law.eval (fun c => F.toll ℓ A u t c s) := by
  have hw : (ℓ.small L l k v i).total = 1 := boxLaw_total _ _ _
  rw [Weighted.eval_swap]
  refine ((ℓ.small L l k v i).eval_mono fun y _ => h.fleeting hb hm hd hq s y t).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ hw,
    Weighted.const_eval _ hw,Weighted.const_eval _ hw]
  exact add_le_add_left (add_le_add_left
    (add_le_add_right (h.zone.proximity hl hk i v s j m) _) _) _

theorem subcubes (i : ℓ.Index l) (v w : ℓ.Offset l k) (t : ℕ) :
    (fair ι).law.eval (fun c => Tip.early (u,σ c) t (ℓ.small L l k v i) (ℓ.small L l k w i)) ≤
      δ + ℓ.noise j m (ε^15) + ℓ.bulk j m / (ℓ.sideAt k:ℝ)^3 +
      (ℓ.small L l k v i).eval (fun s => flag (¬ℓ.clear j m A (coords s))) +
      (fair ι).law.eval (fun c => (ℓ.small L l k v i).eval (F.toll ℓ A u t c)) := by
  have hw : (ℓ.small L l k v i).total = 1 := boxLaw_total _ _ _
  rw [show (fun c => Tip.early (u,σ c) t (ℓ.small L l k v i) (ℓ.small L l k w i)) =
    fun c => (ℓ.small L l k v i).eval fun s =>
      (ℓ.small L l k w i).eval (Tip.brief (u,σ c) t s) from rfl,Weighted.eval_swap]
  refine ((ℓ.small L l k v i).eval_mono
    fun s _ => h.close_pair hb hm hd hq hl hk i w s t).trans_eq ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ hw,
    Weighted.eval_swap (ℓ.small L l k v i) (fair ι).law]

theorem early (v w : ℓ.Offset l k) (t : ℕ) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval fun i =>
      Tip.early (u,σ c) t (ℓ.small L l k v i) (ℓ.small L l k w i)) ≤
      δ + ℓ.noise j m (ε^15) + ℓ.bulk j m / (ℓ.sideAt k:ℝ)^3 +
      ℓ.factor l k * (ℓ.fringe j m + ℓ.bulk j m * ℓ.vacancy A j) +
      ℓ.factor l k * (rush ℓ N M t / ℓ.space) := by
  rw [Weighted.eval_swap]
  refine ((unif (ℓ.Index l)).eval_mono fun i _ =>
    h.subcubes hb hm hd hq hl hk i v w t).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ (unif_total _),
    Weighted.eval_swap (unif (ℓ.Index l)) (fair ι).law]
  refine add_le_add (add_le_add_right ?_ _) ((fair ι).law.eval_upper (fair ι).total
    (fun c _ => F.toll_small h.zone A u t c hl hk v))
  refine (Layout.amplify L hl hk v (fun _ => flag_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (h.zone.obscured (hb.height.trans ℓ.height) m A)
    (ℓ.factor_nonneg _ _)

end Realization
end Atlas
end Mott
