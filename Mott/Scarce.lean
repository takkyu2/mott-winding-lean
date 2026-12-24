module

public import Mott.PlotLimit

/-! # Conditional lower bound on the total mass of long single-occupancy participants -/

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

theorem reaches (hs : number u s = 1)
    (hl : Live (F.machine.run c) (F.smallPins ℓ A) (sectionAt (0,0) (resident u s))) (t : ℕ) :
    1 ≤ Tip.member (u,σ c) t s + F.toll ℓ A u t c s := by
  by_cases he : Long t (σ c) (resident u s)
  · exact le_add_of_le_of_nonneg (flag_one (a := Tip.Seen (u,σ c) s ∧ _) ⟨hs,he⟩).symm.le
      (F.toll_nonneg ℓ A u t c s)
  have hh := live_short (u := sectionAt (0,0)) (h.period c) (by positivity) hl (le_of_not_gt he)
  apply le_add_of_nonneg_of_le (flag_nonneg _)
  apply Eq.le
  exact (flag_one ⟨hs,shadow_mono (F.pins_sub ℓ A) _ _ hh⟩).symm

theorem deficit (s : Site L) (t : ℕ) :
    (fair ι).law.eval (fun c => 1 - Tip.member (u,σ c) t s) ≤
      flag (¬ℓ.useful A (parent H (coords s))) + ε +
        (fair ι).law.eval (fun c => F.toll ℓ A u t c s) := by
  have hn (c : Toss ι) : 0 ≤ Tip.member (u,σ c) t s := flag_nonneg _
  have hp := h.costs.positive
  by_cases hu : ℓ.useful A (parent H (coords s))
  swap
  · rw [flag_one hu]
    refine ((fair ι).law.eval_upper (fair ι).total (a := 1)
      (fun c _ => sub_le_self _ (hn c))).trans ?_
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hp.le)
      ((fair ι).law.eval_nonneg fun c _ => F.toll_nonneg _ _ _ _ _ _)
  have hs := h.only s hu
  obtain ⟨hz,hb⟩ := h.at_origin hs
  have ha := (h.avoid ⟨_,hu⟩).single hp h.costs.spatial hz (hb.symm ▸ hu)
  rw [flag_zero (not_not.mpr hu),zero_add]
  refine le_trans ?_ (add_le_add_left ha _)
  rw [Weighted.event_flag,← Weighted.eval_add]
  refine (fair ι).law.eval_mono fun c _ => ?_
  by_cases he : Live (F.machine.run c) (F.smallPins ℓ A) (sectionAt (0,0) (resident u s))
  · rw [flag_zero (not_not.mpr he),zero_add]
    exact sub_le_iff_le_add'.mpr (h.reaches hs he t)
  rw [flag_one he]
  exact (sub_le_self _ (hn c)).trans (le_add_of_nonneg_right (F.toll_nonneg _ _ _ _ _ _))

theorem scarce (t : ℕ) (hl : l ≤ ℓ.d) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval (fun i =>
      1 - Tip.density (u,σ c) t (ℓ.area L l i))) ≤
      ℓ.vacancy A 0 + ε + rush ℓ N M t / ℓ.space := by
  have he := (ℓ.whole L).eval_mono fun s _ => h.deficit s t
  rw [Weighted.eval_swap,Weighted.eval_add,Weighted.eval_add,h.zone.loss,
    Weighted.const_eval _ (ℓ.whole_total L),Weighted.eval_swap (ℓ.whole L) (fair ι).law] at he
  refine le_trans ?_ (he.trans (add_le_add_right
    ((fair ι).law.eval_upper (fair ι).total fun c _ => F.toll_pay h.zone A u t c) _))
  refine (fair ι).law.eval_mono fun c _ => le_of_eq ?_
  rw [Weighted.eval_sub,Weighted.const_eval _ (unif_total _),Weighted.eval_sub,
    Weighted.const_eval _ (ℓ.whole_total L)]
  exact congrArg (1 - ·) (Layout.area_plot L hl _)

end Realization
end Atlas
end Mott
