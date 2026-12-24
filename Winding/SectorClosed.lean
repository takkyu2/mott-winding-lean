module

public import Winding.SectorFourth

/-! # Reinserting the probability that the chosen support is closed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Sector
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {x p : α} {A B T : Finset α}
  (D : Switches ι α) {a b c : Toss ι} (h : ι → ℝ) {K : ℝ}

open Freeze

def closure (T : Finset α) :=
  (fair ι).law.event (fun a => sealed (D.run a) T)

def restricted (T : Finset α) (a : Toss ι) := circuit D (gates D T) a

def double (p : α) (F : Finset α → ℝ) (U : Finset (Finset α)) : ℝ :=
  if U.card = 2 then ∑ A ∈ U, if p ∈ A then 0 else F A else 0

theorem double_box (hp : p ∈ T) (F : Finset α → ℝ) (f : Perm α) :
    boxed T (double p F) f = if Twin f T p then F (T \ loop f p) else 0 := by
  by_cases hh : Twin f T p
  · rw [boxed,double,ite_eq_left (show sealed f T from hh.closed),ite_eq_left ((twin_iff hp).mpr hh).2,
      ite_eq_left hh,twin_shape hh,sum_pair (off_ne hh),ite_eq_left (own f p),
      ite_eq_right (show p ∉ T \ loop f p from fun h => (mem_sdiff.mp h).2 (own f p)),zero_add]
  rw [boxed,double,ite_eq_right hh]
  split
  next hs => exact ite_eq_right fun h => hh ((twin_iff hp).mp ⟨hs,h⟩)
  rfl

theorem scale_closed (hb : D.Built) (hs : sealed (D.run c) T)
    (F : Finset (Finset α) → ℝ) :
    (fair ι).law.eval (fun a => boxed T F (D.run a)) =
      (fair (gates D T)).law.eval (fun a => boxed T F ((restricted D T c).run a)) *
        closure D T := by
  rw [← Coins.avg_integral _ (gates D T)]
  have hv (v : Toss ι) (_ : v ∈ (fair ι).law.dom) := avg_sealed D T F hb hs v
  rw [Weighted.eval_congr _ hv,Weighted.eval_mul,← Weighted.event_flag,resample]
  rfl

theorem scale_twins (hb : D.Built) (hc : loop (D.run c) p = T) (F : Finset α → ℝ) :
    twins D T p F = twins (restricted D T c) T p F * closure D T := by
  have hp : p ∈ T := hc ▸ own _ _
  have he := scale_closed D hb (loop_closed (hc ▸ listed _ _)) (double p F)
  simp_rw [double_box hp] at he
  exact he

theorem scale_one (hb : D.Built) (hc : loop (D.run c) p = T) :
    chance D T p = chance (restricted D T c) T p * closure D T := by
  let F := fun U : Finset (Finset α) => flag (U.card = 1)
  have hp : p ∈ T := hc ▸ own _ _
  have hh (f : Perm α) : boxed T F f = flag (loop f p = T) := by
    rw [boxed,← single_iff hp]
    by_cases hs : sealed f T <;> simp [hs,F,flag]
  have he := scale_closed D hb (loop_closed (hc ▸ listed _ _)) F
  simp_rw [hh] at he
  exact he

theorem scale_pos (hb : D.Built) (hc : loop (D.run c) p = T) :
    0 < closure D T := by
  have he := chance_pos D hc
  rw [scale_one D hb hc] at he
  exact pos_of_mul_pos_right he (Weighted.event_nonneg _ _)

end Mott.Wind.Sector
