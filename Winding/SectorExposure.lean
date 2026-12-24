module

public import Winding.SectorClosed

/-! # A fourth moment on an arbitrary realizable support, using only the mean exposure -/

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

theorem resistance_eq (hb : D.Built) (hc : loop (D.run c) p = T) (x y : α) :
    resistance D T p x y = resistance (restricted D T c) T p x y := by
  rw [resistance,resistance,scale_twins D hb hc,scale_one D hb hc,
    mul_div_mul_right _ _ (scale_pos D hb hc).ne']

theorem exposure_eq (hb : D.Built) (hc : loop (D.run c) p = T) :
    exposure (restricted D T c) p T (fun j => h j.val) = exposure D p T h := by
  have ht : gates (restricted D T c) T = univ := circuit_gates D Subset.rfl _
  simp only [exposure,ht,← resistance_eq D hb hc]
  exact Finset.sum_attach (gates D T) (fun j => h j ^ 2 *
    (resistance D T p p (D.left j) + resistance D T p p (D.right j)))

theorem support_fourth (hb : D.Built) (hc : loop (D.run c) p = T) :
    twins D T p (fun B => flow D T h B ^ 4) ≤
      6 * halfNorm D h T * (chance D T p * exposure D p T h) := by
  let E := restricted D T c
  let g : gates D T → ℝ := fun j => h j.val
  have ht : gates E T = univ := circuit_gates D Subset.rfl _
  have he : E.Built := circuit_built D hb _ _
  have hf (B : Finset α) : flow E T g B = flow D T h B := cut_flow D Subset.rfl c h B
  have hn : halfNorm E g T = halfNorm D h T := by
    rw [halfNorm,ht]
    exact Finset.sum_attach (gates D T) (fun j => h j ^ 2)
  have hm : exposure E p T g = exposure D p T h := exposure_eq D h hb hc
  have hw := free_fourth E g he (realized D hc _) ht
  simp only [hf,hn,hm] at hw
  rw [scale_twins D hb hc,scale_one D hb hc]
  apply le_trans (mul_le_mul_of_nonneg_right hw (Weighted.event_nonneg _ _))
  unfold E closure
  exact le_of_eq (by ring)

theorem support_cap (hb : D.Built) (hc : loop (D.run c) p = T)
    (hk : exposure D p T h ≤ K * halfNorm D h T)
    (hp : 0 < K) (hn : 0 < halfNorm D h T) :
    chance D T p * halfNorm D h T / 2 ≤
      twins D T p (fun B => cappedSquare (12 * K * halfNorm D h T) (flow D T h B)) := by
  let R := 12 * K * halfNorm D h T
  have hr : 0 < R := by unfold R; positivity
  have hi : twins D T p (fun B => flow D T h B ^ 2) =
      chance D T p * halfNorm D h T := isometry D hb hc _
  have hl := twins_mono D (e := p) (T := T)
    (F := fun B => R * flow D T h B ^ 2)
    (G := fun B => R * cappedSquare R (flow D T h B) + flow D T h B ^ 4)
    (fun _ _ => tail_capped)
  rw [twins_mul,hi,twins_add,twins_mul] at hl
  apply le_of_mul_le_mul_left _ hr
  dsimp only [R] at hl ⊢
  have he := chance_pos D hc
  linarith only [hl,support_fourth D h hb hc,
    mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 6 * halfNorm D h T * chance D T p)]

end Mott.Wind.Sector
