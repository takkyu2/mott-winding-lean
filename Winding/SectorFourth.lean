module

public import Winding.SectorLace
public import Winding.VoltageVariation

/-! # Fourth moment from the exposure of charged wires -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Sector
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {x p : α} {A B T : Finset α}
  (D : Switches ι α) {a b c : Toss ι} (h : ι → ℝ) {K : ℝ}

theorem mixed_short (hb : D.Built) (B : Finset α) :
    mixed D h B ≤ halfNorm D h univ * halfMass (signed D univ h) B := by
  rw [mixed,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by unfold halfMass; positivity)
  rw [← global_half D h hb,halfMass,halfMass]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by norm_num)

theorem load_mean (hb : D.Built) (hc : loop (D.run c) p = univ) :
    twins D univ p (halfMass (signed D univ h)) =
      (1/2) * (chance D univ p * exposure D p univ h) := by
  rw [← exposure_split D hc h,← twins_mul]
  refine twins_congr D fun a _ => ?_
  have hp : p ∉ off D univ p a := fun hh => (mem_sdiff.mp hh).2 (own _ _)
  rw [half_row D h hb,gates_all,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [cutTest,hp,false_and,flag_zero (not_false),not_false_eq_true,and_true,zero_add]
  ring

theorem global_fourth (hb : D.Built) (hc : loop (D.run c) p = univ) :
    twins D univ p (fun B => flow D univ h B ^ 4) ≤
    6 * halfNorm D h univ * (chance D univ p * exposure D p univ h) := by
  have he := twins_mono D (e := p) (T := univ) (F := mixed D h)
    (G := fun B => halfNorm D h univ * halfMass (signed D univ h) B)
    (fun _ _ => mixed_short D h hb _)
  rw [twins_mul,load_mean D h hb hc] at he
  linarith only [he,fourth_le D h hb hc]

theorem free_fourth (hb : D.Built) (hc : loop (D.run c) p = T)
    (ht : gates D T = univ) :
    twins D T p (fun B => flow D T h B ^ 4) ≤
    6 * halfNorm D h T * (chance D T p * exposure D p T h) := by
  obtain ⟨E,hE,hl,hr,hc',ha,ht'⟩ := amplify D hb hc ht
  have hR (x y : α) : resistance E univ p x y = resistance D T p x y := by
    rw [resistance,resistance,ha,ht']
  have hh := global_fourth E h hE hc'
  simp only [ht',ha,halfNorm,exposure,flow,signAt,gates_all,ht,hR,hl,hr] at hh ⊢
  exact hh

end Mott.Wind.Sector
