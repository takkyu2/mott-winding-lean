module

public import Winding.MobileDamage

/-! # The deletion cost includes the resistance of both inputs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
omit [Fintype α] in
theorem deletion_cuts (hr : Rule D J) (T : Finset α) (a : Toss ι)
    (hp : p ∉ C) (i : J T) :
    let E := circuit D (J T) a
    cutTest p (E.left i) C + cutTest p (E.right i) C ≤ 2 * flag (i.val ∉ J (T \ C)) := by
  change cutTest p (D.left i.val) C + cutTest p (D.right i.val) C ≤ _
  by_cases hi : i.val ∈ J (T \ C)
  · obtain ⟨hl,hr⟩ := (mem_gates D).mp (hr.inside _ hi)
    simp [cutTest,hp,(mem_sdiff.mp hl).2,(mem_sdiff.mp hr).2,hi,flag]
  rw [flag_one hi,mul_one]
  simp only [cutTest,hp,false_and,flag_zero (not_false),zero_add,not_false_eq_true,and_true]
  unfold flag
  split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem lost_scaled (S : Finset ι) (hL : 0 < L) (h : M → ℝ) :
    lost S (bounded L h) =
      (1 / (L + norm2 h)) * lost S h := by
  simp only [lost,bounded,div_pow,scale_sq hL,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem cuts_sum (hr : Rule D J) (T : Finset α) (a : Toss ι) (hp : p ∉ C) :
    let E := circuit D (J T) a
    ∑ i ∈ gates E T, rooted E q p T i ^ 2 *
      (cutTest p (E.left i) C + cutTest p (E.right i) C) ≤
      2 * lost (J (T \ C)) (voltageGap E q p T) := by
  let E := circuit D (J T) a
  have hg : gates E T = univ := circuit_gates D (hr.inside T) a
  unfold E at hg
  dsimp only
  rw [hg,lost,mul_sum]
  refine sum_le_sum fun i hi => ?_
  simp only [voltageGap,Probe.extend,hg,ite_eq_left hi]
  have he := mul_le_mul_of_nonneg_left (deletion_cuts D J hr T a hp i)
    (sq_nonneg (rooted E q p T i))
  exact he.trans_eq (by ring)

theorem fee_le_damage (hr : Rule D J) (ρ : α → ℝ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) (T : Finset α) (a : Toss ι) :
    fee D q J ρ p δ L T a * chance (circuit D (J T) a) T p ≤
      2 * twins (circuit D (J T) a) T p (deletion D q J ρ p δ L T a) := by
  let E := circuit D (J T) a
  let χ := selected E p ρ δ
  unfold deletion
  dsimp only [fee]
  simp_rw [lost_scaled _ hL,twins_mul]
  by_cases hz : χ T = 0
  · unfold χ E at hz; simp [tax,hz]
  obtain ⟨c,hc⟩ := (selection E ρ p hδ).real T hz
  have he := twins_mono E (T := T) (e := p)
    (F := fun B => ∑ i ∈ gates E T, rooted E q p T i ^ 2 *
      (cutTest p (E.left i) B + cutTest p (E.right i) B))
    (G := fun B => 2 * lost (J (T \ B)) (voltageGap E q p T))
    (fun b _ => cuts_sum D q J hr T a (p := p) (C := off E T p b)
      (fun h => (mem_sdiff.mp h).2 (own _ _)))
  rw [exposure_split E hc,twins_mul] at he
  have hn := power_nonneg E q p T
  have hh := mul_le_mul_of_nonneg_left he
    (show 0 ≤ χ T ^ 2 / (L + powerAt E q p T) by positivity)
  unfold tax billAt powerAt
  unfold χ powerAt E at hh
  convert hh using 1 <;> ring

end Mott.Wind.Mobile
