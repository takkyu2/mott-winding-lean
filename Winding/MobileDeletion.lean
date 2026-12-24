module

public import Winding.MobileLost

/-! # Charging only parent voltage at gates deleted by the departing cycle -/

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
def deletion (ρ : α → ℝ) (p : α) (δ L : ℝ) (T : Finset α) (a : Toss ι) (C : Finset α) :=
  let E := circuit D (J T) a
  selected E p ρ δ T ^ 2 * lost (J (T \ C)) (bounded L (voltageGap E q p T))

def shiftCost (ρ : α → ℝ) (p : α) (δ L : ℝ) (T : Finset α) (a : Toss ι) (C : Finset α) :=
  let E := circuit D (J T) a
  selected E p ρ δ T ^ 2 * norm2
    (bounded L (voltageGap E q p (T \ C)) - bounded L (voltageGap E q p T))

theorem withMass_mono (hρ : Distribution ρ) (hδ : 0 < δ) (hs : U ⊆ T) :
    withMass δ ρ U ^ 2 ≤ withMass δ ρ T ^ 2 := by
  apply pow_le_pow_left₀ (ramp_pos _ _)
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right (hρ.mono hs) _) (by positivity)))

omit [Fintype ι] in
theorem margin_le (hρ : Distribution ρ) (hδ : 0 < δ) (hp : p ∈ U) (C : Finset α) (a : Toss ι) :
    margin D J ρ δ U C a ≤ selected (circuit D (J (U ∪ C)) a) p ρ δ (U ∪ C) ^ 2 := by
  unfold margin
  by_cases he : admitted (circuit D (J (U ∪ C)) a) (U ∪ C)
  · rw [flag_one he,mul_one]
    obtain ⟨c,hc⟩ := he
    rw [selected,ite_eq_left ⟨c,identify hc (mem_union_left _ hp)⟩]
    exact withMass_mono hρ hδ subset_union_left
  rw [flag_zero he,mul_zero]
  exact sq_nonneg _

theorem toll_le (hb : D.Built) (hρ : Distribution ρ) (hδ : 0 < δ) (hL : 0 < L)
    (hc : loop (D.run a) p = U) (hd : Disjoint U C) :
    toll D q J ρ p δ L a U C ≤
      320 * (shiftCost D q J ρ p δ L (U ∪ C) a C + deletion D q J ρ p δ L (U ∪ C) a C) := by
  let M := J (U ∪ C)
  let E := circuit D M a
  have hs := loop_closed (show U ∈ loops (D.run a) from hc ▸ listed _ _)
  have hl : live D U p M a := ⟨_,Freeze.realized D hc M⟩
  have hm := margin_le D J hρ hδ (show p ∈ U from hc ▸ own _ _) C a
  have he : (U ∪ C) \ C = U := by rw [union_comm,sdiff_ab hd.symm]
  dsimp only [toll,common,shiftCost,deletion]
  rw [he,price_eq D q hb hs hl _ hL]
  refine (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num) (lost_nonneg _ _))).trans ?_
  have hw := lost_diff (J U) (bounded L (voltageGap E q p U))
    (bounded L (voltageGap E q p (U ∪ C)))
  have hz := mul_le_mul_of_nonneg_right hw (sq_nonneg (selected E p ρ δ (U ∪ C)))
  unfold E M at hz
  linarith only [hz]

end Mott.Wind.Mobile
