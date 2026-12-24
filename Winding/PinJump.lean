module

public import Winding.PinMiss

/-! # Pairing the change in trail charge with a missed cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)

def lost (f : Perm α) (P : Finset α) (x y : α) :=
  if missed f P ∈ loops f then
    (flag (x ∈ missed f P) - flag (y ∈ missed f P)) * ∑ z ∈ missed f P, q z
  else 0

theorem jump (hf : FlipAt f g x y) (h : covered f P) (hx : x ∈ missed g P) :
    contrast q f P x y = - lost q g P x y := by
  have hy := dead_other hf h hx
  have he := missed_loop hf h hx
  have hm : missed g P ∈ loops g := he.symm ▸ listed g x
  rw [lost,ite_eq_left hm,flag_one hx,flag_zero hy,sub_zero,one_mul,he,contrast]
  rw [he] at hy
  have hi (z : α) (hz : z ∈ loop g x) :
      -rest q f P (f z) = -rest q f P z + q z := by
    have hnp : z ∉ P := disjoint_left.mp (disjoint_missed g P) (he.symm ▸ hz)
    rw [rest_off q h hnp,trail]
    ring
  have hh := primitive_jump hf (mt mem_loop.mpr hy) (fun z => -rest q f P z) hi
  linarith only [hh]

theorem lost_swap (f : Perm α) (P : Finset α) (x y : α) :
    lost q f P y x = -lost q f P x y := by
  unfold lost
  split <;> ring

theorem missed_jump (hf : FlipAt f g x y) (h : covered f P) (hg : ¬covered g P) :
    contrast q f P x y = -lost q g P x y := by
  by_cases hx : x ∈ missed g P
  · exact jump q hf h hx
  have hy : y ∈ missed g P := by
    by_contra hn
    exact hg fun z => hf.live_mono (not_not.mp (mt mem_missed.mpr hx))
      (not_not.mp (mt mem_missed.mpr hn)) (h z)
  rw [← neg_inj,← contrast_swap, jump q hf.swap h hy,lost_swap]

theorem lost_zero (hf : FlipAt f g x y) (h : ¬covered g P) :
    lost q f P x y = 0 := by
  rw [lost]
  split
  next hm =>
    have he : x ∈ missed f P ↔ y ∈ missed f P :=
      ⟨fun hx => Classical.byContradiction fun hy => h (covered_join hf hm hx hy),
       fun hy => Classical.byContradiction fun hx => h (covered_join hf.swap hm hy hx)⟩
    rw [he,sub_self,zero_mul]
  rfl

def balance (f : Perm α) (P : Finset α) (x y : α) :=
  if covered f P then contrast q f P x y else lost q f P x y

theorem balance_flip (hf : FlipAt f g x y) (hne : x ≠ y) (P : Finset α) :
    balance q f P x y + balance q g P x y = 0 := by
  unfold balance
  split_ifs with h h' h'
  · exact eq_neg_iff_add_eq_zero.mp (contrast_full q hf hne h h')
  · exact eq_neg_iff_add_eq_zero.mp (missed_jump q hf h h')
  · rw [missed_jump q hf.symm h' h,add_neg_cancel]
  rw [lost_zero q hf h',lost_zero q hf.symm h,add_zero]

end Mott.Wind.Pinned
