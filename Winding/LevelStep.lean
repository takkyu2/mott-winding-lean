module

public import Winding.Passage

/-! # Row differences from an auxiliary family of sparse boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
open BoxGrid Chime
open scoped Fin.NatCast
set_option synthInstance.maxSize 512

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}


theorem three_moves {a b t x y : ℝ} (h : a ≤ b) (ht : 0 ≤ t)
    (hm : y - x ≤ Real.sqrt t) :
    (b-a)^2 ≤ 3*(x-a)^2 + 3*(y-b)^2 + 3*t := by
  have hu : b - a ≤ (x-a) + (b-y) + Real.sqrt t := by linarith
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr h) hu 2)
  linarith only [sq_nonneg ((x-a)-(b-y)),sq_nonneg ((x-a) - Real.sqrt t),
    sq_nonneg ((b-y) - Real.sqrt t),Real.sq_sqrt ht]

variable [Fintype ι] (I : Current Y F.machine P c) {V : Finset Point}

def travelFee (ℓ : Layout H) := 12*ℓ.cost + 6*flight ℓ.B

theorem travelFee_pos (ℓ : Layout H) : 0 ≤ travelFee ℓ :=
  add_nonneg (mul_nonneg (by norm_num) ℓ.nonneg) (mul_nonneg (by norm_num) (flight_pos _))

theorem Frame.leg_sum (h : Frame F ℓ Y P c G) (i : Fin (M+1)) (hi : ℓ.light 1 V id)
    {f g : Point → Point} (he : ∀ X ∈ V, Leg I ℓ G i X (f X) (g X))
    (hm : levelAt I ℓ G i ≤ levelAt I ℓ G (finRotate _ i)) :
    V.card * (levelAt I ℓ G (finRotate _ i) - levelAt I ℓ G i)^2 ≤
      travelFee ℓ * Y.starts.card := by
  have hf : ℓ.light 1 V (parent H ∘ f) := Sparse.congr hi fun X hx => (he X hx).1
  have hg : ℓ.light 1 V (parent H ∘ g) := Sparse.congr hi fun X hx => (he X hx).2.1
  have hu := h.deviation I zero_le_one hf (fun X hx => (he X hx).2.2.1)
  have hv := h.deviation I zero_le_one hg (fun X hx => (he X hx).2.2.2.1)
  have hin : Set.InjOn f V := by
    intro X hX y hy hxy
    rw [← (he X hX).1,hxy,(he y hy).1]
  have hd := bill_sum I i (V.image f)
  rw [sum_image hin] at hd
  have hh := sum_le_sum (s := V) fun X hx =>
    three_moves hm (mul_nonneg (flight_pos ℓ.B) (bill_pos I i (f X))) (he X hx).2.2.2.2
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum] at hh
  rw [mul_one] at hu hv
  unfold travelFee
  linarith only [hh,hu,hv,mul_le_mul_of_nonneg_left (hd.trans (one_row I i)) (flight_pos ℓ.B),
    mul_le_mul_of_nonneg_left (one_row I i) ℓ.nonneg,
    mul_le_mul_of_nonneg_left (one_row I (finRotate _ i)) ℓ.nonneg]

theorem Frame.increment (h : Frame F ℓ Y P c G) (hh : 80*ℓ.B ≤ H) (i : Fin (M+1))
    (hs : ℓ.light 1 U id) (hu : ∀ X ∈ U, ℓ.trace G X) (hd : 0 ≤ δ)
    (hc : (Y.starts.card:ℝ)*(travelFee ℓ + δ^2) < U.card*δ^2) :
    levelAt I ℓ G (finRotate _ i) - levelAt I ℓ G i ≤ δ := by
  let V := U \ Y.starts.image F.box
  have hn : (U.card:ℝ) ≤ V.card + (Y.starts.card:ℝ) := by
    have hc' : U ⊆ V ∪ Y.starts.image F.box := by
      intro X hx
      by_cases hv : X ∈ Y.starts.image F.box
      · exact mem_union_right _ hv
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hv⟩)
    exact_mod_cast (card_le_card hc').trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  choose! f g hfg using fun X (hx : X ∈ V) =>
    passage I h hh i (hu X (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
  by_contra! he
  have hm := h.leg_sum I i (Sparse.mono hs (show V ⊆ U from sdiff_subset)) hfg
    (by linarith only [he,hd])
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd he.le 2)
    (Nat.cast_nonneg (α := ℝ) V.card)
  linarith only [hc,mul_le_mul_of_nonneg_right hn (sq_nonneg δ),hm,h₁]

end Mott.Wind
