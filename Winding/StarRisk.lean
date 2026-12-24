module

public import Winding.StarGroup

/-! # Joint risk for neighboring dark clusters -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Star
set_option synthInstance.maxSize 512

open BoxGrid Atlas Chime
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S n g u L : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}
  {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {U V : Finset Point}
  {C : ℕ} {σ ε : ℝ}

abbrev shifts (V : Finset Point) := ∀ x : ↥V, ↥(ball 1 x.val)

def lookup (w : shifts V) (x : Point) : Point := if hx : x ∈ V then (w ⟨x,hx⟩).val else x

theorem nearby (w : shifts V) (x : Point) (hx : x ∈ V) : Near 1 x (lookup w x) := by
  rw [lookup,dite_eq_left hx]
  exact mem_ball.mp (w ⟨x,hx⟩).property

theorem shifts_size (V : Finset Point) : Fintype.card (shifts V) ≤ 27^V.card := by
  rw [Fintype.card_pi]
  refine le_trans (prod_le_pow_card univ _ 27 ?_) (by simp)
  intro X _
  rw [Fintype.card_coe]
  exact ball_card _ _

def night (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (X : Point) :=
  ∀ Y, Near 1 X Y → F.darkTest ℓ A P c Y

theorem night_witness (h : misses (night F ℓ A P) V c) :
    ∃ w : shifts V, misses (F.darkTest ℓ A P) (V.image (lookup w)) c := by
  have hh (x : ↥V) : ∃ y : ↥(ball 1 x.val), ¬F.darkTest ℓ A P c y.val := by
    have hn := h _ x.property
    unfold night at hn
    obtain ⟨y,hy⟩ := not_forall.mp hn
    exact ⟨⟨y,mem_ball.mpr (not_imp.mp hy).1⟩,(not_imp.mp hy).2⟩
  choose w hw using hh
  refine ⟨w,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [lookup,dite_eq_left hx]
  exact hw _

variable [Fintype ι]

theorem night_risk (hs : F.Season ℓ A C S ε) (hc : Costs ℓ M C S ε)
    (hp : F.Avoid ℓ A ε P) (hr : 216 ≤ ℓ.σ^2) (hv : Spread ℓ.b ℓ.n 1 V) (ha : Separated V) :
    (fair ι).law.event (misses (night F ℓ A P) V) ≤ (ε^16386)^V.card := by
  let E := fun w : shifts V => misses (F.darkTest ℓ A P) (V.image (lookup w))
  have hh (w : shifts V) (_ : w ∈ univ) : (fair ι).law.event (E w) ≤ (ε^32768)^V.card := by
    have hh := group_dark hp hc.positive hs.sound hc.crowded (move_group hv hr ha (nearby w))
    rwa [move_card ha (nearby w)] at hh
  have he := hc.positive
  have hl := hc.small
  refine ((fair ι).law.event_union univ E (fun c _ h => by
    obtain ⟨w,hw⟩ := night_witness h; exact ⟨w,mem_univ _,hw⟩)).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shifts_size V)) (by positivity)).trans ?_
  rw [Nat.cast_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 32768 = 16382+16386 by rfl,pow_add,← mul_assoc]
  have hq : ε^16382 ≤ (1/8:ℝ)^2 := (pow_le_pow_of_le_one he.le
    (by linarith) (by decide : 2 ≤ 16382)).trans (pow_le_pow_left₀ he.le hl _)
  exact mul_le_of_le_one_left (by positivity) (by push_cast; linarith)

end Mott.Wind.Star
