module

public import Winding.Height

/-! # Work of one primal bond against the dual height difference -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
variable {d n : ℕ} {G : Point → Prop}
variable {g c z : ℕ} [NeZero L]
variable {U P : Site L → ℝ}
variable {e : Axis}

def altitude (ℓ : Layout H) (i e : Axis) (U P : Site L → ℝ) (s : Site L) : ℝ :=
  height ℓ i e (tariff i U P) s

omit [NeZero L] in
theorem height_delta (hs : strip ℓ i s) (ht : strip ℓ i t) (hd : separation s t ≤ 1) :
    (altitude ℓ i e U P s - altitude ℓ i e U P t)^2 ≤ 1 := by
  have hx := (height_step (q := tariff i U P) (e := e) hs hd).trans
    (Nat.add_le_add_left (tariff_le _ _ _ _) _)
  have hy := (height_step (q := tariff i U P) (e := e) ht
    ((sep_symm _ _).trans_le hd)).trans (Nat.add_le_add_left (tariff_le _ _ _ _) _)
  have h₁ : altitude ℓ i e U P t ≤ altitude ℓ i e U P s + 1 := by
    unfold altitude; exact_mod_cast hx
  have h₂ : altitude ℓ i e U P s ≤ altitude ℓ i e U P t + 1 := by
    unfold altitude; exact_mod_cast hy
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [h₁],
    by linarith only [h₂]⟩ : |altitude ℓ i e U P s - altitude ℓ i e U P t| ≤ 1) 2).trans_eq
    (one_pow _)

omit [NeZero L] in
theorem height_flat {s' : Site L} (hs : strip ℓ i s) (ht : strip ℓ i t) (hd : separation s t ≤ 1)
    (hd₁ : separation s s' ≤ 2) (hd₂ : separation t s' ≤ 2)
    (hn : ¬controlsEdges i U P s') : altitude ℓ i e U P s = altitude ℓ i e U P t := by
  have h₁ : tariff i U P s = 0 := by_contra fun h => hn (tariff_paid h hd₁)
  have h₂ : tariff i U P t = 0 := by_contra fun h => hn (tariff_paid h hd₂)
  have hx := height_step (q := tariff i U P) (e := e) hs hd
  have hy := height_step (q := tariff i U P) (e := e) ht ((sep_symm _ _).trans_le hd)
  rw [h₁,add_zero] at hx
  rw [h₂,add_zero] at hy
  exact congrArg Nat.cast (le_antisymm hy hx)

omit [NeZero L] in
theorem work_bound {s' t' : Site L}
    (hs : strip ℓ i s) (ht : strip ℓ i t) (hd : separation s t ≤ 1)
    (hd₁ : separation s s' ≤ 2) (hd₂ : separation t s' ≤ 2)
    (he : separation s' t' ≤ 1) (hp : 0 ≤ P s') :
    32*(L:ℝ)*((altitude ℓ i e U P s - altitude ℓ i e U P t)*increment i U s' t') ≤
      (16*(L:ℝ))^2 * P s' + 1 := by
  by_cases hn : controlsEdges i U P s'
  · have h₁ := height_delta (e := e) (U := U) (P := P) hs ht hd
    have h₂ := mul_le_mul_of_nonneg_left (hn _ he) (sq_nonneg (16*(L:ℝ)))
    linarith only [h₁,h₂,sq_nonneg (16*(L:ℝ)*increment i U s' t' -
      (altitude ℓ i e U P s - altitude ℓ i e U P t))]
  rw [height_flat hs ht hd hd₁ hd₂ hn,sub_self,zero_mul,mul_zero]
  positivity

end Passage
end Mott.Wind
