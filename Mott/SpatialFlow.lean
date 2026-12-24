module

public import Mott.Refinement

/-! # A spatial trace inequality uniform in the number and side of the base boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

variable {A : Point → Prop}

variable {r : Point → Prop} {w e : Point → ℝ} {C : ℝ}

variable {G : ℕ → Point → Prop} {s K : ℝ} {h : ℕ}
  {U : Finset E} {f : E → Point}


def spatialCost (b : ℕ) (s : ℝ) (B : ℕ) (C : ℝ) :=
  (2 + 12 * price b s) * expenseFactor B C

theorem spatialCost_nonneg (b : ℕ) (s : ℝ) (B : ℕ) (hc : 0 ≤ C) :
    0 ≤ spatialCost b s B C :=
  mul_nonneg (add_nonneg zero_le_two (mul_nonneg (by norm_num) (price_nonneg _ _)))
    (expenseFactor_nonneg _ hc)

namespace Terrain
variable (D : Terrain H B (G 0) r w e C)
include D

theorem land (hh : H = b^h) (hr : Regime b s) (hl : Layered b d G) :
    Landscape b (h+d) s (refined b h G) (patched H B r w) (paid B C e) := by
  subst H
  exact ⟨hr,hl.refine h,D.nonneg,fun hx hy =>
    D.adjacent (refined_zero.mp hx) (refined_zero.mp hy)⟩

theorem anchor (hh : H = b^h) (hb : 0 < b) (hs : 2 ≤ s)
    {Z : Finset Point} (hz : Sparse b d s 1 Z id) (hi : ∀ z ∈ Z, Inside b d o G z)
    (hw : ∀ x, parent H x ∈ Z → r x → w x = 0)
    {M : ℝ} (hm : M ≤ 2*Z.card) :
    Anchored b (h+d) s o (refined b h G) (patched H B r w) M := by
  subst H
  have hp : 0 < b^h := by positivity
  refine ⟨Z.image (corner (b^h)),?_,?_,?_⟩
  · exact (hz.image (fun z _ => parent_corner hp z) (q := parent (b^h) ∘ id)).refine hs
  · intro x hx
    have he : parent (b^h) x ∈ Z := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rwa [parent_corner hp]
    obtain ⟨y,hy,hk,ha⟩ := D.same (hi _ he).bottom
    exact ⟨Inside.refine hb (hi _ he),ha.trans (hw y (by rwa [hy]) hk)⟩
  rwa [card_image_of_injective _ (corner_inj hp)]

theorem sample (hh : H = b^h) (hr : Regime b s) (hs : 2 ≤ s) (hl : Layered b d G)
    (hK : 0 ≤ K) (ha : Sparse b d s K U (parent H ∘ f))
    (hf : ∀ i ∈ U, Inside b d o G (parent H (f i)) ∧ Safe H (32*B) (G 0) (f i) ∧ r (f i))
    {Z : Finset Point} (hz : Sparse b d s 1 Z id) (hi : ∀ z ∈ Z, Inside b d o G z)
    (hw : ∀ x, parent H x ∈ Z → r x → w x = 0)
    {M : ℝ} (hm : M ≤ 2*Z.card) (hu : (U.card:ℝ) ≤ K*M)
    {D₀ : ℝ} (he : ∀ V : Finset Point, ∑ z ∈ V, e z ≤ D₀) :
    ∑ i ∈ U, w (f i)^2 ≤ spatialCost b s B C * K * D₀ := by
  subst H
  have H' := D.land rfl hr hl (h := h)
  have ht := H'.samples (ha.refine hs) hK
    (fun i h' => Inside.refine H'.pos (hf i h').1)
    (D.anchor rfl H'.pos hs hz hi hw hm) hu zero_le_one (w := w ∘ f)
    (fun i h' => (D.point (hf i h').2.1 (hf i h').2.2).trans_eq (one_mul _).symm)
  rw [mul_one] at ht
  have hp := price_nonneg b s
  refine ht.trans (le_trans (mul_le_mul_of_nonneg_left (D.budget _ he)
    (by positivity : 0 ≤ (2+12*price b s)*K)) ?_)
  unfold spatialCost; exact le_of_eq (by ring)

end Terrain
end BoxGrid
end Mott
