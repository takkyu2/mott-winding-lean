module

public import Winding.MobileRoute

/-! # A maximum on a proper portion of an actual tour must reach the collar -/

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
  {R : ℝ} {β : Type} {c : Toss ι}
/-- The second predecessor may equal the first. -/
def localMean (f : Perm α) (T A B : Finset α) (u : α → ℝ) : Prop :=
  ∀ x ∈ T, f x ∈ A → x ∈ A ∪ B ∧
    ∃ y ∈ T, y ∈ A ∪ B ∧ u x + u y = 2 * u (f x)

omit [Fintype α] in
theorem localMean.neg {u : α → ℝ} (h : localMean f T A B u) :
    localMean f T A B (fun x => -u x) := by
  intro x hx hi
  obtain ⟨h₁,y,h₂,h₃,h₄⟩ := h x hx hi
  exact ⟨h₁,y,h₂,h₃,by linarith only [h₄]⟩

theorem localMean.escape {u : α → ℝ} (h : localMean f T A B u)
    (hc : loop f p = T) (hp : p ∉ A) {x : α} (hx : x ∈ T) (hi : x ∈ A ∪ B) :
    ∃ y ∈ T, y ∈ B ∧ u x ≤ u y := by
  let S := T ∩ (A ∪ B)
  have hs : x ∈ S := mem_inter.mpr ⟨hx,hi⟩
  obtain ⟨z,hz,ht⟩ := exists_max_image S u ⟨x,hs⟩
  by_contra! hn
  have hT : T ∈ loops f := hc ▸ listed _ _
  let P := fun a => a ∈ S ∧ u a = u z
  have inner : ∀ a, P a → a ∈ A := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha.1
    exact (mem_union.mp h₂).resolve_right fun hb =>
      (hn a h₁ hb).not_ge ((ht _ hs).trans_eq ha.2.symm)
  have step : ∀ a, P (f a) → P a := by
    intro a ha
    have h₀ := (loop_closed hT a).mp (mem_inter.mp ha.1).1
    obtain ⟨h₁,y,h₂,h₃,h₄⟩ := h a h₀ (inner _ ha)
    have ha' : a ∈ S := mem_inter.mpr ⟨h₀,h₁⟩
    exact ⟨ha',le_antisymm (ht _ ha') (by
      linarith only [ht y (mem_inter.mpr ⟨h₂,h₃⟩),ha.2,h₄])⟩
  have hsame : f.SameCycle p z :=
    mem_loop.mp (hc.symm ▸ (mem_inter.mp hz).1)
  exact follow (A := fun a => ¬ P a) (fun ha => hp (inner _ ha)) hsame
    (fun a => mt (step a)) ⟨hz,rfl⟩

theorem localMean.drop {u : α → ℝ} (h : localMean f T A B u)
    (hc : loop f p = T) (hp : p ∉ A) {x y : α}
    (hx : x ∈ T) (hi : x ∈ A ∪ B) (hy : y ∈ T) (hj : y ∈ A ∪ B)
    (he : ∀ a ∈ T, a ∈ B → ∀ b ∈ T, b ∈ B → (u a - u b)^2 ≤ R) :
    (u x - u y)^2 ≤ R := by
  obtain ⟨a,ha,ha',ht⟩ := h.escape hc hp hx hi
  obtain ⟨b,hb,hb',hd⟩ := h.neg.escape hc hp hy hj
  obtain ⟨c,hc',hc'',ht'⟩ := h.escape hc hp hy hj
  obtain ⟨d,hd',hd'',hd'''⟩ := h.neg.escape hc hp hx hi
  rcases le_total (u y) (u x) with h₀|h₀
  · exact le_trans (pow_le_pow_left₀ (sub_nonneg.mpr h₀)
      (sub_le_sub ht (neg_le_neg_iff.mp hd)) 2) (he a ha ha' b hb hb')
  rw [← neg_sq,neg_sub]
  exact le_trans (pow_le_pow_left₀ (sub_nonneg.mpr h₀)
    (sub_le_sub ht' (neg_le_neg_iff.mp hd''')) 2) (he c hc' hc'' d hd' hd'')

end Mott.Wind.Mobile
