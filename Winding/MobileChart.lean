module

public import Winding.MobileMax

/-! # Local removal of an exact charge and the interior gate drop -/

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
/-- Around the inner set A every incoming edge has an exact charge, and
both outputs of a live switch have the same local coordinate. -/
structure Chart (c : Toss ι) (T : Finset α) (p : α) (A B : Finset α) (g : α → ℝ) : Prop where
  away : p ∉ A
  pred : ∀ x ∈ T, D.run c x ∈ A → x ∈ A ∪ B
  step : ∀ x ∈ T, D.run c x ∈ A → g x - g (D.run c x) = centered T p q x
  pair : ∀ j ∈ gates D T,
    D.run c (D.left j) ∈ A ∨ D.run c (D.right j) ∈ A →
    D.run c (D.left j) ∈ A ∧ D.run c (D.right j) ∈ A ∧
      g (D.run c (D.left j)) = g (D.run c (D.right j))

def lifted (T : Finset α) (p : α) (g : α → ℝ) := fun x => voltage D q T p x + g x

variable {g : α → ℝ}

theorem chart_edge (hb : D.Built) (hc : loop (D.run c) p = T)
    (h : Chart D q c T p A B g) {x : α} (hx : x ∈ T) (hi : D.run c x ∈ A) :
    lifted D q T p g x - lifted D q T p g (D.run c x) =
      signed D T (rooted D q p T) x := by
  rw [along D q hb hc hx,← h.step _ hx hi]
  unfold lifted
  ring

theorem chart_gate (hb : D.Built) (hc : loop (D.run c) p = T)
    (h : Chart D q c T p A B g) (hj : j ∈ gates D T)
    (hi : D.run c (D.left j) ∈ A ∨ D.run c (D.right j) ∈ A) :
    let u := lifted D q T p g
    D.left j ∈ A ∪ B ∧ D.right j ∈ A ∪ B ∧
    u (D.left j) - u (D.run c (D.left j)) = rooted D q p T j ∧
    u (D.right j) - u (D.run c (D.right j)) = -rooted D q p T j ∧
    u (D.run c (D.left j)) = u (D.run c (D.right j)) := by
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
  obtain ⟨h₁,h₂,h₃⟩ := h.pair _ hj hi
  exact ⟨h.pred _ hl h₁,h.pred _ hr h₂,
    (chart_edge D q hb hc h hl h₁).trans (by rw [signed_left D hb,ite_eq_left hj]),
    (chart_edge D q hb hc h hr h₂).trans (by rw [signed_right D hb,ite_eq_left hj]),
    congrArg₂ (· + ·) (voltage_flat D q hb hc j hj) h₃⟩

theorem chart_mean (hb : D.Built) (hc : loop (D.run c) p = T)
    (h : Chart D q c T p A B g) :
    localMean (D.run c) T A B (lifted D q T p g) := by
  intro x hx hi
  have h₀ := h.pred _ hx hi
  refine ⟨h₀,?_⟩
  by_cases hd : ∃ j ∈ gates D T, D.left j = x ∨ D.right j = x
  · obtain ⟨j,hj,hx'⟩ := hd
    obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
    rcases hx' with rfl|rfl
    · obtain ⟨_,h₁,h₂,h₃,h₄⟩ := chart_gate D q hb hc h hj (.inl hi)
      exact ⟨_,hr,h₁,by linarith only [h₂,h₃,h₄]⟩
    obtain ⟨h₁,_,h₂,h₃,h₄⟩ := chart_gate D q hb hc h hj (.inr hi)
    exact ⟨_,hl,h₁,by linarith only [h₂,h₃,h₄]⟩
  have he : signed D T (rooted D q p T) x = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [ite_eq_right (show D.left j ≠ x from fun he => hd ⟨j,hj,.inl he⟩),
      ite_eq_right (show D.right j ≠ x from fun he => hd ⟨j,hj,.inr he⟩), sub_self]
  exact ⟨x,hx,h₀,by linarith only [chart_edge D q hb hc h hx hi,he]⟩

theorem collar (hb : D.Built) (hc : loop (D.run c) p = T)
    (h : Chart D q c T p A B g) (hj : j ∈ gates D T)
    (hi : D.run c (D.left j) ∈ A)
    (he : ∀ a ∈ T, a ∈ B → ∀ b ∈ T, b ∈ B →
      (lifted D q T p g a - lifted D q T p g b)^2 ≤ R) :
    4 * rooted D q p T j ^ 2 ≤ R := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := chart_gate D q hb hc h hj (.inl hi)
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
  have hm := (chart_mean D q hb hc h).drop hc h.away hl h₁ hr h₂ he
  have hs : lifted D q T p g (D.left j) - lifted D q T p g (D.right j) =
      2 * rooted D q p T j := by linarith only [h₃,h₄,h₅]
  rw [hs,mul_pow] at hm
  norm_num at hm
  exact hm

end Mott.Wind.Mobile
