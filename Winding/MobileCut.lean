module

public import Winding.DetectSingle
public import Winding.FrozenBudget

/-! # Fields allowed to read frozen switches, and the cut identity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a : Toss ι} {p : α}
  (D : Switches ι α) (n : Bifun α)
  (R : Toss ι → Finset α → ι → ℝ)
  (G : Toss ι → Finset α → Finset (Finset α) → ℝ)
  (m : Bifun α) (F : Finset α → ℝ)

/-- Flipping a switch with nonzero coefficient may not alter the field on a
larger support. This includes the support itself. -/
def Stable (R : Toss ι → Finset α → ι → ℝ) :=
  ∀ a T i, R a T i ≠ 0 → ∀ U, T ⊆ U → R (Probe.turn i a) U = R a U

def Compatible :=
  ∀ a T i V, R (Probe.turn i a) T i * G (Probe.turn i a) T V = R a T i * G a T V

omit [Fintype ι] [Fintype α] in
theorem own_flip (h : Stable R) (a : Toss ι) (T : Finset α) (i : ι) :
    R (Probe.turn i a) T i = R a T i := by
  by_cases he : R a T i = 0
  swap
  · rw [h _ _ _ he _ Subset.rfl]
  by_contra hn
  have hz := h _ _ _ ((Ne.trans_eq hn he) : R (Probe.turn i a) T i ≠ 0) T Subset.rfl
  rw [turn_twice] at hz
  exact hn (congrFun hz.symm i)

omit [Fintype ι] [Fintype α] in
theorem compatible_of (h : Stable R)
    (hg : ∀ a T i, R a T i ≠ 0 → ∀ V, G (Probe.turn i a) T V = G a T V) :
    Compatible R G := by
  intro a T i V
  rw [own_flip R h]
  by_cases hz : R a T i = 0
  · simp only [hz,zero_mul]
  rw [hg a T i hz]

theorem cut_once (hb : D.Built) (hn : Skew n) (hg : Compatible R G) (a : Toss ι) (i : ι) :
    2 * cutCost D n (R (Probe.turn i a)) (G (Probe.turn i a)) (Probe.turn i a) i =
    pairAll (D.run a) (fun A B => skewAt D i A B * (R a (A ∪ B) i *
      n A B * G a (A ∪ B) (outside (D.run a) (A ∪ B)))) := by
  rw [Probe.cut_once D n _ _ hb hn]
  refine pair_congr fun A B _ _ _ => ?_
  rw [mul_right_comm (R _ _ i) (n A B),hg,mul_right_comm (R a _ i)]

end Mott.Wind.Mobile
