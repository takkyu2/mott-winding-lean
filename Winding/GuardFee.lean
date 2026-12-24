module

public import Winding.GuardValid

/-! # Fixed coefficients for averaging the guarded circuit estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open Probe Level Detect
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (q : α → ℝ) {ρ : α → ℝ}
  {v : Finset α → ℝ} {J M Z δ a K w L x b : ℝ}

def balance (δ a J M K x G R : ℝ) : Prop :=
  premium δ a K (6*δ) x * (G - (1+a)/K*M) ≤
    x^2 * Detect.overhead δ J M + charge δ a K (6*δ) x * R

theorem balance.average {Ω : Type} (μ : Weighted Ω) (hμ : μ.total = 1)
    (G R : Ω → ℝ) (h : ∀ c ∈ μ.dom, balance δ a J M K x (G c) (R c)) :
    balance δ a J M K x (μ.eval G) (μ.eval R) := by
  unfold balance at *
  have ht := μ.eval_mono h
  simp only [Weighted.eval_mul,Weighted.eval_sub,Weighted.eval_const,Weighted.eval_add,hμ,mul_one] at ht
  exact ht

theorem balance.mono {G G' R R' : ℝ} (h : balance δ a J M K x G R)
    (hδ : 0 < δ) (ha : 0 < a) (hK : 0 < K) (hx : 0 < x)
    (hg : G' ≤ G) (hr : R ≤ R') : balance δ a J M K x G' R' :=
  by
    unfold balance at *
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hg _) (premium_pos hδ ha hK
      (by positivity : 0 < 6*δ) hx).le).trans
      (h.trans <| add_le_add le_rfl (mul_le_mul_of_nonneg_left hr
        (charge_pos hδ ha hK (by positivity) hx).le))

theorem thresholds (hδ : 0 < δ) (ha : 0 < a) (hj : 0 ≤ J) (hm : 0 ≤ M) (hz : 0 < Z) :
    ∃ K x b : ℝ, 0 < K ∧ 0 < x ∧ x ≤ 1 ∧ 0 < b ∧
      ∀ G R, Z ≤ G → balance δ a J M K x G R → b ≤ R := by
  obtain ⟨K,x,b,hk,hx,h₁,hb,h⟩ := Detect.thresholds hδ ha (by positivity : 0 < 6*δ) hj hm hz
  exact ⟨K,x,b,hk,hx,h₁,hb,fun G R hg => h G J M R hg le_rfl le_rfl⟩

end Mott.Wind.Guard
