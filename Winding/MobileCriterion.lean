module

public import Winding.MobileLinear

/-! # Uniform square-root winding under two averaged cost bounds -/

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
def source (p : α) (a : Toss ι) :=
  let T := loop (D.run a) p
  powerAt (circuit D (J T) a) q p T

theorem prospect_lower (hδ : 0 < δ) (E : Toss ι → Prop)
    (he : ∀ c, E c → 6*δ ≤ netCharge ρ (loop (D.run c) p) ∧
      L ≤ z * source D q J p c) :
    (fair ι).law.event E ≤ prospect D q J ρ p δ z (6*δ) L := by
  rw [Weighted.event_flag]
  refine Weighted.eval_mono _ fun c _ => ?_
  dsimp only [Detect.potential]
  by_cases h : E c
  · have hh := he c h
    let T := loop (D.run c) p
    have hy : ∃ b, loop ((circuit D (J T) c).run b) p = T :=
      ⟨Freeze.slice _ c,Freeze.realized D (a := c) (p := p) rfl _⟩
    unfold source at hh
    rw [flag_one h,flag_one hh,selected,ite_eq_left hy,withMass,
      ramp_full (by positivity) (by linarith [hh.1])]
    norm_num
  rw [flag_zero h]
  exact mul_nonneg (sq_nonneg _) (flag_nonneg _)

theorem criterion {M P t : ℝ} (hδ : 0 < δ) (ha : 0 < z)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hP : 0 < P) :
    ∃ v b : ℝ, 0 < v ∧ 0 < b ∧
      ∀ {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
        (D : Switches ι α) (q ρ : α → ℝ) (J : Finset α → Finset ι)
        (p : α) (L : ℝ) (E : Toss ι → Prop),
        D.Built → Rule D J → Distribution ρ → 0 < L →
        (∀ c, E c → 6*δ ≤ netCharge ρ (loop (D.run c) p) ∧ L ≤ z * source D q J p c) →
        P ≤ (fair ι).law.event E → expense D q J ρ p δ L ≤ M →
        (∀ n, overrun D q J ρ p δ L n ≤ t) →
        b ≤ Detect.probability D q ρ δ v L := by
  obtain ⟨K,v,b,hK,hv,h1,hb,h⟩ := thresholds hδ ha (by positivity : 0 < 6*δ)
    (show 0 ≤ buffer δ t by unfold buffer; positivity) (by positivity : 0 ≤ 2*M) hP
  refine ⟨v,b,hv,hb,?_⟩
  intro α ι _ _ _ D q ρ J p L E hD hr hρ hL he hh hm hs
  exact h _ _ _ _ (hh.trans (prospect_lower D q J hδ E he)) le_rfl
    (mul_le_mul_of_nonneg_left hm (by norm_num))
    (linear D q J hD hr hρ p hL ha hK (by positivity) hδ hv h1 hs)

end Mott.Wind.Mobile
