module

public import Winding.RoadWork

/-! # The long-cycle inequality with the deterministic strip current -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Road
open Probe BoxGrid Chime Atlas Passage
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι]
  {L H g c z n k : ℕ} [NeZero L] {ℓ : Layout H} {i : Axis}
  {x y s t : Site L} {Q : Finset α → Site L → ℕ} {J C K : ℝ}
  {T A : Finset α} {u : ℕ → Site L}
variable {E : Site L → Site L → Finset α → ι → ℝ} {b : Site L → ι → ℝ}
  {W : ι → ℝ} {U : Site L → ℝ}


def areaCoeff (b : ℕ) := 1 / (8*(chartCount b:ℝ)^2)

theorem area_pos {b : ℕ} (hb : 0 < b) : 0 < areaCoeff b := by
  unfold areaCoeff chartCount; positivity

omit [NeZero L] in
theorem area_lower (h : Climb ℓ g c z L) :
    areaCoeff ℓ.b * (L:ℝ)^2 ≤ yieldArea ℓ := by
  have hb := h.radix.wide
  have hc : 0 < (chartCount ℓ.b:ℝ) := Nat.cast_pos.mpr
    (show 0 < chartCount ℓ.b by unfold chartCount; omega)
  have hv : (L:ℝ) ≤ chartCount ℓ.b * (stepSize ℓ:ℝ) := by exact_mod_cast charts_cover h
  have hx := pow_le_pow_left₀ (by positivity) hv 2
  have hw : (stepSize ℓ:ℝ) ≤ 8*((stepSize ℓ/4:ℕ):ℝ) := by
    exact_mod_cast (show stepSize ℓ ≤ 8*(stepSize ℓ/4) by have := width_pos h; omega)
  rw [areaCoeff,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),yieldArea]
  linarith only [hx,mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (chartCount ℓ.b:ℝ)^2 * (stepSize ℓ:ℝ) by positivity)]

variable [DecidableEq ι] {D : Switches ι α} {d : α → ℝ} {p : ℕ} [NeZero p] {e : Fin p ↪ α}
  {a : Fin p} {δ t₀ : ℝ}

theorem energy_work (h : Climb ℓ g c z L) (hk : 0 ≤ K) {w : α}
    (he : Reads Q E T i (voltageGap D d w T) U) :
    powerIn D (fieldFor ℓ i Q K E) d w T = duty ℓ i Q K T * yieldArea ℓ := by
  rw [← field_work h hk he,powerIn,gates,sum_filter]
  apply sum_congr rfl
  intro j _
  simp only [voltageGap,Probe.extend,mem_gates,mul_ite,mul_zero]

def overhead (H : ℕ) (δ C K : ℝ) :=
  Probe.price δ (congestion H C) (deviation H C K) (congestion H C)

theorem overhead_pos (hh : 0 < H) (hδ : 0 < δ) (hc : 0 < C) (hk : 0 ≤ K) :
    0 < overhead H δ C K :=
  price_pos hδ (congestion_pos hh hc)
    (mul_nonneg zero_le_two (travel_nn _ hc.le hk)) (congestion_pos hh hc)

theorem strip_gain (h : Climb ℓ g c z L) (i : Axis) (hq : Rates Q C)
    (hc : 0 < C) (hk : 0 ≤ K) (hq' : ∀ T s, Q T s ≤ 1)
    (he : ∀ s t, separation s t ≤ 1 → ∀ T j, |E s t T j| ≤ b s j)
    (hn : ∀ s j, 0 ≤ b s j)
    (hrow : ∀ s, ∑ j, b s j ≤ C) (hcol : ∀ j, ∑ s, b s j ≤ C)
    (hvar : ∀ s t, separation s t ≤ 1 → Changes (E s t) C)
    (hD : D.Built) (e : Fin p ↪ α) (d : α → ℝ) (P : Toss ι → Prop)
    (hδ : 0 < δ) (ht : 0 ≤ t₀)
    (hr : ∀ y k, ∃ U, Reads Q E (loop (D.run y) (e k)) i
      (voltageGap D d (e k) (loop (D.run y) (e k))) U)
    (hs : ∀ y, P y → 6*δ ≤ netCharge (uniformPin e) (loop (D.run y) (e a)) ∧
      duty ℓ i Q K (loop (D.run y) (e a)) = 1) :
    (2*t₀*(6*δ*yieldArea ℓ))*(fair ι).law.event P -
      t₀^2 * (overhead H δ C K * (L:ℝ)^3) ≤
    (fair ι).law.eval (fun y => Recorder.through Recorder.squares (Recorder.sizeCut p δ)
      e d (D.run y)) := by
  obtain ⟨⟨b',h₁,h₂,h₃⟩,h₄⟩ := field_charge h i hq hc.le hk hq' he hn hrow hcol hvar
  have hc' := congestion_pos ℓ.width hc
  have hd : 0 ≤ deviation H C K := mul_nonneg zero_le_two (travel_nn _ hc.le hk)
  have h₀ : 0 ≤ yieldArea ℓ := by unfold yieldArea; positivity
  rw [overhead,← price_mul]
  refine section_gain D _ e d hD a (fun T => duty ℓ i Q K T * yieldArea ℓ) P hc'.le
    (by positivity) (by positivity) h₁ h₂ h₃ h₄ hδ ht ?_ ?_ h₀ ?_
  · intro y k
    obtain ⟨U,hu⟩ := hr y k
    exact energy_work h hk hu
  · exact fun _ => mul_nonneg (ramp_pos _ _) h₀
  exact fun y hy => ⟨(hs y hy).1,by rw [(hs y hy).2,one_mul]⟩

end Mott.Wind.Road
