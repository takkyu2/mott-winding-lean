module

public import Winding.RestrictedSplit

/-! # The linear self moment persists after both restrictions -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

variable {s C K a d ξ : ℝ}

theorem on_giant (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 < t) (hb : 0 < β)
    (h : 2*β*t^2/U = s) (hs : 0 < s) (hr : 512*(t/U) ≤ 1)
    (ha : 0 < a) (hd : d ≤ ξ) (hC : 0 < C) (hK : 0 < K)
    (he : C*Real.exp (-(L:ℝ)) < a/2)
    (he' : 4*Real.exp (-(L:ℝ)) ≤ a/4)
    (hk : K*(L:ℝ)^4*Real.exp (-(L:ℝ)) ≤ a/2)
    (i : Axis) (hclass : a ≤ classI L (giantFlag ξ) (t/U) (beta s (t/U)) i / L)
    (htot : timedI L U t β i + timedJ L U t β i ≤ C*Real.exp (-(L:ℝ)))
    (hloss : timedI L U t β i -
      (∫ z in {z | pathOpposed i z.1}, pathSelf i z.1 ∂timedGibbs L U t β) ≤
        K*(L:ℝ)^4*Real.exp (-(L:ℝ))) :
    OnGiant L (timedGibbs L U t β) i a d (a/(4*baseCost s)) C K := by
  let μ := timedGibbs L U t β
  let G := {z : Timed L | giant d z.1.1}
  let A := {z : Timed L | pathOpposed i z.1}
  let Q := ∫ z in G ∩ A, pathSelf i z.1 ∂μ
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have h₀ : 0 < L := by omega
  have hg : MeasurableSet G := preimage_timed (fun p => giant d p.1)
  have hm : MeasurableSet A := preimage_timed _
  obtain ⟨hi,hxy,hn,ht'⟩ := restrict_total h₀ hu ht.le hb i G
  have hlow := hclass.trans (div_le_div_of_nonneg_right
    (selected_lower h₀ hu ht hb h hd i) (Nat.cast_nonneg _))
  have hmax := ht'.trans htot
  obtain ⟨hx,hy,hr₁,hr₂⟩ := ratio_interval ha hL hlow hn hmax he
  obtain ⟨hl₁,hl₂⟩ := restrict_loss hi (fun z => sum_nonneg fun _ _ => sq_nonneg _) hg hm
  have hl₃ := hl₂.trans hloss
  have hq : a/2*L ≤ Q := by
    unfold Q μ
    linarith only [hx,hl₃,hk,mul_le_mul_of_nonneg_left hL ha.le]
  have hp : a/(4*baseCost s)/(L:ℝ)^3 ≤ μ.real (G ∩ A) :=
    probability_lower hs hL ha he' hq
      (timed_bound hl hu ht hb h hs hr (fun p => giant d p.1 ∧ pathOpposed i p) i)
  have hd' := restrict_zero hg μ i
  exact ⟨hx,hxy,hn,hmax,hy,hr₁,hr₂,hg.inter hm,hp,hq,hd',hl₁,hl₃,
    crossing_error hC hK hL hn hmax hd' hl₁ hl₃⟩

end Mott.Wind.Time
