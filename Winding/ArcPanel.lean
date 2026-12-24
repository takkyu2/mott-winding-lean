module

public import Winding.ArcSample
public import Mott.Gather

/-! # Uniform finite-volume arc-kernel panel bound -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512

variable {H L p N M C S j l k m i : ℕ} [NeZero L] [NeZero p]
  {ε D c r Z ξ η α ρ δ : ℝ} {ℓ : Layout H} {Y : Weighted (Tip (Site L) p)}

def omitFraction (ℓ : Layout H) (D ε : ℝ) :=
  ℓ.risk 0 D (ε^15) + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3

theorem arc_panel (B : Panel ℓ N M C S ε D Y) (h : ℓ.Density l j)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*ℓ.space) (E : Finset (Fin p)) (t : ℕ) :
    Y.eval (arcHits E (ℓ.area L l)) ≤
      2 * (1/(ℓ.capacity:ℝ) + ε^4 +
        c * (((t:ℝ)+1)*absorberFactor H M/p + Y.eval (fun q => blindFraction E t q.2)) +
        omitFraction ℓ D ε) := by
  let a := 1/(ℓ.capacity:ℝ) + ε^4 + c * (((t:ℝ)+1)*absorberFactor H M/p)
  let g := fun A => 2 * (a + (ℓ.vacancy A 0 + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3))
  let f := fun q : Tip (Site L) p =>
    arcHits E (ℓ.area L l) q - (2*c) * blindFraction E t q.2
  have hall : ∀ A, Applies ℓ N M C S ε f g A := by
    intro A ι _ _ F u σ hr
    have hu : (p:ℝ) ≤ c * Fintype.card (ℓ.Offset l j) *
        Fintype.card (ℓ.Index l × Site (ℓ.sideAt j)) := by
      rw [mul_assoc,← Nat.cast_mul,ℓ.mass_card h.fits h.sub,Nat.cast_pow]
      exact hp
    have hv : ((F.smallPins ℓ A).card : ℝ) ≤ absorberFactor H M * Fintype.card (ℓ.Offset l j) := by
      rw [absorberFactor,← Nat.cast_mul,h.card]
      exact Nat.cast_le.mpr (F.small_size ℓ A)
    have ht := arc_conditional F.clock (B.zone.strata h.fits h.sub)
      (fun z hz => hr.only z hz.1) hc hu hv (fair ι).law (fair ι).total σ
      hr.period (hr.sample_return h) E t
    rw [h.card] at ht
    dsimp only [f,g,a]
    rw [Weighted.eval_sub,Weighted.eval_mul]
    linarith only [ht,B.zone.discarded h.fits A]
  have he := B.apply _ _ hall
  unfold f g a at he
  simp only [Weighted.eval_sub,Weighted.eval_mul,Weighted.eval_add,
    Weighted.const_eval _ B.mass] at he
  unfold omitFraction
  linarith only [he,B.fraction 0 (Nat.zero_le _)]

theorem arc_family (B : Panel ℓ N M C S ε D Y) (htotal : Y.total = 1)
    (h : ℓ.Density l j)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*ℓ.space)
    (hδ : δ ≤ 1) (hη : δ*p ≥ 2) (k : ℕ) :
    ∃ E : Finset (Fin p), E.card ≤ k ∧
      Y.eval (arcHits E (ℓ.area L l)) ≤
        2 * (1/(ℓ.capacity:ℝ) + ε^4 +
          c * (2*δ*absorberFactor H M + (1-δ)^k) + omitFraction ℓ D ε) := by
  let t := ⌈δ*p⌉₊
  obtain ⟨E,he,hb⟩ := choose_pins Y htotal Prod.snd hδ (Nat.le_ceil (δ*p)) k
  refine ⟨E,he,(arc_panel B h hc hp E t).trans ?_⟩
  have hu : (t:ℝ)+1 ≤ 2*δ*p := by
    linarith only [Nat.ceil_lt_add_one (by linarith : 0 ≤ δ*p),hη]
  have hv : ((t:ℝ)+1)*absorberFactor H M/p ≤ 2*δ*absorberFactor H M := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p)),mul_right_comm (2*δ)]
    exact mul_le_mul_of_nonneg_right hu (absorberFactor_pos ℓ.width _).le
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hv hb) hc)) le_rfl) zero_le_two

end Mott.Wind
