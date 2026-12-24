module

public import Winding.CompareTests
public import Winding.ExchangeDrift
public import Mott.Funding

/-! # Fitting the swapped prefix and paying for the two thresholds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Exchange
open Economy

variable {L J a M k m c n : ℕ} {r h t u X Z V U b δ ξ η : ℝ}


theorem time_length (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (ha : r^2 ≤ u)
    (hb : t ≤ 1) (hs : 1 ≤ t*J*r^2) (hw : 16*((a:ℝ)+1)*u ≤ 1) :
    ∃ c n : ℕ, 1 ≤ c*t ∧ c*t ≤ 2 ∧ u ≤ n*r^2 ∧ duration a c n ≤ J ∧
      ∀ p, lostCost r t (duration a c n) p ≤ 400000*((a:ℝ)+1)*u*p := by
  obtain ⟨c,_,hc,hc'⟩ := InsertTime.slots ht hb
  obtain ⟨n,_,hn,hn'⟩ := InsertTime.slots (sq_pos_of_pos hr) ha
  rw [mul_one] at hc'
  have he : t * duration a c n * r^2 ≤ 16*(a:ℝ)*u := by
    rw [duration,span]
    push_cast
    calc
      _ = 4*(a:ℝ)*(c*t)*(n*r^2) := by ring
      _ ≤ 4*(a:ℝ)*2*(2*u) := by gcongr
      _ = _ := by ring
  refine ⟨c,n,hc,hc',hn,?_,fun p => ?_⟩
  · have hf : 16*(a:ℝ)*u ≤ 16*((a:ℝ)+1)*u := by gcongr; linarith
    exact Nat.cast_le.mp (le_of_mul_le_mul_left
      (le_of_mul_le_mul_right (he.trans (hf.trans (hw.trans hs))) (sq_pos_of_pos hr)) ht)
  rw [lostCost]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith only [he,ha,hu,show 0 ≤ (a:ℝ)*u by positivity]

variable [NeZero L] {ι : Type} [Fintype ι]

theorem paired_cuts (P : MeshLaw (L^3) J (cubicRates L r) h t)
    (hr : 0 < r) (hv : Light L r t) (hs : 1 ≤ t*J*r^2)
    (hf : Funding (Fintype.card ι) (L^3) X Z δ U V)
    (hu : 0 < u) (hu' : u ≤ 1) (ha : r^2 ≤ u) (hb : t ≤ 1)
    (hz : 1 ≤ Z) (hd : 0 ≤ δ)
    (hw : 16*((a:ℝ)+1)*u ≤ 1) (hX : ((u/128)^(2*a))⁻¹ ≤ X)
    (hL : Z^2*(400000*((a:ℝ)+1)*u*((L^3:ℕ):ℝ)) ≤ δ*Fintype.card ι)
    (hk : 0 < k) (hm : 0 < m) (hk' : ((L^3:ℕ):ℝ) ≤ k*U)
    (hm' : ((L^3:ℕ):ℝ) ≤ m*X) (hV : m*V ≤ ((L^3:ℕ):ℝ))
    (he : 0 ≤ ξ) (hη : 2*δ + 8*Z^2*ξ ≤ η) :
    TwoCuts P ι a M k m r Z ξ δ η := by
  have h₁ : ((L^3:ℕ):ℝ)/k ≤ U := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have h₂ : ((L^3:ℕ):ℝ)/m ≤ X := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have ho : m ≤ k := Nat.cast_le.mp (le_of_mul_le_mul_right
    (hV.trans (hk'.trans (mul_le_mul_of_nonneg_left hf.order (by positivity)))) hf.endpos)
  obtain ⟨c,n,hc,hc',hn,ht,hl⟩ := time_length P.positive hr hu ha hb hs hw
  have hl' : Z^2 * lostCost r t (duration a c n) (L^3) ≤ δ*Fintype.card ι :=
    (mul_le_mul_of_nonneg_left (hl _) (sq_nonneg _)).trans hL
  have ht' : 1 * lostCost r t (duration a c n) (L^3) ≤ δ*Fintype.card ι := by
    have hh := P.positive
    exact (mul_le_mul_of_nonneg_right (one_le_pow₀ hz) (by unfold lostCost; positivity)).trans hl'
  exact ⟨ho,hz,he,hη,
    paired_test P hr hv hs hu hu' hc hc' hn ht hX hk hd
      (hf.ordinary hz (by positivity) (h₁.trans (hf.order.trans hf.limit))) ht',
    paired_test P hr hv hs hu hu' hc hc' hn ht hX hm hd
      (hf.ordinary hz (by positivity) h₂) ht',
    paired_test P hr hv hs hu hu' hc hc' hn ht hX hk hd (hf.corrected (by positivity) h₁ hV) hl'⟩

end Mott.Wind.Exchange
