module

public import Mott.InsertionTime

/-! # Bounds uniform over dyadic ranges, before selecting the two cuts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


variable {p J a W k₁ k₂ M A B C : ℕ} {r u X Z t δ ξ η : ℝ}
variable {U V g : ℝ}

structure Funding (n p : ℕ) (X Z δ U V : ℝ) : Prop where
  start : 0 ≤ U
  endpos : 0 < V
  order : U ≤ V
  limit : V ≤ X
  base : 1 ≤ X
  price : 8*X^4*Z^4 ≤ δ^2*n
  change : 16*U^2*Z^4*p ≤ δ^2*n*V

namespace Funding
variable (h : Funding n p X Z δ U V)
include h

theorem ordinary (hz : 1 ≤ Z) (hg : 0 ≤ g) (hu : g ≤ X) :
    g^2 * Operations.cost X 1 0 ≤ δ^2*n := by
  have hx := h.base
  rw [Operations.cost,Nat.cast_zero,mul_zero,add_zero,mul_one]
  have he : X+1 ≤ 2*X := by linarith
  calc
    _ ≤ X^2*(2*X)^2 := by gcongr
    _ = 4*X^4 := by ring
    _ ≤ 8*X^4*Z^4 := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz))
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := h.price

theorem corrected (hg : 0 ≤ g) (hu : g ≤ U) (ht : k₂*V ≤ (p:ℝ)) :
    g^2 * Operations.cost X (Z^2) (2*k₂) ≤ δ^2*n := by
  have hx := h.base
  have hb := hu.trans (h.order.trans h.limit)
  have he : X+1 ≤ 2*X := by linarith
  have h₀ : g^2 * ((X+1)*Z^2)^2 ≤ δ^2*n/2 := by
    calc
      _ ≤ X^2 * (2*X*Z^2)^2 := by gcongr
      _ = 8*X^4*Z^4/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h.price (by norm_num)
  have h₁ : g^2 * ((2*Z^2)^2 * ↑(2*k₂:ℕ)) ≤ δ^2*n/2 := by
    rw [le_div_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ h.endpos
    refine le_trans ?_ h.change
    have hv := h.endpos
    push_cast
    calc
      _ = 16*g^2*Z^4*((k₂:ℝ)*V) := by ring
      _ ≤ _ := by gcongr
  rw [Operations.cost,mul_add]
  linarith only [h₀,h₁]

theorem compare (hi : InsertTime n p a M r u X Z δ)
    (ht : 0 < t) (hu : t ≤ u) (hs : 1 ≤ t*J)
    (hk : 0 < k₁) (hk' : 0 < k₂)
    (ha : (p:ℝ) ≤ k₁*U) (hb : (p:ℝ) ≤ k₂*X) (hc : k₂*V ≤ (p:ℝ))
    (he : 0 ≤ ξ) (hf : 2*δ + 8*Z^2*ξ ≤ η) :
    Nonempty (Comparison n p J a M k₁ k₂ t r Z ξ δ η) := by
  have h₁ : (p:ℝ)/k₁ ≤ U := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have h₂ : (p:ℝ)/k₂ ≤ X := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hm : k₂ ≤ k₁ := Nat.cast_le.mp (le_of_mul_le_mul_right
    (hc.trans (ha.trans (mul_le_mul_of_nonneg_left h.order (by positivity)))) h.endpos)
  obtain ⟨w₁⟩ := hi.room ht hu hs (one_le_pow₀ hi.clip) hk
    (h.ordinary hi.clip (by positivity) (h₁.trans (h.order.trans h.limit)))
  obtain ⟨w₂⟩ := hi.room ht hu hs (one_le_pow₀ hi.clip) hk'
    (h.ordinary hi.clip (by positivity) h₂)
  obtain ⟨w₃⟩ := hi.room ht hu hs le_rfl hk (h.corrected (by positivity) h₁ hc)
  exact ⟨hm,hi.clip,he,hf,w₁,w₂,w₃⟩

end Funding
end Mott
