module

public import Mott.PanelGain

/-! # A common discrete insertion time for both balance comparisons -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


variable {p J a W k₁ k₂ M A B C : ℕ} {r u X Z t δ ξ η : ℝ}

structure InsertTime (n p a M : ℕ) (r u X Z δ : ℝ) : Prop where
  capacity : 1 ≤ M
  rate : 0 < r
  time : 0 < u
  price : Real.exp 6 / (u*r)^(2*a) ≤ X
  jam : 2*u*r ≤ 1
  fit : 2*u*a*M ≤ 1
  clip : 1 ≤ Z
  positive : 0 ≤ δ
  loss : Z^2 * ((hopCost+1)*(2*u*a)*p) ≤ δ*n

namespace InsertTime

theorem slots (ht : 0 < t) (hu : t ≤ u) :
    ∃ c : ℕ, 0 < c ∧ u ≤ c*t ∧ c*t ≤ 2*u := by
  let c := ⌈u/t⌉₊
  have hp := ht.trans_le hu
  have hc : u/t ≤ c := Nat.le_ceil _
  refine ⟨c,by unfold c; positivity,(div_le_iff₀ ht).mp hc,?_⟩
  have hh : (c:ℝ) < u/t + 1 := Nat.ceil_lt_add_one (by positivity)
  have he := mul_le_mul_of_nonneg_right hh.le ht.le
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at he
  linarith only [hu,he]

variable (h : InsertTime n p a M r u X Z δ)
include h

theorem room (ht : 0 < t) (hu : t ≤ u) (hs : 1 ≤ t*J)
    {K : ℝ} (hK' : K ≤ Z^2) (hk : 0 < k)
    (he : ((p:ℝ)/k)^2 * Operations.cost X K m ≤ δ^2*n) :
    Nonempty (Room n p J a M k m t r K δ) := by
  obtain ⟨c,hc,hl,hr⟩ := slots ht hu
  have hx : t*(↑(a*c):ℝ) ≤ 2*u*a := by
    rw [Nat.cast_mul,mul_comm t,mul_assoc,mul_comm (a:ℝ)]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  have hw := (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg M)).trans h.fit
  have hd : a*c ≤ J := by
    have hm : 1 ≤ (M:ℝ) := by exact_mod_cast h.capacity
    exact Nat.cast_le.mp (le_of_mul_le_mul_left
      (((le_mul_of_one_le_right (by positivity) hm).trans hw).trans hs) ht)
  refine ⟨c,X,h.rate,hc,(mul_le_mul_of_nonneg_right hr h.rate.le).trans h.jam,
    hd,hw,?_,hk,h.positive,he,?_⟩
  · have := h.time
    have := h.rate
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hl h.rate.le) _)).trans h.price
  refine le_trans ?_ h.loss
  have hp := hopCost_pos
  rw [mul_assoc (hopCost+1)]
  gcongr

end InsertTime
end Mott
