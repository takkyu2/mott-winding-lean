module

public import Mott.Resize

/-! # Uniform lower bound for the pair probability from a fixed choice of clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}
variable {q D ε r : ℝ}
variable {R C S d k₀ j V Q : ℕ} {θ : ℝ}

namespace Base
variable (h : Base ℓ g M C S ε)
include h

theorem growing (N : ℕ) (hd : 0 < D) (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ L : ℕ in atTop, ∃ u z d, ∃ he : (210*g)*u ≤ d,
      Climb (ℓ.resize he) g u z L ∧ ClimbExtra ℓ N M z D ε r := by
  have hb := h.radix.base
  have hi := pow_unbounded hb
  have hj := pow_unbounded (show 1 < 2 by decide)
  have ht : ∀ᶠ u : ℕ in atTop, 1 ≤ u ∧ 10000+1000*g ≤ ℓ.b^u ∧
      2000*g ≤ 2^u ∧ 40000*H ≤ ℓ.b^u ∧ 2*H^3 ≤ 2^u ∧
      coverCost ℓ.b ≤ (↑(ℓ.b^u:ℕ):ℝ) ∧ ClimbExtra ℓ N M (ℓ.b^u) D ε r :=
    (eventually_ge_atTop 1).and ((hi.eventually (eventually_ge_atTop _)).and
      ((hj.eventually (eventually_ge_atTop _)).and ((hi.eventually (eventually_ge_atTop _)).and
        ((hj.eventually (eventually_ge_atTop _)).and
          (((cast_unbounded hb).eventually (eventually_ge_atTop _)).and (h.extra N hd hr hr'))))))
  obtain ⟨v,hv⟩ := eventually_atTop.mp ht
  filter_upwards [choose_level hb v] with L hL
  obtain ⟨u,hu,hl,hh⟩ := hL
  obtain ⟨hp,hf,hm,hw,hs,hc,he⟩ := hv u hu
  have hs' : 6*H*ℓ.b^((210*g)*u) ≤ L := calc
    _ ≤ ℓ.b^u*ℓ.b^((210*g)*u) := Nat.mul_le_mul_right _ (by omega)
    _ = (ℓ.b^u)^(210*g+1) := by rw [Nat.mul_comm (210*g),pow_mul,pow_succ']
    _ ≤ 2^((ℓ.b^u)^208) :=
      poly_at_height (pow_pos ℓ.base_pos _) (by omega) (by decide)
    _ ≤ L := hl
  obtain ⟨d,h₁,h₂,h₃⟩ := choose_depth hb ℓ.width hs'
  exact ⟨u,_,d,h₁,⟨h.radix,hp,rfl,rfl,hl,hh,hf,hm,hw,hs,h.pad,h₂,h₃,hc⟩,he⟩

variable {s w : ℝ}

theorem extent (T : Timing s r q V Q b d m w)
    (hs : Sheet ℓ N M R b k₀ j C S θ ε) (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hc : (M+1)*(N+1) = Q*b) :
    ∀ᶠ L : ℕ in atTop, Nonempty
      (Extent H N M R b k₀ j C S Q V L θ ε q r (coverCost ℓ.b) (penaltySize m (beta s r))) := by
  filter_upwards [h.growing N (penaltySize_pos m (beta s r)) T.mesh.pos T.mesh.at_most_one,
    eventually_ge_atTop (3*H)] with L he hL
  obtain ⟨u,z,d',hd,h',e⟩ := he
  exact ⟨⟨ℓ.resize hd,⟨ℓ.width,hL⟩,zone_of_size rfl h'.short,outlook_resize ho hd,hc,hs.resize hd,
    h.costs hd h' e,h'.measurements (e.resize hd)⟩⟩

theorem macroscopic (T : Timing s r q V Q b d m w)
    (hs : Sheet ℓ N M R b k₀ j C S θ ε) (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hc : (M+1)*(N+1) = Q*b) :
    0 < liminf (fun L : ℕ => P₂ L r (beta s r)) atTop :=
  Extent.infinite T ℓ.width (coverCost_pos ℓ.base_pos) (h.extent T hs ho hc)

end Base
end Atlas
end Mott
