module

public import Winding.GuardAsk

/-! # Positive weight forces all clean and distant-root hypotheses -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots Shell Probe
variable {H L b k m : ℕ} {ℓ : Layout H} {X Y x y : Point} {A E : Point → Prop}
  {U : Finset Point} {C : ℝ} {anchor : Prop}
variable {α : Type} [Fintype α] {K : Point → Finset α} {F : Finset α → Point → Prop}
  {T V : Finset α}

theorem near_by_power (h : 0 < k) (ℓ : Layout H) :
    1+ℓ.b^k ≤ Shell.radius ℓ.b 500 k := by
  have ht := ℓ.scale.wide
  have := pow_pos ℓ.base_pos k
  refine le_trans (b := ℓ.b^(k+1)) ?_ (Nat.pow_le_pow_right ℓ.base_pos
    (show k+1 ≤ 500*k by omega))
  rw [pow_succ]
  have ht' : 2 ≤ ℓ.b := by omega
  exact le_trans (b := ℓ.b^k*2) (by omega) (Nat.mul_le_mul_left _ ht')

theorem pass_of (hp : ∀ f, Test ℓ m x anchor f → f E ≠ 0) : pass ℓ m x anchor E := by
  have ht : calm ℓ E := by
    rintro Y hy ⟨U,hu,h⟩
    exact hp _ (.top hy hu) (vote_zero (scar_one.mpr h))
  have hn (hx : x ∈ ℓ.blocks) : beyond ℓ.b 500 1 ℓ.blocks E ℓ.n m x := by
    rintro k hm hk ⟨Y,hy,U,hu,hv,h⟩
    exact hp _ (.high hx hm hk hy hu hv) (vote_zero h)
  refine ⟨ht,?_,hn⟩
  intro ha Y hy
  have h₀ (Z) (hz : Near 1 x Z) (k) (hk : k ≤ m) (hd : k ≤ ℓ.d) :
      Z ∈ ℓ.blocks ∧ ready ℓ.b E k (parent (ℓ.b^k) Z) := by
    by_contra h
    exact hp _ (.low ha hz hk hd) (flag_zero h)
  have hY := (h₀ Y hy 0 (by omega) (by omega)).1
  have hx := (h₀ x (.refl _ _) 0 (by omega) (by omega)).1
  refine ⟨hY,?_⟩
  intro k hd
  by_cases hm : k ≤ m
  · exact (h₀ _ hy _ hm hd).2
  by_cases hk : k ≤ ℓ.n
  · by_contra h
    obtain ⟨U,hu,hv,hh⟩ := trouble_fixed ℓ.base_pos h
    have hr := near_by_power (k := k) (by omega) ℓ
    refine hn hx k (by omega) hk ⟨Y,mem_inter.mpr ⟨hY,mem_ball.mpr (hy.mono
      (by omega))⟩,U,hu,?_,scar_one.mpr hh⟩
    intro Z hz
    exact mem_ball.mpr ((hy.trans (same_tile_near (pow_pos ℓ.base_pos k) (hv Z hz).symm)).mono hr)
  apply ht.top.above ℓ.base_pos (by omega) hd
  rw [mem_tiles (pow_pos ℓ.base_pos _),parent_extend hd]
  exact (mem_tiles (pow_pos ℓ.base_pos _)).mp hY

theorem full.pass (h : full ℓ m x anchor E) : pass ℓ m x anchor E :=
  pass_of fun _ ht => ne_of_gt (lt_of_lt_of_le zero_lt_one (h.score ht))

end Mott.Wind.Guard
