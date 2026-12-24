module

public import Winding.Calm

/-! # Cost of top-scale defects after separating the two randomizations -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}


structure FineRate (b : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/8
  low : (b:ℝ)^12*ε ≤ 1

theorem FineRate.paid (hb : 1 ≤ b) (e : FineRate b ε) :
    (b:ℝ)^54*(2*ε^7) ≤ 1/32 := by
  have hp := e.pos
  have hh : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hm : (b:ℝ)^54 * ε^5 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh (by decide : 54 ≤ 12*5))
      (by positivity)).trans ?_
    rw [pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) e.low
  calc
    _ = ((b:ℝ)^54 * ε^5) * (2 * ε^2) := by ring
    _ ≤ 1*(2*(1/8)^2) := by gcongr; exact e.small
    _ = 1/32 := by norm_num

def crowdedWitness (test : Ω → Point → Prop) (U : Finset Point) (ω : Ω) :=
  ∃ V ∈ lots U, misses test V ω

theorem lots_rate (e : FineRate b ε) (h : Rare b n 1 P test D (ε^15))
    (hu : Spread b n 1 U) :
    P.event (crowdedWitness test U) ≤ D*(2*ε^7)^U.card := by
  have hp := e.pos
  have hd := h.scale
  have hh (V) (hv : V ∈ lots U) : P.event (misses test V) ≤ D*(ε^7)^U.card := by
    obtain ⟨hv,hc⟩ := mem_filter.mp hv
    have he := h.bound (Nat.zero_le n) (hu.mono (mem_powerset.mp hv))
    simp only [pow_zero,one_mul] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hd)
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one hp.le (e.small.trans (by norm_num)) (by omega)
  refine (P.event_union (lots U) (misses test) (fun _ _ h' => h')).trans
    ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hl : (lots U).card ≤ 2^U.card := (card_filter_le _ _).trans_eq (card_powerset _)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_left_comm]

theorem here_rate (hb : 3 ≤ b) (e : FineRate b ε) (h : Rare b n 1 P test D (ε^15))
    (X : Point) : P.event (fun ω => unsafeHere b n X (test ω)) ≤ D*(1/32)^(2^n) := by
  have hp := e.pos
  have hd := h.scale
  have hh (U) (hu : U ∈ arena b n X) :
      P.event (crowdedWitness test U) ≤ D*(2*ε^7)^(2^n) := by
    simpa only [(arena_spec hu).1] using lots_rate e h (arena_spec hu).2
  refine (P.event_union (arena b n X) (crowdedWitness test) (fun _ _ h' => h')).trans
    ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (arena_bound hb n X)) (by positivity)).trans ?_
  rw [Nat.cast_pow,Nat.cast_pow,mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (e.paid (by omega)) _) hd

theorem block_tax (h : Climb ℓ g u z L) (hd : D ≤ 2*(L:ℝ)^3) :
    ℓ.blocks.card * D ≤ (4:ℝ)^ℓ.capacity := by
  have ht := h.short
  have he : ℓ.b^ℓ.d ≤ L := by
    have hh : ℓ.b^ℓ.d ≤ H*ℓ.b^ℓ.d := Nat.le_mul_of_pos_left _ ℓ.width
    unfold Layout.sideAt at ht
    omega
  have ha : (ℓ.blocks.card:ℝ) ≤ (L:ℝ)^3 := by
    rw [Layout.blocks,tiles_card]
    exact_mod_cast Nat.pow_le_pow_left he 3
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans ?_
  have hi : (L:ℝ)^12 ≤ 2^ℓ.capacity := by rw [h.cap]; exact_mod_cast h.high
  have hp : (2:ℝ) ≤ 2^ℓ.capacity := le_self_pow₀ (by norm_num) ℓ.cap.ne'
  calc
    _ ≤ (L:ℝ)^3*(2*L^3) := by gcongr
    _ = 2*(L:ℝ)^6 := by ring
    _ ≤ (2:ℝ)^ℓ.capacity * 2^ℓ.capacity :=
      mul_le_mul hp ((pow_le_pow_right₀ h.origin (by decide : 6 ≤ 12)).trans hi)
        (by positivity) (by positivity)
    _ = (4:ℝ)^ℓ.capacity := by rw [← mul_pow]; norm_num

theorem plot_rate (h : Climb ℓ g u z L) (e : FineRate ℓ.b ε)
    (hd : D ≤ 2*(L:ℝ)^3) (ht : Rare ℓ.b ℓ.n 1 P test D (ε^15)) :
    P.event (fun ω => unsafePlot ℓ (test ω)) ≤ (1/8:ℝ)^ℓ.capacity := by
  refine (P.event_union ℓ.blocks (fun X ω => unsafeHere ℓ.b ℓ.n X (test ω))
    (fun _ _ h' => h')).trans ((sum_le_sum (fun X _ =>
      here_rate ℓ.scale.wide e ht X)).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (block_tax h hd) (by positivity)).trans_eq ?_
  change (4:ℝ)^ℓ.capacity * (1/32)^ℓ.capacity = _
  rw [← mul_pow]; norm_num

end Mott.Wind
