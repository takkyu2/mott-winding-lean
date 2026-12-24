module

public import Winding.RowGrid

/-! # Reserving the overlap after, and only after, fixing the physical film -/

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

variable {i : Axis} {a j m : ℕ} {η : ℝ} {A' : Point → Prop}


theorem solo_calm (h : ¬unsafePlot ℓ A) : calm ℓ A := by
  rintro X hx ⟨U,hu,hd⟩
  exact h ⟨X,hx,U,hu,U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by omega⟩,hd⟩

theorem no_overhead (h : ¬unsafePlot ℓ A) (hx : X ∈ ℓ.blocks) :
    overhead ℓ A ℓ.n X = 0 := by
  apply flag_zero
  apply not_not.mpr
  apply (solo_calm h).top.chain ℓ.base_pos le_rfl ℓ.height
  rw [mem_tiles (pow_pos ℓ.base_pos _),parent_extend ℓ.height]
  exact (mem_tiles (pow_pos ℓ.base_pos _)).mp hx

def stocked (ℓ : Layout H) (i : Axis) (A : Point → Prop) :=
  ¬unsafePlot ℓ A ∧ ¬badLow ℓ (stakes ℓ i 0) ℓ.n A ∧
    ¬badLow ℓ (stakes ℓ i (stride ℓ)) ℓ.n A

theorem stakes_ok (h : Climb ℓ g u z L) (ha : a ≤ stride ℓ) (he : ¬unsafePlot ℓ A)
    (ht : ¬badLow ℓ (stakes ℓ i a) ℓ.n A) :
    ∑ X ∈ stakes ℓ i a, flag (¬ℓ.useful A X) ≤ (slots ℓ:ℝ)*(1/16) := by
  let V := stakes ℓ i a
  have hf (X) (hx : X ∈ V) := failure_sum (A := A) ℓ.n (stakes_in h ha hx)
  have hh := sum_le_sum hf
  have hz : ∑ X ∈ V, overhead ℓ A ℓ.n X = 0 :=
    sum_eq_zero fun _ hx => no_overhead he (stakes_in h ha hx)
  rw [sum_add_distrib,hz,zero_add,sum_comm (s := V) (t := range ℓ.n)] at hh
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (tolerances ℓ.n) (Nat.cast_nonneg _)))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hi := stakes_inj ℓ i a (show k ≤ 2*ℓ.n+8 by have := mem_range.mp hk; omega)
  have hd := le_of_not_gt (show ¬ surplus ℓ (V.image (parent (ℓ.b^k))) k A
    from fun h' => ht ⟨k,hk,h'⟩)
  rw [sum_image hi,card_image_of_injOn hi] at hd
  exact hd.trans_eq (by rw [show V.card = slots ℓ from stakes_card _ _ _])

theorem stakes_risk (h : Climb ℓ g u z L)
    (hh : ∀ r, Rare ℓ.b ℓ.n r P test (D*(L:ℝ)^2) θ) (ht : θ ≤ 1/128) (hd : D ≤ z)
    (i : Axis) (a : ℕ) :
    P.event (fun ω => badLow ℓ (stakes ℓ i a) ℓ.n (test ω)) ≤ 1/(z:ℝ) := by
  let V := stakes ℓ i a
  let F k ω := surplus ℓ (V.image (parent (ℓ.b^k))) k (test ω)
  have he (k : ℕ) (hk : k ∈ range ℓ.n) : P.event (F k) ≤ 1/(ℓ.capacity:ℝ) := by
    have hk' := (mem_range.mp hk).le
    apply surplus_bound hh hk' ht (cap_high h hd)
    rw [card_image_of_injOn (stakes_inj ℓ i a (by omega : k ≤ 2*ℓ.n+8)),
      stakes_card,slots_eq]
    exact_mod_cast Nat.mul_le_mul_right ℓ.capacity
      (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide : 0 < 2) hk'))
  refine (P.event_union (range ℓ.n) F (fun _ _ h' => h')).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_range,← mul_div_assoc,mul_one,div_le_div_iff₀
    (Nat.cast_pos.mpr ℓ.cap) h.realpos,one_mul]
  have hz : ℓ.n ≤ z^2 := (length_le h).trans (by rw [sq]; gcongr; have := h.ten; omega)
  rw [h.cap]
  exact_mod_cast (Nat.mul_le_mul_right z hz).trans (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right h.pos (by decide : 2+1 ≤ 210) :
    z^2 * z ≤ z^210)

theorem stocked_rate (h : Climb ℓ g u z L) (e : FineRate ℓ.b ε)
    (hh : ∀ r, Rare ℓ.b ℓ.n r P test (D*(L:ℝ)^2) (ε^15)) (hd : D ≤ z)
    (i : Axis) : P.event (fun ω => ¬stocked ℓ i (test ω)) ≤ 3/(z:ℝ) := by
  have he : D*(L:ℝ)^2 ≤ 2*(L:ℝ)^3 := by
    refine (mul_le_mul_of_nonneg_right (hd.trans h.ratio) (sq_nonneg _)).trans ?_
    rw [← pow_succ']
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have ha := (plot_rate h e he (hh 1)).trans
    ((pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (small_cap h))
  have ht : ε^15 ≤ 1/128 := (pow_le_pow_left₀ e.pos.le e.small 15).trans (by norm_num)
  have hb := ((P.event_or _ _).trans (add_le_add (stakes_risk h hh ht hd i 0)
    (stakes_risk h hh ht hd i (stride ℓ))))
  refine le_trans ?_ (((P.event_or _ _).trans (add_le_add ha hb)).trans_eq (by ring))
  apply P.event_mono
  intro ω _ hw
  unfold stocked at hw
  tauto

end Mott.Wind
