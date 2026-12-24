module

public import Winding.Grid
public import Winding.Bootstrap

/-! # Fraction of draws with too few usable boxes -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {Ω : Type} {A : Point → Prop} {P : Weighted Ω} {test : Ω → Point → Prop}
  {V U : Finset Point} {k l j n : ℕ} {θ : ℝ}

def badLow (ℓ : Layout H) (V : Finset Point) (n : ℕ) (A : Point → Prop) :=
  ∃ k ∈ range n, surplus ℓ (V.image (parent (ℓ.b^k))) k A

def overhead (ℓ : Layout H) (A : Point → Prop) (n : ℕ) (X : Point) :=
  flag (¬ℓ.held A n (parent (ℓ.b^n) X))

theorem failure_sum (n : ℕ) {X : Point} (hx : X ∈ ℓ.blocks) :
    flag (¬ℓ.useful A X) ≤ overhead ℓ A n X +
      ∑ k ∈ range n, flag (¬ready ℓ.b A k (parent (ℓ.b^k) X)) := by
  have hu := sum_nonneg (s := range n) fun k _ =>
    flag_nonneg (¬ready ℓ.b A k (parent (ℓ.b^k) X))
  by_cases hh : ℓ.useful A X
  · rw [flag_zero (not_not.mpr hh)]
    exact add_nonneg (flag_nonneg _) hu
  rw [flag_one hh]
  by_cases hd : ℓ.held A n (parent (ℓ.b^n) X)
  · have hi : ¬∀ k < n, ready ℓ.b A k (parent (ℓ.b^k) X) := by
      intro hi
      refine hh ⟨hx,?_⟩
      intro k hk
      rcases lt_or_ge k n with he|he
      · exact hi k he
      have h' := hd.2 (k-n) (by omega)
      rw [Nat.add_sub_of_le he,parent_extend he] at h'
      exact h'
    push Not at hi
    obtain ⟨k,hk',he⟩ := hi
    refine le_add_of_nonneg_of_le (flag_nonneg _) ?_
    exact (flag_one he).symm.trans_le (single_le_sum
      (f := fun k => flag (¬ready ℓ.b A k (parent (ℓ.b^k) X))) (fun _ _ => flag_nonneg _)
      (mem_range.mpr hk'))
  rw [overhead,flag_one hd]
  exact le_add_of_nonneg_right hu

theorem low_lost (w : BoxDraw ℓ l j) (hj : j ≤ l) (hl : l ≤ ℓ.d) (hn : n ≤ j)
    (h : ¬badLow ℓ (grid ℓ l j w) n A) :
    ∑ X ∈ grid ℓ l j w, flag (¬ℓ.useful A X) ≤
      ∑ X ∈ grid ℓ l j w, overhead ℓ A n X + (grid ℓ l j w).card*(1/16:ℝ) := by
  let V := grid ℓ l j w
  have he := sum_le_sum (s := V) fun X hx =>
    failure_sum (A := A) (ℓ := ℓ) n (grid_in hl hj w hx)
  rw [sum_add_distrib,sum_comm (s := V) (t := range n)] at he
  refine he.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tolerances n) (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hi := grid_inj w ((mem_range.mp hk).le.trans hn)
  have hd := le_of_not_gt (show ¬ surplus ℓ (V.image (parent (ℓ.b^k))) k A
    from fun h' => h ⟨k,hk,h'⟩)
  rw [sum_image hi,card_image_of_injOn hi] at hd
  exact hd

theorem half_flag (w : BoxDraw ℓ l j) (hj : j ≤ l) (hl : l ≤ ℓ.d) (hn : n ≤ j)
    (A : Point → Prop) :
    flag (lostHalf ℓ (grid ℓ l j w) A) ≤ flag (badLow ℓ (grid ℓ l j w) n A) +
      4 * gridAvg ℓ l j w (overhead ℓ A n) := by
  have he : 0 ≤ gridAvg ℓ l j w (overhead ℓ A n) :=
    Weighted.eval_nonneg _ fun _ _ => flag_nonneg _
  by_cases hu : lostHalf ℓ (grid ℓ l j w) A
  · rw [flag_one hu]
    by_cases h : badLow ℓ (grid ℓ l j w) n A
    · rw [flag_one h]; linarith
    rw [flag_zero h,zero_add,grid_sum,← mul_div_assoc]
    have hp : (0:ℝ) < (grid ℓ l j w).card := by rw [grid_size]; exact_mod_cast Fintype.card_pos
    rw [le_div_iff₀ hp]
    have hh := low_lost w hj hl hn h
    rw [flag_count _ (fun X => ¬ ℓ.useful A X)] at hh
    have hc := card_filter_add_card_filter_not (s := grid ℓ l j w) (ℓ.useful A)
    unfold lostHalf keep at hu
    have hd : ((grid ℓ l j w).card:ℝ) ≤ 2*((grid ℓ l j w).filter (fun X => ¬ ℓ.useful A X)).card :=
      by exact_mod_cast (by omega : (grid ℓ l j w).card ≤
        2*((grid ℓ l j w).filter (fun X => ¬ ℓ.useful A X)).card)
    linarith only [hp,hd,hh]
  rw [flag_zero hu]
  exact add_nonneg (flag_nonneg _) (by positivity)

theorem lower_tree (h : Climb ℓ g u z L)
    (hh : ∀ r, Rare ℓ.b ℓ.n r P test (D*(L:ℝ)^2) θ)
    (ht : θ ≤ 1/128) (hd : D ≤ z) (w : BoxDraw ℓ (212*u) (fine u)) :
    P.event (fun ω => badLow ℓ (grid ℓ (212*u) (fine u) w) (2*u) (test ω)) ≤ 1/(z:ℝ) := by
  let U := grid ℓ (212*u) (fine u) w
  let f k ω := surplus ℓ (U.image (parent (ℓ.b^k))) k (test ω)
  have he (k : ℕ) (hk : k ∈ range (2*u)) : P.event (f k) ≤ 1/(ℓ.capacity:ℝ) := by
    have hk' := (mem_range.mp hk).le
    apply surplus_bound hh (hk'.trans ((by omega : 2*u ≤ 204*u).trans h.small_depth))
      ht (cap_high h hd)
    rw [card_image_of_injOn (grid_inj w (hk'.trans (fine_low u))),grid_size]
    exact grid_room h hk'
  refine (P.event_union (range (2*u)) f (fun _ _ h' => h')).trans ((sum_le_sum he).trans ?_)
  have hp := h.realpos
  have hu : 2*u ≤ z := by
    rw [h.binary]
    exact (le_trans (Nat.mul_le_mul_right u (by have := h.radix.size; omega : 2 ≤ g))
      (below_binary _))
  rw [sum_const,nsmul_eq_mul,card_range,h.cap,Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)) ?_
  simpa only [pow_one] using small_product h.one (by rw [pow_one] : (z:ℝ) ≤ z^1)
    (by decide : 1+1 ≤ 210)

def lacks (ℓ : Layout H) (l j : ℕ) (A : Point → Prop) :=
  (unif (BoxDraw ℓ l j)).event (fun w => lostHalf ℓ (grid ℓ l j w) A)

theorem stock [NeZero L] (h : Climb ℓ g u z L) (e : ClimbExtra ℓ N M z D ε r)
    (hz : ℓ.zoned L) (hp : P.total = 1)
    (hh : ∀ a, Rare ℓ.b ℓ.n a P test (D*(L:ℝ)^2) (ε^15)) :
    P.eval (fun ω => lacks ℓ (212*u) (fine u) (test ω)) ≤ 5/(z:ℝ) := by
  have h₀ (ω) := (unif (BoxDraw ℓ (212*u) (fine u))).eval_mono fun w _ =>
    half_flag w (fine_sub u) h.cutoff (fine_low u) (test ω)
  have hf := P.eval_mono fun ω _ => h₀ ω
  have hk := (by omega : 2*u ≤ 204*u).trans h.small_depth
  have hv (ω) : (unif (BoxDraw ℓ (212*u) (fine u))).eval
      (fun w => gridAvg ℓ _ _ w (overhead ℓ (test ω) (2*u))) = ℓ.vacancy (test ω) (2*u) :=
    grid_mean (fine_sub u) h.cutoff (hk.trans ℓ.height) (fun X => flag (¬ℓ.held (test ω) (2*u) X))
  simp only [Weighted.eval_add,Weighted.eval_mul,hv] at hf
  have ht : ε^15 ≤ 1/128 := (Climb.error_rate e).trans (by norm_num)
  have ht' := Layout.vacancy_mean hp hh hz (ht.trans (by norm_num)) hk
  have hd := ht'.trans (h.chain e (le_refl (2*u)))
  have he : 1/(z:ℝ)^1999 ≤ 1/z := by
    simpa only [pow_one] using small_weaken h.one (by decide : 1 ≤ 1999)
  refine hf.trans ?_
  rw [P.eval_swap]
  have hb := (unif (BoxDraw ℓ (212*u) (fine u))).eval_upper (unif_total _)
    fun w _ => lower_tree h hh ht e.cost w
  refine (add_le_add hb (mul_le_mul_of_nonneg_left (hd.trans he) (by norm_num : (0:ℝ) ≤ 4))).trans ?_
  exact le_of_eq (by ring)

end Mott.Wind
