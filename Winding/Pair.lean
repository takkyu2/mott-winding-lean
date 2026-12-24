module

public import Winding.Joining

/-! # The same pair can be used where it is sampled and where the cover is tested -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α τ δ : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}
  {G : ℕ} {Y : Site G → ι → Weighted S}

variable {a b i j : Fin p} {f g : Wiring p} {n K : ℕ} {X U : Weighted S}
  [Fintype ι] [Nonempty ι]

def pilot (B : ι → Weighted S) (N : Tip S p → ℝ) (q : Tip S p) :=
  (unif ι).eval fun i => (B i).eval fun x => (B i).eval fun y => N (siteSwap q x y)

def pairsReady (E : Finset (Fin p)) (δ τ : ℝ) (n : ℕ) (A B : ι → Weighted S)
    (q : Tip S p) (a b : Fin p) :=
  (unif ι).event fun i => Witness E δ τ n q a b (A i) (B i)

omit [Nonempty ι] in
theorem share_mono (E : Finset (Fin p)) (δ τ : ℝ) (A B : ι → Weighted S)
    (q : Tip S p) {n K : ℕ} (hn : n ≤ K) :
    share E δ τ n A B q ≤ share E δ τ K A B q := by
  refine (unif ι).event_mono fun i _ h => ?_
  obtain ⟨F,hF,hc,ht,hu⟩ := h
  exact ⟨F,hF,hc.trans hn,ht,hu⟩

theorem share_unit (E : Finset (Fin p)) (δ τ : ℝ) (n : ℕ) (A B : ι → Weighted S)
    (q : Tip S p) : share E δ τ n A B q ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Weighted.event_nonneg _ _,(Weighted.event_le _ _).trans_eq (unif_total _)⟩

theorem pair_succeeds (q : Tip S p) (A B : ι → Weighted S) (a b : Fin p) (x y : S) :
    touched {a} q x * touched {b} q y * pairsReady E δ τ n A B q a b ≤
      share E δ τ n A B (siteSwap q x y) := by
  by_cases hx : q.Seen x ∧ Live q.2 {a} (resident q.1 x)
  · by_cases hy : q.Seen y ∧ Live q.2 {b} (resident q.1 y)
    · rw [touched,touched,flag_one hx,flag_one hy,one_mul,one_mul]
      exact (unif ι).event_mono fun _ _ h => h.complete hx hy
    rw [touched,touched,flag_zero hy,mul_zero,zero_mul]
    exact (share_unit _ _ _ _ _ _ _).1
  rw [touched,flag_zero hx,zero_mul,zero_mul]
  exact (share_unit _ _ _ _ _ _ _).1

theorem pair_lower (q : Tip S p) (A B : ι → Weighted S) (E : Finset (Fin p))
    (δ : ℝ) (ht : 0 ≤ τ) (n : ℕ) (a b : Fin p) :
    τ^2 * (pairsReady E δ τ n A B q a b)^2 ≤ pilot B (share E δ τ n A B) q := by
  let W := pairsReady E δ τ n A B q a b
  have hn : 0 ≤ W := Weighted.event_nonneg _ _
  have h₁ (i : ι) : τ^2 * flag (Witness E δ τ n q a b (A i) (B i)) ≤
      (B i).eval (touched {a} q) * (B i).eval (touched {b} q) := by
    by_cases hh : Witness E δ τ n q a b (A i) (B i)
    · rw [flag_one hh,mul_one,sq]
      obtain ⟨_,_,_,_,_,hu,ha,hb⟩ := hh
      exact mul_le_mul (hu _ ha) (hu _ hb) ht (ht.trans (hu _ ha))
    rw [flag_zero hh,mul_zero]
    exact mul_nonneg ((B i).eval_nonneg fun _ _ => flag_nonneg _)
      ((B i).eval_nonneg fun _ _ => flag_nonneg _)
  have h₂ : τ^2*W*W ≤ pilot B (share E δ τ n A B) q := by
    unfold W pairsReady
    rw [Weighted.event_flag,← Weighted.eval_mul _ (τ^2),← Weighted.eval_right]
    refine (unif ι).eval_mono fun i _ => (mul_le_mul_of_nonneg_right (h₁ i) hn).trans ?_
    have hm := (B i).eval_mono fun x _ => (B i).eval_mono fun y _ =>
      pair_succeeds (E := E) (δ := δ) (τ := τ) (n := n) q A B a b x y
    simp only [(B i).eval_right,(B i).eval_mul] at hm
    exact hm
  rw [sq (pairsReady _ _ _ _ _ _ _ _ _),← mul_assoc]
  exact h₂

omit [Nonempty ι] in
theorem pair_upper (q : Tip S p) (A B : ι → Weighted S) (E : Finset (Fin p))
    (δ τ : ℝ) (hn : 0 < n) :
    share E δ τ (n+1) A B q - share E δ τ n A B q ≤
      ∑ w ∈ E ×ˢ E, pairsReady E δ τ n A B q w.1 w.2 := by
  simp only [share,pairsReady,Weighted.event_flag,← Weighted.eval_sub,← Weighted.eval_sum]
  refine (unif ι).eval_mono fun i _ => ?_
  have hz := sum_nonneg (s := E ×ˢ E)
    (fun w _ => flag_nonneg (Witness E δ τ n q w.1 w.2 (A i) (B i)))
  by_cases h : Ready E δ τ (n+1) q (A i) (B i)
  · by_cases hh : Ready E δ τ n q (A i) (B i)
    · rw [flag_one h,flag_one hh,sub_self]; exact hz
    obtain ⟨a,ha,b,hb,hw⟩ := find_witness h hh hn
    rw [flag_one h,flag_zero hh,sub_zero,← flag_one hw]
    exact single_le_sum (f := fun w : Fin p × Fin p => flag (Witness E δ τ n q w.1 w.2 (A i) (B i)))
      (fun _ _ => flag_nonneg _) (show (a,b) ∈ E ×ˢ E from mem_product.mpr ⟨ha,hb⟩)
  rw [flag_zero h]
  exact (sub_nonpos.mpr (flag_nonneg _)).trans hz

theorem share_step (q : Tip S p) (A B : ι → Weighted S) (δ : ℝ) (ht : 0 ≤ τ)
    (hn : 0 < n) (hE : E.card ≤ K) :
    τ^2 * (share E δ τ (n+1) A B q - share E δ τ n A B q)^2 ≤
      (K:ℝ)^4 * pilot B (share E δ τ n A B) q := by
  let W (w : Fin p × Fin p) := pairsReady E δ τ n A B q w.1 w.2
  let T := E ×ˢ E
  let R := pilot B (share E δ τ n A B) q
  have hr : 0 ≤ R := (unif ι).eval_nonneg fun i _ => (B i).eval_nonneg fun x _ =>
    (B i).eval_nonneg fun y _ => (share_unit _ _ _ _ _ _ _).1
  have he : (T.card:ℝ) ≤ (K:ℝ)^2 := by
    rw [show T = E ×ˢ E from rfl,card_product,sq]
    exact_mod_cast Nat.mul_le_mul hE hE
  have hl : (∑ w ∈ T, W w)^2 ≤ (T.card:ℝ) * ∑ w ∈ T, (W w)^2 := sq_sum_le_card_mul_sum_sq
  refine (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (sub_nonneg.mpr (share_mono E δ τ A B q (Nat.le_succ _)))
      (pair_upper q A B E δ τ hn) 2).trans hl) (sq_nonneg τ)).trans ?_
  rw [mul_left_comm,mul_sum]
  have hh : ∑ w ∈ T, τ^2*(W w)^2 ≤ T.card * R := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := T) fun w _ =>
      pair_lower q A B E δ ht n w.1 w.2
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,← sq,show (4:ℕ) = 2*2 from rfl,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) he _) hr

end Mott.Wind
