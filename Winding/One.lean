module

public import Winding.Share

/-! # A label chosen before sampling whose cycle fills a randomly chosen large box -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α τ δ : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}
  {G : ℕ} {Y : Site G → ι → Weighted S}

variable [Fintype ι] [Nonempty ι] {P : Weighted (Tip S p)} {d : ℝ} {n K : ℕ}

def oneBox (δ : ℝ) (A : ι → Weighted S) (a : Fin p) (q : Tip S p) :=
  (unif ι).event fun i => 1-δ ≤ (A i).eval (touched {a} q)

omit [Nonempty ι] in
theorem share_one (hδ : δ < 1) (τ : ℝ) (E : Finset (Fin p)) (A B : ι → Weighted S)
    (q : Tip S p) :
    share E δ τ 1 A B q ≤ ∑ a ∈ E, oneBox δ A a q := by
  simp only [share,oneBox,Weighted.event_flag,← Weighted.eval_sum]
  refine (unif ι).eval_mono fun i _ => ?_
  by_cases hh : Ready E δ τ 1 q (A i) (B i)
  · rw [flag_one hh]
    obtain ⟨F,hF,hc,ht,_⟩ := hh
    have hn : F ≠ ∅ := by
      rintro rfl
      simp [touched,Live,flag,Weighted.eval] at ht
      linarith
    obtain ⟨a,rfl⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr (nonempty_iff_ne_empty.mpr hn)))
    conv_lhs => rw [← flag_one ht]
    exact single_le_sum (f := fun b => flag (1-δ ≤ (A i).eval (touched {b} q)))
      (fun _ _ => flag_nonneg _) (hF (mem_singleton_self _))
  rw [flag_zero hh]
  exact sum_nonneg fun _ _ => flag_nonneg _

omit [Nonempty ι] in
theorem find_label (hδ : δ < 1) (hK : 0 < K) (he : E.card ≤ K)
    (hd : 0 < d) (hh : d ≤ P.eval (share E δ τ 1 A B)) :
    ∃ a ∈ E, d/K ≤ P.eval (oneBox δ A a) := by
  have hi := hh.trans (P.eval_mono fun q _ => share_one hδ τ E A B q)
  rw [P.eval_sum] at hi
  have hn : E.Nonempty := by
    by_contra! hn
    rw [hn,sum_empty] at hi
    exact hd.not_ge hi
  obtain ⟨a,ha,hu⟩ := exists_max_image E (fun b => P.eval (oneBox δ A b)) hn
  refine ⟨a,ha,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hv := hi.trans (sum_le_sum hu)
  rw [sum_const,nsmul_eq_mul] at hv
  rw [mul_comm]
  exact hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he)
    (P.eval_nonneg fun _ _ => Weighted.event_nonneg _ _))

def Allowance (K : ℕ) (τ b : ℝ) : Prop :=
    ∀ {S ι : Type} [Fintype S] [Fintype ι] [Nonempty ι]
      {p : ℕ} [NeZero p] {P : Weighted (Tip S p)} {A B : ι → Weighted S}
      {E : Finset (Fin p)} {δ d : ℝ}, δ < 1 → P.total = 1 → stable P B d → d ≤ b →
      E.card ≤ K → 1/2 ≤ P.eval (share E δ τ K A B) →
      ∃ a ∈ E, b/K ≤ P.eval (oneBox δ A a)

theorem one_budget (hK : 0 < K) (ht : 0 < τ) :
    ∃ b > 0, Allowance K τ b := by
  obtain ⟨b,hb,hm⟩ := merge_budget hK ht
  refine ⟨b,hb,?_⟩
  intro S ι _ _ _ p _ P A B E δ d hδ hp hs hd he hf
  exact find_label hδ hK he hb (hm hp hs hd he hf)

end Mott.Wind
