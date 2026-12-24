module

public import Winding.RoadProduct

/-! # Cost of multiplying local fields by controlled height differences -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Road
open Probe
set_option synthInstance.maxSize 512

variable {α X : Type} [Fintype α] [Fintype X]
  {G : X → X → Prop} {q a : X → ℕ} {m n i j k : ℕ} {x y : X}
  {A T : Finset α} {f : Perm α} {u : ℕ → X}
variable {Q : Finset α → X → ℕ} {C J K : ℝ}
  {ι Y : Type} [Fintype ι] {S : Finset Y} {B : Finset α}
  {l r : Y → X} {E : Y → Finset α → ι → ℝ} {b : Y → ι → ℝ}


def travel (m : ℕ) (C k : ℝ) := 16*C*m*C + (2*(m*(32*k*C))*C + m*C)

theorem travel_nn (m : ℕ) (hc : 0 ≤ C) (hk : 0 ≤ K) : 0 ≤ travel m C K := by
  unfold travel
  positivity

theorem bundle_charge (hq : Rates Q C) (hc : 0 ≤ C)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (h₀ : mild G a m) (hm : 0 < m)
    (hl : Set.InjOn l S) (hr : Set.InjOn r S)
    (he : ∀ i ∈ S, ∀ T j, |E i T j| ≤ b i j)
    (hrow : ∀ i ∈ S, ∑ j, b i j ≤ C) (hcol : ∀ j, ∑ i ∈ S, b i j ≤ C)
    (hvar : ∀ i ∈ S, Changes (E i) C)
    (hd : ∀ i ∈ S, ∀ A, |height G Q a m A (l i) - height G Q a m A (r i)| ≤ m) :
    charge (m*C) (m*C*Fintype.card X) (travel m C K * Fintype.card X)
      (bundle S (dimmer G Q J (K*Fintype.card X)) (height G Q a m) l r E) := by
  let N := (Fintype.card X:ℝ)
  let v := dimmer G Q J (K*N)
  let H := height G Q a m
  have hv (A) : 0 ≤ v A := ramp_pos _ _
  have hv' (A) : v A ≤ 1 := ramp_le _ _
  have hs : (S.card:ℝ) ≤ N := by
    have he' := inject_sum hl (fun _ => 1) (fun _ => zero_le_one)
    simpa only [sum_const,nsmul_eq_mul,mul_one,N,card_univ] using he'
  constructor
  · refine ⟨fun j => m * ∑ i ∈ S, b i j,?_,
      fun j => mul_le_mul_of_nonneg_left (hcol _) (Nat.cast_nonneg _),?_⟩
    · exact bundle_rate (fun A => by rw [abs_of_nonneg (hv A)]; exact hv' A) he hd
    rw [← mul_sum,sum_comm,mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum hrow) ?_) (Nat.cast_nonneg _)
    rw [sum_const,nsmul_eq_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_right hs hc
  intro f A ha
  let F := fun x => ∑ B ∈ (loops f).erase A, move (fun T => H T x) A B
  have hf (x) : 0 ≤ F x := sum_nonneg fun _ _ => abs_nonneg _
  have hh : v A * ((∑ i ∈ S, F (l i)) + ∑ i ∈ S, F (r i)) ≤ 2*(m*(32*(K*N)*C)) := by
    by_cases ht : v A = 0
    · rw [ht,zero_mul]; unfold N; positivity
    have hd' : ∑ x, F x ≤ m * (32 * (K*N) * C) :=
      movement hq hc ha hj (mul_nonneg hk (Nat.cast_nonneg _)) ht h₀ hm
    rw [two_mul]
    exact (mul_le_of_le_one_left (add_nonneg (sum_nonneg fun _ _ => hf _)
      (sum_nonneg fun _ _ => hf _)) (hv' A)).trans (add_le_add
        ((inject_sum hl F hf).trans hd') ((inject_sum hr F hf).trans hd'))
  unfold bundle
  refine (sum_le_sum fun B _ => osc_sum _ _ A B).trans ?_
  rw [sum_comm]
  have hdim : Fluctuates v (16*C) := (hq.dimmer_inc G hc hj (mul_nonneg hk (Nat.cast_nonneg _))).steps
  refine (sum_le_sum fun i hi => bundle_move hv hv' hdim hc
    (fun j h T => (sum_le_sum fun k _ => he _ h T k).trans (hrow _ h))
    hvar hd ha i hi).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  change S.card*(16*C*m*C) + (v A * (((∑ i ∈ S, F (l i)) + ∑ i ∈ S, F (r i)) * C)
    + S.card*(m*C)) ≤ travel m C K * N
  rw [← mul_assoc (v A)]
  exact (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 16*C*m*C))
    (add_le_add (mul_le_mul_of_nonneg_right hh hc)
      (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ m*C)))).trans_eq (by unfold travel; ring)

end Mott.Wind.Road
