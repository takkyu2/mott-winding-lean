module

public import Winding.SecondBound

/-! # A componentwise budget and the cost of adding disjoint cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}

variable {b : ι → ℝ} {K : ℝ}

def Budget (R : Finset α → ι → ℝ) (b : ι → ℝ) :=
  ∀ T i, R T i ^ 2 ≤ b i

def Addition (K : ℝ) :=
  ∀ (f : Perm α) (A : Finset α), A ∈ loops f →
    ∑ B ∈ (loops f).erase A, halfNorm D (changeAt R A B) A ≤ K

omit [Fintype ι] [Fintype α] [DecidableEq ι] in
theorem budget_pos (hb : Budget R b) (i : ι) : 0 ≤ b i :=
  (sq_nonneg _).trans (hb ∅ i)

theorem total_budget (hb : Budget R b)
    (f : Perm α) : ∑ A ∈ loops f, ∑ j ∈ gates D A, b j ≤ ∑ j, b j := by
  simp only [gates,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_eq_single_of_mem (loop f (D.left j)) (listed _ _)]
  · split
    · exact le_rfl
    exact budget_pos R hb j
  intro A ha hn
  exact ite_eq_right fun h => hn (identify ha h.1).symm

theorem base_le (hb : Budget R b) (f : Perm α) : baseCost D R f ≤ ∑ j, b j :=
  (sum_le_sum (s := loops f) (fun A _ => sum_le_sum (s := gates D A) (fun i _ => hb A i))).trans
    (total_budget D R hb f)

theorem weighted_le (hb : Budget R b) (ha : Addition D R K) (hk : 0 ≤ K)
    (hρ : Distribution ρ) (f : Perm α) :
    pairAll f (weightedPairs D R ρ) ≤ K + ∑ j, b j := by
  unfold weightedPairs
  rw [pair_add]
  apply add_le_add
  · refine le_trans ?_ ((mul_le_of_le_one_right hk (hρ.sum_loops f)))
    rw [mul_sum]
    refine sum_le_sum fun A hA => ?_
    unfold thirdRate
    dsimp only
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha f A hA) (hρ.nonneg _)
  refine le_trans ?_ (total_budget D R hb f)
  refine sum_le_sum fun A _ => ?_
  have hp : 0 ≤ ∑ j ∈ gates D A, b j := sum_nonneg (fun j _ => budget_pos R hb j)
  have hs : ∑ B ∈ (loops f).erase A, netCharge ρ B ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hρ.nonneg _)).trans
      (hρ.sum_loops f)
  refine le_trans ?_ (mul_le_of_le_one_right hp hs)
  rw [mul_sum]
  exact sum_le_sum fun B _ => mul_le_mul_of_nonneg_right
    (sum_le_sum fun j _ => hb (A ∪ B) j) (hρ.nonneg _)

def expense (δ K J : ℝ) := 3*J + 16*slope δ*(K+J)

theorem affordable (hD : D.Built) (hb : Budget R b) (ha : Addition D R K) (hk : 0 ≤ K)
    (hρ : Distribution ρ) (hδ : 0 < δ) :
    (fair ι).law.eval (secondTest D (spend δ ρ) R (fraction δ ρ)) ≤ expense δ K (∑ j, b j) := by
  refine (second_bound D R hD hδ hρ).trans ?_
  have h₁ : (fair ι).law.eval (fun a => baseCost D R (D.run a)) ≤ ∑ j, b j :=
    ((fair ι).law.eval_mono (g := fun _ => ∑ j, b j) (fun _ _ => base_le D R hb _)).trans_eq
      (by rw [Weighted.eval_const,Coins.total,mul_one])
  have h₂ : (fair ι).law.eval (fun a => pairAll (D.run a) (weightedPairs D R ρ)) ≤ K + ∑ j, b j :=
    ((fair ι).law.eval_mono (g := fun _ => K + ∑ j, b j)
      (fun _ _ => weighted_le D R hb ha hk hρ _)).trans_eq
      (by rw [Weighted.eval_const,Coins.total,mul_one])
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num) (zero_le_one.trans (slope_one hδ))))

end Mott.Wind.Probe
