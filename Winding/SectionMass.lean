module

public import Winding.CrossBound

/-! # Weights at the time-zero section and probes that vanish on short cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}

structure Distribution (ρ : α → ℝ) : Prop where
  pos : ∀ x, 0 ≤ ρ x
  total : ∑ x, ρ x ≤ 1

omit [Fintype α] in
theorem net_union (ρ : α → ℝ) (hd : Disjoint A B) :
    netCharge ρ (A ∪ B) = netCharge ρ A + netCharge ρ B := sum_union hd

theorem Distribution.nonneg (h : Distribution ρ) (A : Finset α) : 0 ≤ netCharge ρ A :=
  sum_nonneg fun _ _ => h.pos _

theorem Distribution.le (h : Distribution ρ) (A : Finset α) : netCharge ρ A ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => h.pos _)).trans h.total

theorem Distribution.mono (h : Distribution ρ) (hs : A ⊆ B) : netCharge ρ A ≤ netCharge ρ B :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => h.pos _)

theorem Distribution.pair (h : Distribution ρ) (hd : Disjoint A B) :
    netCharge ρ A + netCharge ρ B ≤ 1 := by
  rw [← net_union _ hd]
  exact h.le _

theorem Distribution.three (h : Distribution ρ) (ht : Three f A B C₀) :
    netCharge ρ A + netCharge ρ B + netCharge ρ C₀ ≤ 1 := by
  rw [← net_union _ ht.left]
  exact h.pair ht.swap.joint

theorem Distribution.sum_loops (h : Distribution ρ) (f : Perm α) :
    ∑ A ∈ loops f, netCharge ρ A ≤ 1 := by
  unfold netCharge
  rw [participant_sum f (fun _ x => ρ x)]
  exact h.total

def fraction (δ : ℝ) (ρ : α → ℝ) (A B : Finset α) :=
  share δ (netCharge ρ A) (netCharge ρ B)

def spend (δ : ℝ) (ρ : α → ℝ) (A B : Finset α) :=
  debit δ (netCharge ρ A) (netCharge ρ B)

omit [Fintype α] in
theorem spend_skew (δ : ℝ) (ρ : α → ℝ) : Skew (spend δ ρ) :=
  fun _ _ => debit_skew _ _ _

omit [Fintype α] in
theorem spend_match (δ : ℝ) (ρ : α → ℝ) :
    Matches (spend δ ρ) (fraction δ ρ) (netCharge ρ) :=
  fun _ _ => by unfold spend fraction debit; ring

def Distant (R : Finset α → ι → ℝ) (ρ : α → ℝ) (δ : ℝ) :=
  ∀ A, netCharge ρ A ≤ 3*δ → R A = 0

theorem short_zero (hδ : 0 < δ) (hR : Distant R ρ δ)
    (a : Toss ι) (ha : A ∈ loops (D.run a)) (hx : netCharge ρ A ≤ δ) :
    score D (spend δ ρ) R (fraction δ ρ) a A = 0 := by
  rw [score,internal,hR A (by linarith only [hx,hδ])]
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,sub_zero]
  refine sum_eq_zero fun B hb => ?_
  have hd := distinct_loops ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
  by_cases hs : 2*δ ≤ netCharge ρ B
  · rw [fraction,share_zero hδ hx hs,zero_mul]
  have hh : netCharge ρ (A ∪ B) ≤ 3*δ := by rw [net_union ρ hd]; linarith
  rw [between,hR _ hh,bridge_zero,mul_zero]

end Mott.Wind.Probe
