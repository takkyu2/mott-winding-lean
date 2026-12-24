module

public import Mott.Cycles

@[expose] public section
noncomputable section
open Classical Finset Equiv

namespace Mott
variable {N : ℕ}

theorem orbit_self (σ : Wiring N) (i : Fin N) : i ∈ orbit σ i :=
  mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.refl σ i⟩

theorem tag_eq (hN : 2 ≤ N) (σ : Wiring N) :
    tag σ = 1 + ((N : ℝ) - 1) * pair σ := by
  have h : (1 : ℝ) < N := by exact_mod_cast hN
  have hn : (N : ℝ) ≠ 0 := by linarith
  have hn' : (N : ℝ) - 1 ≠ 0 := by linarith
  have e (i : Fin N) : ((orbit σ i).card : ℝ) =
      (((orbit σ i).erase i).card : ℝ) + 1 := by
    exact_mod_cast (card_erase_add_one (orbit_self σ i)).symm
  unfold tag pair
  simp_rw [e, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Exact finite-size identity for any distribution on labelled permutations. -/
theorem tag_pair (N : ℕ) (hN : 2 ≤ N) (p : Wiring N → ℝ) (hp : ∑ σ, p σ = 1) :
    average p tag = 1 + ((N : ℝ) - 1) * average p pair := by
  unfold average
  simp_rw [tag_eq hN, mul_add, mul_one, sum_add_distrib, hp]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun σ _ => by ring

theorem orbit_const {σ : Wiring N} {i j : Fin N} (h : j ∈ orbit σ i) :
    orbit σ j = orbit σ i := by
  have hij := (mem_filter.mp h).2
  ext k
  simp only [orbit, mem_filter, mem_univ, true_and]
  exact ⟨fun hjk => hij.trans hjk, fun hik => hij.symm.trans hik⟩

theorem largest_sq (hN : 2 ≤ N) (σ : Wiring N) :
    largest σ ^ 2 ≤ tag σ / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht : (univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup _ ht (fun i => (orbit σ i).card)
  have hb : ((orbit σ i).card : ℝ) ^ 2 ≤ ∑ j, ((orbit σ j).card : ℝ) := by
    calc
      _ = ∑ j ∈ orbit σ i, ((orbit σ i).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, sq]
      _ = ∑ j ∈ orbit σ i, ((orbit σ j).card : ℝ) :=
        sum_congr rfl fun j hj => by rw [orbit_const hj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  unfold largest tag
  rw [hi, div_pow, div_div, sq (N : ℝ)]
  exact div_le_div_of_nonneg_right hb (mul_nonneg hn.le hn.le)

theorem pair_nonneg (hN : 2 ≤ N) (σ : Wiring N) : 0 ≤ pair σ := by
  have h : (1 : ℝ) < N := by exact_mod_cast hN
  unfold pair
  exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le))

theorem largest_bound (hN : 2 ≤ N) (σ : Wiring N) :
    largest σ ^ 2 ≤ pair σ + 1 / (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine (largest_sq hN σ).trans ?_
  rw [tag_eq hN]
  field_simp
  nlinarith [pair_nonneg hN σ]

/-- Finite-size correction for sampling distinct particles. -/
theorem largest_pair (N : ℕ) (hN : 2 ≤ N) (p : Wiring N → ℝ)
    (hpos : ∀ σ, 0 ≤ p σ) (hp : ∑ σ, p σ = 1) :
    (average p largest) ^ 2 ≤ average p pair + 1 / (N : ℝ) := by
  let a := average p largest
  have h (σ : Wiring N) : p σ * (2 * a * largest σ - a ^ 2) ≤
      p σ * (pair σ + 1 / (N : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (hpos σ)
    exact le_trans (by nlinarith [sq_nonneg (a - largest σ)]) (largest_bound hN σ)
  have hh := sum_le_sum (s := univ) (fun σ _ => h σ)
  simp_rw [mul_sub, mul_add, mul_left_comm (p _) (2 * a), sum_sub_distrib,
    sum_add_distrib, ← mul_sum, ← sum_mul, hp, one_mul] at hh
  change 2 * a * a - a ^ 2 ≤ average p pair + 1 / (N : ℝ) at hh
  change a ^ 2 ≤ _
  nlinarith

end Mott
