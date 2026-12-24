module

public import Mott.Affected

/-! # The cut observable counting whole cycles above a threshold -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {p t r : ℕ} {f g : Wiring p} {i j a b : Fin p}


def share (t : ℕ) (f : Wiring p) (i : Fin p) : ℝ :=
  flag (Long t f i) / (orbit f i).card

def numberLong (t : ℕ) (f : Wiring p) := ∑ i, share t f i

theorem share_nonneg (t : ℕ) (f : Wiring p) (i : Fin p) : 0 ≤ share t f i :=
  div_nonneg (flag_nonneg _) (Nat.cast_nonneg _)

theorem numberLong_nonneg (t : ℕ) (f : Wiring p) : 0 ≤ numberLong t f :=
  sum_nonneg fun _ _ => share_nonneg _ _ _

theorem numberLong_le (t : ℕ) (f : Wiring p) : (t:ℝ)*numberLong t f ≤ p := by
  have ht (i) (_ : i ∈ (univ : Finset (Fin p))) : (t:ℝ)*share t f i ≤ 1 := by
    rw [share]
    by_cases h : Long t f i
    · rw [flag_one h,← mul_div_assoc,mul_one,div_le_iff₀
        (Nat.cast_pos.mpr (orbit_positive _ _)),one_mul]
      exact Nat.cast_le.mpr (le_of_lt h)
    rw [flag_zero h,zero_div,mul_zero]; exact zero_le_one
  simpa [numberLong,mul_sum] using sum_le_sum ht

theorem share_sum (t : ℕ) (f : Wiring p) (i : Fin p) :
    ∑ a ∈ orbit f i, share t f a = flag (Long t f i) := by
  have he (a) (ha : a ∈ orbit f i) : share t f a = share t f i := by
    simp only [share,Long,orbit_const ha]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,share,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (orbit_positive _ _)).ne']

theorem FlipAt.join_count (h : FlipAt f g i j) (hn : ¬ f.SameCycle i j) (t : ℕ) :
    numberLong t g - numberLong t f =
      flag (Long t g i) - (flag (Long t f i) + flag (Long t f j)) := by
  have ha (a) (hh : a ∈ (orbit g i)ᶜ) : share t g a = share t f a := by
    rw [h.orbits_join hn,mem_compl] at hh
    simp only [share,Long,h.outside hh]
  unfold numberLong
  rw [← sum_add_sum_compl (orbit g i) (share t g),
    ← sum_add_sum_compl (orbit g i) (share t f),
    sum_congr rfl ha,add_sub_add_right_eq_sub,share_sum,h.orbits_join hn,
    sum_union (orbit_apart hn),share_sum,share_sum]

theorem FlipAt.join_range (h : FlipAt f g i j) (hn : ¬ f.SameCycle i j) (t : ℕ) :
    |numberLong t g - numberLong t f| ≤ 1 := by
  rw [h.join_count hn,Long,Long,Long,h.joined_size hn]
  unfold flag
  split_ifs <;> first | omega | norm_num

theorem FlipAt.count_range (h : FlipAt f g i j) (hne : i ≠ j) (t : ℕ) :
    |numberLong t g - numberLong t f| ≤ 1 := by
  rcases h.cases hne with ⟨hn,_⟩|⟨_,hn⟩
  · exact h.join_range hn t
  rw [abs_sub_comm]
  exact h.symm.join_range hn t

end Mott
