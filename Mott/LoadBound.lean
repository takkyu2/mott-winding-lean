module

public import Mott.LocalAction

/-! # Integrated occupation controls the interaction cost without a site cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

namespace Parcel
variable {D E : Parcel S} {d e : PathsIn S T} {z : Strip S p T} {i : Fin p}

omit [NeZero p] in
theorem two_positions {f g : Config S p} (i k : Fin p)
    (h : ∀ j, j ≠ i → j ≠ k → f j = g j) (x : S) :
    number (occupation f) x ≤ number (occupation g) x + 2 := by
  rw [number_eq_sum,number_eq_sum]
  have he : ∀ j, (if f j = x then 1 else 0 : ℕ) ≤ (if g j = x then 1 else 0) +
      ((if j = i then 1 else 0) + (if j = k then 1 else 0)) := by
    intro j
    by_cases hi : j = i
    · simp [hi]; split_ifs <;> omega
    by_cases hk : j = k
    · simp [hk]; split_ifs <;> omega
    simp [hi,hk,h j hi hk]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using
    sum_le_sum (s := univ) (fun j _ => he j)

theorem atom_inc {a b : ℕ} (hh : |h| ≤ 3/8) (he : a ≤ b+2) :
    atom h a - atom h b ≤ 4 * (b:ℝ) + 2 := by
  have hu : (a:ℝ) ≤ b + 2 := by exact_mod_cast he
  have ha : 0 ≤ (a:ℝ) := by positivity
  have hb : 0 ≤ (b:ℝ) := by positivity
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  unfold atom; push_cast
  nlinarith only [pow_le_pow_left₀ ha hu 2,mul_nonneg (show 0 ≤ 1+h by linarith) ha,
    mul_le_mul_of_nonneg_right (show h ≤ 1 by linarith) hb]

theorem local_inc (ha : D.Active z.1.1) (hq : D.Quiet z) (hh : |h| ≤ 3/8)
    (d : PathsIn S T) (j : Fin T) :
    D.Local h (atSlot (D.put d z) j) - D.Local h (D.reset z.1.1 (atSlot (D.put d z) j)) ≤
      4 * (∑ x ∈ D.region, (number (occupation (atSlot z j)) x : ℝ)) + 2 * D.region.card := by
  rw [hq.reset,Local,Local,← sum_sub_distrib,mul_sum,mul_comm 2,
    ← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun x _ => atom_inc hh (two_positions (resident z.1.1 D.left)
    (resident z.1.1 D.right) (fun k hi hk => atSlot_same ?_ d j) x)
  rintro (he|he)
  · exact hi ((resident_place ha.1).mp he)
  exact hk ((resident_place ha.2.1).mp he)

theorem extra_bound (ha : D.Active z.1.1) (hq : D.Quiet z) (hh : |h| ≤ 3/8)
    (hl : D.load t z ≤ 1) (ht : 0 ≤ t) (ht' : t*T*D.region.card ≤ 1)
    (d : PathsIn S T) : t*D.extra h (D.put d z) ≤ 6 := by
  rw [extra,put_occ]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => local_inc ha hq hh d j) ht).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold load at hl
  linarith only [hl,ht']

end Parcel
end Mott
