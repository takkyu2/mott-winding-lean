module

public import Winding.LocalEdge

/-! # Charging a long dual crossing by first exits

The price is the sum of the departure tolls. No bound on the number of
steps is imposed. The same path may visit a site arbitrarily often.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

def price (f : ℕ → Site L) (q : Site L → ℕ) (b : ℕ) := ∑ j ∈ range b, q (f j)
def fare (f : ℕ → Site L) (q : Site L → ℕ) (a b : ℕ) : ℝ :=
  (price f q b:ℝ) - price f q a

def spanD (f : ℕ → Site L) (a b : ℕ) : ℝ := separation (f a) (f b)
def steps (f : ℕ → Site L) (a b : ℕ) := ∀ j, a ≤ j → j < b → separation (f j) (f (j+1)) ≤ 1
def within (f : ℕ → Site L) (R a b : ℕ) :=
  ∀ j, a ≤ j → j ≤ b → separation (f a) (f j) ≤ R

theorem price_step (f : ℕ → Site L) (q : Site L → ℕ) (b : ℕ) :
    price f q (b+1) = price f q b + q (f b) := sum_range_succ _ _

theorem fare_pos (f : ℕ → Site L) (q : Site L → ℕ) (hab : a ≤ b) : 0 ≤ fare f q a b :=
  sub_nonneg.mpr (Nat.cast_le.mpr (sum_le_sum_of_subset (range_mono hab)))

theorem fare_add (f : ℕ → Site L) (q : Site L → ℕ) (a b m : ℕ) :
    fare f q a b + fare f q b m = fare f q a m := by unfold fare; ring

theorem distance (f : ℕ → Site L) (a j b : ℕ) :
    spanD f a b ≤ spanD f a j + spanD f j b := by
  unfold spanD
  exact_mod_cast sep_triangle (f a) (f j) (f b)

theorem steps.part (h : steps f a b) (hi : a ≤ u) (hj : v ≤ b) : steps f u v :=
  fun j h₁ h₂ => h j (hi.trans h₁) (h₂.trans_le hj)

theorem paid (hab : a ≤ b) (h : steps f a b)
    (hp : ∀ j, a ≤ j → j < b → 0 < q (f j)) :
    spanD f a b ≤ fare f q a b := by
  induction b, hab using Nat.le_induction with
  | base => simp [spanD,fare]
  | succ b hb ih =>
    refine (distance f a b (b+1)).trans ?_
    rw [← fare_add f q a b (b+1)]
    refine add_le_add (ih (h.part le_rfl (by omega)) (fun j h₁ h₂ => hp j h₁ (by omega))) ?_
    rw [fare,price_step,Nat.cast_add,add_sub_cancel_left,spanD]
    exact Nat.cast_le.mpr ((h b hb (by omega)).trans (hp b hb (by omega)))

theorem first_exit (h : steps f a b) (hr : 0 < R) (hw : ¬within f R a b) :
    ∃ m, a < m ∧ m ≤ b ∧ within f R a m ∧ separation (f a) (f m) = R := by
  unfold within at hw
  push Not at hw
  have hex : ∃ j, a ≤ j ∧ j ≤ b ∧ R ≤ separation (f a) (f j) := by
    obtain ⟨j,hj,hu,hd⟩ := hw
    exact ⟨j,hj,hu,hd.le⟩
  let m := Nat.find hex
  obtain ⟨hl,hu,hd⟩ := Nat.find_spec hex
  have hl' : a < m := lt_of_le_of_ne hl (by
    intro he
    change R ≤ separation (f a) (f m) at hd
    rw [he,sep_self] at hd; omega)
  have he (j) (hj : a ≤ j) (hj' : j < m) : separation (f a) (f j) < R :=
    lt_of_not_ge fun hp => Nat.find_min hex hj' ⟨hj,hj'.le.trans hu,hp⟩
  have ht : m ≤ b := hu
  have hm : separation (f a) (f m) = R := by
    have hi := he (m-1) (by omega) (by omega)
    have hj := h (m-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hj
    exact le_antisymm ((sep_triangle (f a) (f (m-1)) (f m)).trans (by omega)) hd
  refine ⟨m,hl',hu,?_,hm⟩
  intro j hj hj'
  rcases eq_or_lt_of_le hj' with rfl|hj'
  · exact hm.le
  exact (he _ hj hj').le

theorem extend_estimate (hab : a ≤ b) (h : steps f a b)
    (hA : 0 < A) (hη : 0 < η) (hR : 0 < R) (hpay : (A+η)*E ≤ η*R)
    (hlocal : ∀ u v, a ≤ u → u ≤ v → v ≤ b → within f R u v →
      spanD f u v ≤ A*fare f q u v+E) :
    spanD f a b ≤ (A+η)*fare f q a b + E := by
  generalize hlen : b - a = m
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    by_cases hw : within f R a b
    · exact (hlocal a b le_rfl hab le_rfl hw).trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (fare_pos f q hab)) _)
    obtain ⟨j,hj,hb,hw',he⟩ := first_exit h hR hw
    have hx := hlocal a j le_rfl hj.le hb hw'
    have hd : spanD f a j = (R:ℝ) := congrArg Nat.cast he
    have ha : spanD f a j ≤ (A+η)*fare f q a j := by
      rw [hd] at hx ⊢
      apply le_of_mul_le_mul_left _ hA
      linarith only [mul_le_mul_of_nonneg_left hx (add_pos hA hη).le,hpay]
    have ht := ih (b-j) (by omega) hb (h.part hj.le le_rfl)
      (fun u v hu => hlocal u v (hj.le.trans hu)) rfl
    refine (distance f a j b).trans ((add_le_add ha ht).trans_eq ?_)
    rw [← add_assoc,← mul_add,fare_add]

end Passage
end Mott.Wind
