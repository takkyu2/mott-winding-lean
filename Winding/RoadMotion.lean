module

public import Winding.RoadLimit

/-! # Simultaneous control of heights under disjoint support extensions -/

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

def height (G : X → X → Prop) (Q : Finset α → X → ℕ) (a : X → ℕ) (m : ℕ)
    (T : Finset α) (x : X) := (level G (Q T) a m x : ℝ)

def mild (G : X → X → Prop) (a : X → ℕ) (m : ℕ) :=
  ∀ x y, G x y → 32*a x ≤ 32*a y + m

section
omit [Fintype α] [Fintype X]

theorem Reduced.upper (hu : Reduced G u n) (q a : X → ℕ) (m : ℕ) :
    level G q a m (u 0) ≤ m*toll q u n + a (u n) := by
  have he (j) (hj : j ≤ n) :
      level G q a m (u 0) ≤ m*toll q u j + level G q a m (u j) := by
    induction j with
    | zero => simp [toll]
    | succ j ih =>
      refine le_trans (ih (by omega)) ?_
      rw [toll,toll,sum_range_succ,mul_add,add_assoc]
      exact Nat.add_le_add_left (one_step q a m (hu.moves j hj)) _
  exact (he n le_rfl).trans (Nat.add_le_add_left (ceiling _ _ _ _ _) _)

theorem Reduced.change (hu : Reduced G u n) (hx : u 0 = x)
    (he : level G q a m x = m*toll q u n + a (u n))
    {q' : X → ℕ} (hq : ∀ y, q y ≤ q' y) :
    |(level G q a m x:ℝ) - (level G q' a m x:ℝ)| ≤
      m * ((toll q' u n:ℝ) - toll q u n) := by
  have hv := hu.upper q' a m
  rw [hx] at hv
  have hl : level G q a m x ≤ level G q' a m x := by
    obtain ⟨v,k,hx',hw,hq'⟩ := route G q' a m x
    have hh := hw.upper q a m
    rw [hx'] at hh
    rw [hq']
    exact hh.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => hq _)) _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl)),he]
  have hi : (level G q' a m x:ℝ) ≤ m*(toll q' u n:ℝ) + a (u n) := by exact_mod_cast hv
  push_cast
  linarith only [hi]

theorem Reduced.cost (hu : Reduced G u n) (hx : u 0 = x)
    (he : level G q a m x = m*toll q u n + a (u n))
    (ha : mild G a m) (hm : 0 < m) : 32*toll q u n ≤ n := by
  have ht (i) (hi : i ≤ n) : 32*a x ≤ 32*a (u i) + m*i := by
    induction i with
    | zero => simp [hx]
    | succ i ih =>
      have hv := ha _ _ (hu.moves i hi)
      rw [Nat.mul_succ]
      have := ih (by omega)
      omega
  have hl := ceiling G q a m x
  have := ht n le_rfl
  rw [he] at hl
  apply le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm]
  omega

end

omit [Fintype X] in
theorem Rates.path_bound (h : Rates Q C) (ha : A ∈ loops f) (hu : Reduced G u n)
    (hx : u 0 = x) (he : level G (Q A) a m x = m*toll (Q A) u n + a (u n)) :
    ∑ B ∈ (loops f).erase A, |height G Q a m A x - height G Q a m (A∪B) x| ≤
      m * ((n:ℝ)*C) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h.toll_inc u n).upper f ha) (Nat.cast_nonneg m))
  rw [mul_sum]
  exact sum_le_sum fun B _ => hu.change hx he (fun y => Nat.cast_le.mp
    (show (Q A y:ℝ) ≤ Q (A ∪ B) y from (h y).mono subset_union_left))

theorem movement (h : Rates Q C) (hc : 0 ≤ C) (ha : A ∈ loops f)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (ht : dimmer G Q J K A ≠ 0) (h₀ : mild G a m) (hm : 0 < m) :
    ∑ x, ∑ B ∈ (loops f).erase A, |height G Q a m A x - height G Q a m (A∪B) x| ≤
      m * (32*K*C) := by
  choose u n hx hu he using route G (Q A) a m
  let F : Family G := ⟨u,n,hx,hu⟩
  have hh : total Q F A ≤ distance F/32 := by
    rw [total,distance,sum_div]
    refine sum_le_sum fun x _ => ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    change 32 * (toll (Q A) (u x) (n x):ℝ) ≤ (n x:ℝ)
    exact_mod_cast (hu x).cost (hx x) (he x) h₀ hm
  have hl : distance F ≤ 32*K := by linarith only [hh,total_limit hj hk ht F]
  refine (sum_le_sum fun x _ => h.path_bound ha (hu x) (hx x) (he x)).trans ?_
  rw [← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hc) (Nat.cast_nonneg _)

end Mott.Wind.Road
