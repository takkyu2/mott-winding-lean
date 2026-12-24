module

public import Mott.Contract

/-! # A finite program with geometric comparison scales and prescribed checks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable {b d D : ℕ} {a : Site L} {T : Site L → Prop}


def block (k : ℕ) := 2^29*k^2

def budget (k j : ℕ) := (2^32)^j*k

noncomputable def horizon (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => block k + horizon (growth k) j

theorem budget_succ (k j : ℕ) : budget k (j+1) = budget (growth k) j := by
  rw [budget,budget,growth,pow_succ,Nat.mul_assoc]

theorem budget_le (k j : ℕ) : k ≤ budget k j :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem growth_le (k : ℕ) : k ≤ growth k := by unfold growth; omega

theorem horizon_le (k j : ℕ) : horizon k j ≤ budget k j ^ 2 := by
  suffices k^2 + horizon k j ≤ budget k j ^ 2 by omega
  induction j generalizing k with
  | zero => simp [horizon,budget]
  | succ j ih =>
    rw [horizon,budget_succ]
    have hh : k^2 + block k ≤ (growth k)^2 := by
      rw [block,growth,mul_pow]; generalize k^2 = v; omega
    have ha := ih (growth k)
    omega

noncomputable def staged (b k : ℕ) : ℕ → List (Chime L) → Prop
  | 0, _ => True
  | j+1, w => Drive k (w.take (block k*b)) ∧
    staged b (growth k) j (w.drop (block k*b))

noncomputable def missed (T : Site L → Prop) (b k : ℕ) : ℕ → List (Chime L) → Site L → ℝ
  | 0, _, _ => 1
  | j+1, w, x =>
    through (w.take (block k*b)) (fun y =>
      flag (¬ T y) * missed T b (growth k) j (w.drop (block k*b)) y) x

noncomputable def targets (a : Site L) (T : Site L → Prop) (k : ℕ) : ℕ → Prop
  | 0 => True
  | j+1 => Toward a k T ∧ targets a T (growth k) j

theorem staged.bound (hs : staged b k j w) (ht : targets a T k j) (hk : 0 < k)
    (x : Site L) : missed T b k j w x ≤ (63/64:ℝ)^j * barrier a k x := by
  induction j generalizing w k x with
  | zero => rw [pow_zero,one_mul,missed]; exact barrier_one _ _ _
  | succ j ih =>
    rw [staged] at hs
    rw [targets] at ht
    rw [missed,pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.1.contract hk ht.1 x) (by positivity))
    rw [← through_mul]
    refine through_mono (fun y => ?_) _ _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih hs.2 ht.2 (hk.trans_le (growth_le k)) y) (flag_nonneg _)

theorem staged.start (hs : staged b k j w) (ht : targets a T k j) (hk : 0 < k) :
    missed T b k j w a ≤ (63/64:ℝ)^j := by
  simpa [barrier] using hs.bound ht hk a

theorem compass_bound [NeZero L] (ht : Pace b ρ) (hp : Full P ρ)
    (hb : 16 ≤ b) (hk : 0 < k) (hL : 2^24 * budget k j < L) :
    (P.words (horizon k j*b)).event (fun w => ¬staged b k j w) ≤
      j * (9*((L^3:ℕ):ℝ)*Real.exp (1/4 - k/64)) := by
  induction j generalizing k with
  | zero => simp [horizon,Weighted.event_flag,staged,flag]
  | succ j ih =>
    rw [budget_succ] at hL
    have h₁ : 2^24*k < L := by
      have := (growth_le k).trans (budget_le (growth k) j)
      omega
    have he := (ht.zoom hb hk h₁).drive hp
    rw [← show block k = 2^29*k^2 from rfl] at he
    have hf := ih (hk.trans_le (growth_le k)) hL
    let B := 9*((L^3:ℕ):ℝ)*Real.exp (1/4-k/64)
    have hg : (P.words (horizon (growth k) j*b)).event
        (fun w => ¬staged b (growth k) j w) ≤ j*B := by
      refine hf.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity))
      linarith [show (k:ℝ) ≤ growth k by exact_mod_cast growth_le k]
    rw [horizon,Nat.add_mul,Weighted.event_flag,PM.words_append,Nat.cast_succ,add_mul,one_mul,
      add_comm ((j:ℝ)*_)]
    refine le_trans ?_ (add_le_add he hg)
    rw [Weighted.event_flag,Weighted.event_flag,← (P.words (block k*b)).const_eval (PM.words_total _ _)
      ((P.words (horizon (growth k) j*b)).eval _),← Weighted.eval_add]
    refine Weighted.eval_mono _ fun u hu => ?_
    rw [← (P.words (horizon (growth k) j*b)).const_eval (PM.words_total _ _) (flag _),
      ← Weighted.eval_add]
    refine Weighted.eval_mono _ fun v _ => ?_
    have hl : u.length = block k*b := P.words_length hu
    rw [staged,← hl,List.take_left,List.drop_left]
    by_cases h : Drive k u <;> by_cases g : staged b (growth k) j v <;> simp [flag,h,g]

end Chime
end Mott
