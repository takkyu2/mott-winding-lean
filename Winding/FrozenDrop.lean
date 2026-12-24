module

public import Winding.FrozenDyadic

/-! # Only the dropped inputs contribute to the residual -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K F : Finset ι} {x y : Toss ι}
open Probe
variable {α : Type} [Fintype α] (D : Switches ι α) (q : α → ℝ)
  {T : Finset α} {p : α} {a : Toss ι} {d L : ℝ}

def dropHeat (T : Finset α) (p : α) (J K : Finset ι) (a : Toss ι) :=
  ∑ j ∈ J \ K, coef D q T p J a j ^ 2

omit [Fintype ι] in
theorem heat_nonneg (T : Finset α) (p : α) (J : Finset ι) (a : Toss ι) :
    0 ≤ heat D q T p J a := sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
theorem stripe_sub (hk : K ⊆ J) (T : Finset α) (p : α) (b : ι → ℝ) (a : Toss ι) :
    stripe D T p J b a - stripe D T p K b a = stripe D T p (J \ K) b a := by
  unfold stripe
  split
  · exact (sum_sdiff_eq_sub hk).symm
  exact sub_zero _

theorem residual (hb : D.Built) (ha : J ⊆ gates D T) (hk : K ⊆ J)
    (hl : live D T p J a) :
    (fair ι).avg J (fun c => (daughter D q T p c - stripe D T p K
      (coef D q T p J a) c)^2) a =
      (fair ι).avg J (single D T p) a * dropHeat D q T p J K a := by
  let r := coef D q T p J a
  let b := fun i => if i ∈ K then (0:ℝ) else r i
  have hs : (∑ i ∈ J, b i ^ 2) = dropHeat D q T p J K a := by
    rw [dropHeat,sdiff_eq_filter,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ K <;> simp [hi,b,r]
  rw [← hs,← stripe_avg D hb ha p a b]
  refine Weighted.eval_congr _ fun c _ => ?_
  dsimp only
  rw [on_fibre D q hb ha hl,stripe_sub D hk]
  apply congrArg (· ^ 2)
  unfold stripe
  split
  · rw [sdiff_eq_filter,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ K <;> simp [hi,b,r]
  rfl

theorem local_bound (hb : D.Built) (ha : J ⊆ gates D T) (hk : K ⊆ J)
    (hl : live D T p J a) (hL : 0 < L) (n : ℕ) :
    (fair ι).avg J (error (fair ι) (single D T p) (daughter D q T p) K
      (heat D q T p J a) L n) a ≤
    (fair ι).avg J (single D T p) a *
      (160/(L + heat D q T p J a) * dropHeat D q T p J K a) := by
  let r := coef D q T p J a
  have he : (∑ j ∈ K, r j ^ 2) ≤ heat D q T p J a :=
    sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => sq_nonneg _)
  have hz := two_steps (fair ι) (single D T p) (daughter D q T p)
    (stripe D T p K r) (fun _ => flag_nonneg _) hk hL (heat_nonneg D q T p J a) he
    (fun c => stripe_avg D hb (hk.trans ha) p c r) n a
  have hr : heat D q T p J a - (∑ j ∈ K, r j ^ 2) = dropHeat D q T p J K a :=
    (sum_sdiff_eq_sub hk).symm
  rw [hr] at hz
  unfold r at hz
  rw [residual D q hb ha hk hl] at hz
  exact hz.trans_eq (by ring)

end Mott.Wind.Freeze
