module

public import Mott.Regular

/-! # Small total activity at a vertex, with an exponential reserve -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f : Ω → ℝ} {D E : Finset V} {A : Finset Ω} {p q : Ω} {x : V}


def Light (w : Ω → ℝ) : Prop :=
  ∀ A : Finset V, (∑ p, if F.supp p = A then w p else 0) ≤ Real.exp (-16 * A.card)

def size (p : Ω) : ℝ := (F.supp p).card

def reserve (w : Ω → ℝ) (p : Ω) := w p * Real.exp (2 * F.size p)

omit [DecidableEq Ω] [DecidableEq V] [Fintype Ω] in
theorem size_nonneg (p : Ω) : 0 ≤ F.size p := Nat.cast_nonneg _

omit [DecidableEq Ω] [DecidableEq V] [Fintype Ω] in
theorem le_reserve (hw : ∀ p, 0 ≤ w p) (p : Ω) : w p ≤ F.reserve w p :=
  le_mul_of_one_le_right (hw p)
    (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (F.size_nonneg _)))

omit [DecidableEq Ω] in
theorem hits_group (D : Finset V) (x : V) (w : Ω → ℝ) :
    ∑ p ∈ F.hits D x, w p =
      ∑ A ∈ D.powerset, if x ∈ A ∧ F.graph.Connected A then
        ∑ p, if F.supp p = A then w p else 0 else 0 := by
  classical
  rw [← sum_filter, sum_comm]
  have he : F.hits D x = univ.filter (fun p =>
      F.supp p ∈ D.powerset.filter (fun A => x ∈ A ∧ F.graph.Connected A)) := by
    ext p; rw [mem_hits,mem_objects,mem_filter,mem_filter,mem_powerset]
    simp only [mem_univ]; tauto
  rw [he,sum_filter]
  exact sum_congr rfl fun p _ => by rw [sum_ite_eq]

theorem exp_minus14 : Real.exp (-14) ≤ 1/4096 := by
  have he := Real.add_one_le_exp 1
  have hh : (2:ℝ) ^ 14 ≤ (Real.exp 1) ^ 14 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

omit [DecidableEq Ω] in
theorem reserve_light (hs : F.Light w) (A : Finset V) :
    (∑ p, if F.supp p = A then F.reserve w p else 0) ≤ (1/4096:ℝ)^A.card := by
  calc
    _ = (∑ p, if F.supp p = A then w p else 0) * Real.exp (2 * A.card) := by
      rw [sum_mul]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : F.supp p = A <;> simp [reserve,size,hp]
    _ ≤ Real.exp (-16 * A.card) * Real.exp (2 * A.card) :=
      mul_le_mul_of_nonneg_right (hs A) (Real.exp_pos _).le
    _ = Real.exp (-14) ^ A.card := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_minus14 _

omit [DecidableEq Ω] in
theorem light_hits (hd : ∀ x, (F.graph.hood x).card ≤ 9) (hs : F.Light w)
    (D : Finset V) (x : V) :
    ∑ p ∈ F.hits D x, F.reserve w p ≤ 1/2048 := by
  rw [F.hits_group]
  have hh := F.graph.connected_bound hd (by norm_num : (0:ℝ) ≤ 1/4096)
    (by norm_num) D x
  refine (sum_le_sum fun A _ => ?_).trans (hh.trans (by norm_num))
  split
  · exact F.reserve_light hs _
  exact le_rfl

omit [DecidableEq Ω] in
theorem light_cost (hd : ∀ x, (F.graph.hood x).card ≤ 9) (hw : ∀ p, 0 ≤ w p)
    (hs : F.Light w) (D : Finset V) (x : V) :
    ∑ p ∈ F.hits D x, w p ≤ 1 :=
  (sum_le_sum (fun p _ => F.le_reserve hw p)).trans
    ((F.light_hits hd hs D x).trans (by norm_num))

omit [DecidableEq Ω] in
theorem light_total (hd : ∀ x, (F.graph.hood x).card ≤ 9) (hw : ∀ p, 0 ≤ w p)
    (hs : F.Light w) (D : Finset V) :
    ∑ p ∈ F.objects D, w p ≤ D.card := by
  simpa only [mul_one] using F.objects_sum hw (F.light_cost hd hw hs D)

omit [DecidableEq Ω] [Fintype Ω] in
theorem ban_bound (hd : ∀ x, (F.graph.hood x).card ≤ 9) (p : Ω) :
    ((F.ban p).card : ℝ) ≤ F.size p * 9 := by
  unfold size ban
  exact_mod_cast F.graph.near_card hd (F.supp p)

omit [DecidableEq Ω] [Fintype Ω] in
theorem cost_bound (hd : ∀ x, (F.graph.hood x).card ≤ 9) (f : Ω → ℝ) (p : Ω) :
    (1+|f p|) * F.cost f p ≤ 10 * Real.exp (2 * F.size p) * Real.exp (2 * |f p|) := by
  have h := F.ban_bound hd p
  have hs := F.size_nonneg p
  have hf := abs_nonneg (f p)
  have he : F.cost f p ≤ 10 * Real.exp (F.size p + |f p|) := by
    unfold cost; linarith [Real.add_one_le_exp (F.size p + |f p|)]
  have hu : 1 + |f p| ≤ Real.exp (F.size p + |f p|) := by
    linarith [Real.add_one_le_exp (F.size p + |f p|)]
  refine (mul_le_mul hu he (F.cost_nonneg _ _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,mul_assoc, ← Real.exp_add]
  congr 2; ring


omit [DecidableEq Ω] in
theorem small_mark (hd : ∀ x, (F.graph.hood x).card ≤ 9) (hw : ∀ p, 0 ≤ w p)
    (hs : F.Light w) (R : Finset Ω) : F.Small w (mark R) := by
  intro D x
  calc
    _ ≤ ∑ p ∈ F.hits D x, 20 * F.reserve w p := by
      refine sum_le_sum fun p _ => ?_
      rw [reserve,mul_left_comm (20:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (hw p)
      have he : |mark R p| ≤ 1 := by rw [abs_of_nonneg (mark_nonneg _ _)]; exact mark_le _ _
      have h1 : 1 + |mark R p| ≤ 2 := by linarith
      have h2 : F.cost (mark R) p ≤ 10 * Real.exp (2 * F.size p) := by
        unfold cost
        linarith [Real.add_one_le_exp (2 * F.size p),F.ban_bound hd p,F.size_nonneg p]
      nlinarith [mul_le_mul h1 h2 (F.cost_nonneg _ _) (by norm_num)]
    _ ≤ _ := by rw [← mul_sum]; linarith [F.light_hits hd hs D x]

omit [DecidableEq Ω] in
theorem small_pair {u v : Ω → ℝ} (hd : ∀ x, (F.graph.hood x).card ≤ 9)
    (hw : ∀ p, 0 ≤ w p) (hu : F.Light u) (hv : F.Light v)
    (hb : ∀ p, w p * Real.exp (2 * |f p|) ≤ u p + v p) : F.Small w f := by
  intro D x
  calc
    _ ≤ ∑ p ∈ F.hits D x, 10 * (F.reserve u p + F.reserve v p) := by
      refine sum_le_sum fun p _ => ?_
      refine (mul_le_mul_of_nonneg_left (F.cost_bound hd f p) (hw p)).trans ?_
      unfold reserve
      convert mul_le_mul_of_nonneg_left (hb p)
        (show 0 ≤ 10 * Real.exp (2*F.size p) by positivity) using 1 <;> ring
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      linarith [F.light_hits hd hu D x, F.light_hits hd hv D x]

end Mott.Catalogue
