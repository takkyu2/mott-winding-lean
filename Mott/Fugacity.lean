module

public import Mott.Decompose

/-! # Exact dependence on chemical potential before taking the mesh limit -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}
  {B : Matrix S S ℝ} {h t w : ℝ} {z : Film S K n m} {G : Vicinity S}


theorem path_telescopes {A : Type} (u v : Fin (n+1) → A)
    (ha : ∀ i : Fin n, v i.castSucc = u i.succ) (f : A → ℝ) :
    ∑ i, (f (v i) - f (u i)) = f (v (Fin.last n)) - f (u 0) := by
  rw [sum_sub_distrib,Fin.sum_univ_castSucc (fun i => f (v i)),
    Fin.sum_univ_succ (fun i => f (u i))]
  simp only [ha]
  ring

theorem Valid.telescopes (hv : Valid z) (f : (S → ℕ) → ℝ) :
    ∑ j, ∑ i, (f (arrive (z j i)) - f (input (z j i))) =
      f (finalCount z) - f (initial z) := by
  rw [finalCount,initial,← path_telescopes (fun j => beginTape (z j)) (fun j => endTape (z j)) hv.1 f]
  exact sum_congr rfl fun j _ => path_telescopes (fun i => input (z j i))
    (fun i => arrive (z j i)) (hv.2 j) f

theorem tape_conserve {u : Tape S K n} (hu : Linked u) (i : Fin (n+1)) :
    ∑ x, input (u i) x = ∑ x, beginTape u x := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← hu i,conserve_draw,ih]

theorem Valid.conserve (hv : Valid z) (j : Fin (m+1)) (i : Fin (n+1)) :
    ∑ x, input (z j i) x = ∑ x, initial z x := by
  rw [tape_conserve (hv.2 _)]
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [← hv.1 j,endTape,conserve_draw,tape_conserve (hv.2 _),ih]

omit [DecidableEq S] in
theorem excess_cast (z : Film S K n m) :
    (excess z : ℝ) = ∑ x, ((initial z x : ℝ) - 1) := by
  simp [excess,sum_sub_distrib]

theorem draw_shift (B : Matrix S S ℝ) (h k t : ℝ) (u : Draw S K) :
    drawWeight B k t u =
    drawWeight B h t u * Real.exp (t * (k-h) * ∑ x, ((input u x : ℝ)-1)) := by
  unfold drawWeight
  rw [mul_sum,Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [rowWeight,rowWeight,mul_right_comm,← Real.exp_add]
  congr 2
  unfold atom input
  ring

def elapsed (n m : ℕ) (t : ℝ) : ℝ := ((m+1:ℕ):ℝ) * ((n+1:ℕ):ℝ) * t

theorem elapsed_eq (n m : ℕ) (w : ℝ) :
    elapsed n m (w / ((n+1:ℕ):ℝ)) = ((m+1:ℕ):ℝ) * w := by
  rw [elapsed,mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem local_shift (hv : Valid z) (B : Matrix S S ℝ) (h k t : ℝ) :
    localWeight B k t z =
      localWeight B h t z * Real.exp (elapsed n m t * (k-h) * excess z) := by
  have e (j i) : ∑ x, ((input (z j i) x : ℝ)-1) = (excess z : ℝ) := by
    rw [excess_cast,sum_sub_distrib,sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,
      hv.conserve]
  unfold localWeight
  simp only [draw_shift B h k,e,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← Real.exp_nat_mul]
  congr 2
  unfold elapsed
  ring

theorem film_shift (B : Matrix S S ℝ) (h k t : ℝ) (g : Join S) (z : Film S K n m) :
    filmWeight B k t g z =
      filmWeight B h t g z * Real.exp (elapsed n m t * (k-h) * excess z) := by
  by_cases hv : Valid z
  · rw [filmWeight_valid hv,filmWeight_valid hv,local_shift hv B h k,mul_right_comm]
  have he (a : ℝ) : filmWeight B a t g z = 0 := by
    by_contra hw; exact hv (film_linked hw)
  rw [he,he,zero_mul]

theorem closed_shift (B : Matrix S S ℝ) (h k t : ℝ) (z : Film S K n m) :
    closedW B k t z = closedW B h t z * Real.exp (elapsed n m t * (k-h) * excess z) :=
  film_shift _ _ _ _ _ _

theorem boardSum_center (K n m : ℕ) (B : Matrix S S ℝ) (h k w : ℝ) (g : Join S) :
    boardSum K n m (Fintype.card S) B k w g = boardSum K n m (Fintype.card S) B h w g := by
  unfold boardSum
  refine sum_congr rfl fun z _ => ?_
  split
  · rename_i hz
    rw [board_eq,board_eq,film_shift B h k,(excess_zero z).mpr hz]
    simp
  · rfl

end Mott
