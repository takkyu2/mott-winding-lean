module

public import Mott.Advance

/-! # Entrance at a prescribed cut on a fixed schedule -/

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


theorem ring_le (x y : Site L) (i : Axis) : ringSep (x i) (y i) ≤ separation x y :=
  single_le_sum (f := fun j => ringSep (x j) (y j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

def Inward (a : Site L) (o : Sign) (d D : ℕ) (y : Site L) :=
  ∀ i, d ≤ (front o a y i).val ∧ (front o a y i).val ≤ D

variable [NeZero L]

theorem front_add (o : Sign) (a x y : Site L) (i : Axis) :
    front o a y i = front o a x i + front o x y i := by
  unfold front; split <;> abel

theorem front_size (o : Sign) (a x : Site L) (i : Axis) :
    ringSep 0 (front o a x i) ≤ separation a x := by
  unfold front
  split
  · rw [← Circle.dist_difference,Circle.dist_symm]; exact ring_le _ _ _
  rw [← Circle.dist_difference]; exact ring_le _ _ _

theorem inward (o : Sign) (hd : 2*d ≤ k) (hD : 2^25*k ≤ D) (hL : D < L)
    (hs : 2*separation a x ≤ k) (ht : 0 < score k (front o x y)) :
    Inward a o d D y := by
  intro i
  rw [front_add o a x y,Fin.val_add_eq_ite]
  obtain ⟨hi,hj⟩ := score_target ht i
  have he := front_size o a x i
  unfold ringSep Nat.dist at he; rw [Fin.val_zero] at he
  split <;> omega

theorem target_inward (o : Sign) (hd : 2*d ≤ k) (hD : 2^25*budget k j ≤ D)
    (hL : D < L) (a : Site L) : targets a (Inward a o d D) k j := by
  induction j generalizing k with
  | zero => trivial
  | succ j ih =>
    rw [budget_succ] at hD
    have hh := (growth_le k).trans (budget_le (growth k) j)
    exact ⟨⟨o,fun _ _ => inward o hd (by omega) hL⟩,ih (hd.trans (growth_le k)) hD⟩

theorem staged.enter (hs : staged b k j w) (hk : 0 < k) (hd : 2*d ≤ k)
    (hD : 2^25*budget k j ≤ D) (hL : D < L) (a : Site L) (o : Sign) :
    missed (Inward a o d D) b k j w a ≤ (63/64:ℝ)^j :=
  hs.start (target_inward o hd hD hL a) hk

end Chime
end Mott
