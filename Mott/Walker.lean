module

public import Mott.Observation

/-! # One tagged particle under the finite edge lottery -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}


def behind (x : Site L) (i : Axis) : Site L := Function.update x i ((finRotate L).symm (x i))

@[simp] theorem behind_ahead (x : Site L) (i : Axis) : behind (ahead x i) i = x := by
  simp [behind,ahead,-finRotate_apply,-finRotate_symm_apply]

@[simp] theorem ahead_behind (x : Site L) (i : Axis) : ahead (behind x i) i = x := by
  simp [behind,ahead,-finRotate_apply,-finRotate_symm_apply]

abbrev Ringing (L : ℕ) := Chime L × Bool

def ringing (P : PM (Chime L)) : PM (Ringing L) where
  p z := P.p z.1 / 2
  nonneg z := div_nonneg (P.nonneg z.1) (by norm_num)
  mass := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    simpa only [add_halves] using (show ∑ i, (P.p i / 2 + P.p i / 2) = 1 by simp [P.mass])

namespace Chime
variable {P : PM (Chime L)}

def ringAct (z : Ringing L) := act z.1 z.2

theorem ringing_eval (P : PM (Chime L)) (f : Ringing L → ℝ) :
    (ringing P).law.eval f =
      P.law.eval (fun c => (f (c,true) + f (c,false))/2) := by
  simp only [PM.law,Weighted.eval,ringing,Fintype.sum_prod_type,Fintype.sum_bool]
  exact sum_congr rfl fun _ _ => by ring

theorem ringing_delta (hp : Full P ρ) (f : Perm (Site L) → ℝ) :
    (ringing P).law.eval (fun z => f (ringAct z)) = f 1 +
      ρ/2 * ∑ e : Edge L, (f (swap (src e) (dst e)) - f 1) := by
  rw [ringing_eval]
  have he : P.law.eval (fun c => (f (ringAct (c,true)) + f (ringAct (c,false)))/2) - f 1 =
      P.law.eval (fun c => (f (exchange c) - f 1)/2) := by
    rw [← P.law.const_eval P.total (f 1),← Weighted.eval_sub]
    simp only [Weighted.eval_const,PM.total,mul_one]
    exact P.law.eval_congr fun c _ => by simp [ringAct,act]; ring
  rw [← sub_eq_iff_eq_add',he]
  simp only [Weighted.eval,PM.law,Fintype.sum_option,exchange,sub_self,zero_div,
    mul_zero,zero_add,hp _,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem axis_delta (f : Site L → ℝ) (x : Site L) (i : Axis) :
    ∑ y, (f (swap y (ahead y i) x) - f x) =
      (f (ahead x i) - f x) + (f (behind x i) - f x) := by
  have he (y : Site L) :
      f (swap y (ahead y i) x) - f x =
        (if y = x then f (ahead x i) - f x else 0) +
        (if y = behind x i then f (behind x i) - f x else 0) := by
    by_cases h : y = x
    · subst y
      rw [swap_apply_left,ite_eq_left rfl]
      split
      · rename_i he
        rw [← he,sub_self,add_zero]
      rw [add_zero]
    rw [ite_eq_right h,zero_add]
    by_cases hh : y = behind x i
    · subst y
      rw [ahead_behind,swap_apply_right,ite_eq_left rfl]
    have hn : x ≠ ahead y i := fun e => hh (by rw [e,behind_ahead])
    rw [ite_eq_right hh,swap_apply_of_ne_of_ne (Ne.symm h) hn,sub_self]
  simp_rw [he]
  simp [sum_add_distrib]

def laplace (f : Site L → ℝ) (x : Site L) :=
  ∑ i, ((f (ahead x i) - f x) + (f (behind x i) - f x))

theorem edge_delta (f : Site L → ℝ) (x : Site L) :
    ∑ e : Edge L, (f (swap (src e) (dst e) x) - f x) = 2*laplace f x := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,src,dst,Bool.false_eq_true,ite_false,ite_true]
  rw [sum_comm]
  simp_rw [swap_comm (ahead _ _) _]
  simp only [sum_add_distrib,axis_delta,laplace,two_mul]

theorem tag_step (hp : Full P ρ) (f : Site L → ℝ) (x : Site L) :
    (ringing P).law.eval (fun z => f (ringAct z x)) = f x + ρ*laplace f x := by
  rw [ringing_delta hp (fun g => f (g x)),Perm.one_apply,edge_delta]
  ring

end Chime
end Mott
