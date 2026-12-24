module

public import Mott.Pulse

/-! # An exact change of logical names, with the remaining permutation at the seam -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]


theorem advance_stamp (π : Reel p n m) (t : Stamp n m) :
    π t.1 t.2 * offsetPerm π t = offsetPerm π (tick n m t) *
      (if t = terminal n m then turn π else 1) := by
  rcases t with ⟨a,b⟩
  simp only [advance_dial,terminal,Prod.mk.injEq]

theorem advance_at (π : Reel p n m) {t : Stamp n m} (ht : t ≠ terminal n m) :
    π t.1 t.2 * offsetPerm π t = offsetPerm π (tick n m t) := by
  rw [advance_stamp,ite_eq_right ht,mul_one]

theorem finish_at (π : Reel p n m) :
    π (Fin.last m) (Fin.last n) * offsetPerm π (terminal n m) = turn π := by
  rw [show Fin.last m = (terminal n m).1 from rfl,show Fin.last n = (terminal n m).2 from rfl,
    advance_stamp,ite_eq_left rfl,show tick n m (terminal n m) = (0,0) by simp [terminal],
    offsetPerm_zero,one_mul]

theorem overlay_turn (π σ f : Reel p n m)
    (h : ∀ t : Stamp n m, σ t.1 t.2 * offsetPerm π t = π t.1 t.2 * offsetPerm π t * f t.1 t.2) :
    turn σ = turn π * turn f := by
  have he (t : Stamp n m) : offsetPerm σ t = offsetPerm π t * offsetPerm f t := by
    refine tick_induction (A := fun u => offsetPerm σ u = offsetPerm π u * offsetPerm f u)
      (by simp) ?_ t
    intro u hu ih
    rw [← advance_at σ hu,← advance_at π hu,← advance_at f hu,ih,← mul_assoc,h,mul_assoc]
  rw [← finish_at σ,← finish_at π,← finish_at f,he,← mul_assoc]
  have hh := h (terminal n m)
  rw [show (terminal n m).1 = Fin.last m from rfl,
    show (terminal n m).2 = Fin.last n from rfl] at hh
  rw [hh,mul_assoc]

namespace Book
variable (B : Book τ L K n m p d) [NeZero p] {π : Reel p n m}

def panel (B : Book τ L K n m p d) {π : Reel p n m} (hπ : B.chart.Follows π) :
    Stage B.Mark τ p where
  toPairs := B.leads hπ
  together _ := rfl

def micro (i : B.Mark) := (B.path i).a.2

def tagLayer (_B : Book τ L K n m p d) (π : Reel p n m) (s : Port p n m) := (s.1.1,past π s)

theorem tag_flip (hπ : B.chart.Follows π) (c : Toss B.Mark) (s : Port p n m) :
    B.tagLayer π (B.contacts.flip c s) =
      ((B.panel hπ).reindex B.cal.layer).flip (pulse B.micro c s.1.2) (B.tagLayer π s) := by
  refine B.contacts.local_map _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro i hi
    have ht := (B.input_iff.mp hi).1
    rw [pulse,ht]; exact ite_eq_left rfl
  intro i he v hv hg
  have ht := (B.input_iff.mp hv).1
  have hi : B.micro i = s.1.2 := by
    by_contra hn; simp [pulse,hn] at he
  have hv' : s.1 = v.1 := Prod.ext (congrArg (@Prod.fst (Fin (m+1)) (Fin p)) hg)
    (hi.symm.trans (congrArg Prod.snd ht.symm))
  have hh : past π s = past π v := congrArg Prod.snd hg
  exact carry_inj (π := π) (t := s.1) hv' (by rw [carry,carry,hh])

def flashes (B : Book τ L K n m p d) {π : Reel p n m} (hπ : B.chart.Follows π)
    (c : Toss B.Mark) : Reel p n m :=
  fun l t => ((B.panel hπ).reindex B.cal.layer).stepAt (pulse B.micro c t) l

theorem turn_flashes (hπ : B.chart.Follows π) (c : Toss B.Mark) :
    turn (B.contacts.replace c π) = turn π * turn (B.flashes hπ c) := by
  refine overlay_turn _ _ _ fun t => ?_
  ext a : 1
  simp only [Perm.mul_apply]
  apply congrArg (π t.1 t.2)
  have he := congrArg Prod.snd (B.tag_flip hπ c (markPort π t a))
  let s := B.contacts.flip c (markPort π t a)
  have ht : s.1 = t := B.contacts.stamp c (markPort π t a)
  have hp : past π (markPort π t a) = a := by simp [past,markPort]
  change past π s = ((B.panel hπ).reindex B.cal.layer).stepAt (pulse B.micro c t.2)
    t.1 (past π (markPort π t a)) at he
  rw [hp,past,ht] at he
  exact (offsetPerm π t).symm_apply_eq.mp he

theorem turn_layers (hπ : B.chart.Follows π) (c : Toss B.Mark) :
    turn (B.contacts.replace c π) =
      turn π * cascade (((B.panel hπ).reindex B.cal.layer).stepAt c) := by
  rw [B.turn_flashes hπ,turn]
  exact congrArg (fun f => turn π * cascade f) (funext fun l =>
    ((B.panel hπ).reindex B.cal.layer).combine B.micro c l)

end Book
end Mott
