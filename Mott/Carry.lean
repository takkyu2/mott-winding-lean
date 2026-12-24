module

public import Mott.Launch

/-! # Propagation along a physical permutation without crossing the seam -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]


theorem serial_bound {t u : Stamp n m} (h : serial t < serial u) :
    t ≠ terminal n m := fun e => not_lt.mpr (Trip.serial_last u) (e ▸ h)

theorem interval_induction {A : Stamp n m → Prop} {t u : Stamp n m}
    (htu : serial t ≤ serial u) (h₀ : A t)
    (hs : ∀ v, serial t ≤ serial v → serial v < serial u →
      A v → A (tick n m v)) : A u := by
  suffices ∀ v, serial t ≤ serial v → serial v ≤ serial u → A v from this u htu le_rfl
  refine tick_induction (fun he _ => ?_) ?_
  · have h : (0,0) = t := serial_injective (le_antisymm (by rw [serial_zero]; omega) he)
    rw [h]; exact h₀
  intro v hv ih h₁ h₂
  rw [serial_tick hv] at h₁ h₂
  by_cases h : serial t ≤ serial v
  · exact hs v h (by omega) (ih h (by omega))
  rw [show tick n m v = t from serial_injective (by rw [serial_tick hv]; omega)]
  exact h₀

def carry (π : Reel p n m) (s : Port p n m) (t : Stamp n m) :=
  markPort π t (past π s)

variable {π : Reel p n m} {t u : Stamp n m} {s v : Port p n m}

@[simp] theorem carry_time (π : Reel p n m) (s : Port p n m) (t) : (carry π s t).1 = t := rfl

@[simp] theorem carry_start (π : Reel p n m) (s : Port p n m) : carry π s s.1 = s := by
  rw [carry,markPort,past,apply_symm_apply]

theorem carry_step (π : Reel p n m) (s : Port p n m) (ht : t ≠ terminal n m) :
    carry π s (tick n m t) = dial π (carry π s t) := by
  rw [carry,carry,mark_step,ite_eq_right ht,Perm.one_apply]

theorem carry_mark (π : Reel p n m) (t u : Stamp n m) (a : Fin p) :
    carry π (markPort π t a) u = markPort π u a := by simp [carry,markPort,past]

theorem carry_inj (h : s.1 = v.1) (he : carry π s t = carry π v t) : s = v := by
  have hh : past π s = past π v := (offsetPerm π t).injective (congrArg Prod.snd he)
  rw [← carry_start π s,← carry_start π v,carry,carry,h,hh]

namespace Book
variable (B : Book τ L K n m p d) [NeZero p] {i : B.Mark}

theorem between (hπ : B.chart.Follows π) (hi : B.Input i s)
    (ht : (B.path i).inside t) : B.chart.site (carry π s t) = (B.path i).y := by
  obtain ⟨ha,hx⟩ := B.input_iff.mp hi
  have h₀ := serial_bound (B.later i)
  refine interval_induction (u := t) (A := fun v => B.chart.site (carry π s v) = (B.path i).y)
    (t := tick n m (B.path i).a)
    (by rw [serial_tick h₀]; exact ht.1) ?_ ?_
  · rw [carry_step π s h₀,hπ,← ha,carry_start]
    exact B.launch_dest i ha hx
  intro v h₁ h₂ ih
  rw [serial_tick h₀] at h₁
  have h₃ := lt_of_lt_of_le h₂ ht.2
  have hv : B.Covers i v.1 (B.path i).y :=
    B.covers_of_serial i (Nat.le_of_succ_le h₁) h₃.le (.inr rfl)
  have he := (B.column ih hv).2
  rw [carry_step π s (serial_bound h₂),hπ,he,carry_time,Trip.sendTo]
  have hh : v ≠ (B.path i).a := fun e => Nat.ne_of_gt h₁ (congrArg serial e)
  have hg : v ≠ (B.path i).b := fun e => h₃.ne (congrArg serial e)
  simp [hh,hg]

theorem unique_inside (hi : (B.path i).inside t) (hx : s.1 = t)
    (hy : B.chart.site s = (B.path i).y) (j : B.Mark) : ¬ B.Input j s := by
  intro h
  have hc := B.input_cell h
  rw [hx,hy] at hc
  have he := B.exclusive (B.covers_of_serial i hi.1.le hi.2 (.inr rfl)) hc
  subst j
  exact hi.1.ne (congrArg serial ((B.input_iff.mp h).1.symm.trans hx))

end Book
end Mott
