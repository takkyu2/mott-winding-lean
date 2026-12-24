module

public import Winding.DipoleShort

/-! # The dipole energy is the split resistance, including a reference at the source -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Dipole
set_option synthInstance.maxSize 512

open Probe Level Detect Mobile
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (P : Switches ι α) {x y z p : α} {U T : Finset α} {a c : Toss ι}
  {C v w d : ℝ}

def load (x y z : α) : ℝ := flag (x = z) - flag (y = z)

omit [Fintype α] in
theorem charge (x y : α) (T : Finset α) :
    netCharge (load x y) T = flag (x ∈ T) - flag (y ∈ T) := by
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;>
    simp [netCharge,load,flag,sum_sub_distrib,hx,hy]

omit [Fintype α] in
theorem center (hx : x ∈ T) (hy : y ∈ T) (p : α) :
    centered T p (load x y) = load x y := by
  have he : ∑ z ∈ T, load x y z = 0 := by
    change netCharge (load x y) T = _
    rw [charge,flag_one hx,flag_one hy,sub_self]
  funext z
  simp only [centered,he,ite_self,sub_zero]

omit [Fintype α] in
theorem eval (hx : x ∈ T) (hy : y ∈ T) (f : α → ℝ) :
    ∑ z ∈ T, load x y z * f z = f x - f y := by
  simp only [load,flag,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq,
    ite_eq_left hx,ite_eq_left hy]

theorem ohms (hb : P.Built) (ht : loop (P.run c) p = T) (x y : α) :
    Probe.resistance P T p x y = powerAt P (load x y) p T := by
  rw [Probe.resistance,div_eq_iff (chance_pos P ht).ne',mul_comm,← split_norm P _ hb ht]
  exact congrArg (twins P T p) (funext fun U => by rw [Shell.cut_sq,charge])

def raw (T : Finset α) (p x y : α) := Mobile.voltage P (load x y) T p

def clipped (T : Finset α) (p x y z : α) :=
  let u := raw P T p x y
  pinch (u x) (u y-1) (u z)

theorem source (hb : P.Built) (ht : loop (P.run c) p = T)
    (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y) :
    Probe.resistance P T p x y = raw P T p x y x - raw P T p x y y + 1 := by
  have hh := power_formula P (load x y) hb ht
  rw [center hx hy,eval hx hy] at hh
  have h₂ : ∑ z ∈ T, load x y z ^ 2 = 2 := by
    simp only [sq]
    rw [eval hx hy]
    norm_num [load,flag,hn,hn.symm]
  rw [h₂] at hh
  rw [ohms P hb ht,raw]
  linarith only [hh]

theorem compare (hb : P.Built) (ht : loop (P.run c) p = T)
    (hx : x ∈ T) (hy : y ∈ T) :
    Probe.resistance P T p x y ≤ 3 + |clipped P T p x y x - clipped P T p x y y| := by
  by_cases hn : x = y
  · subst y
    rw [Shell.resistance_self]; positivity
  rw [source P hb ht hx hy hn]
  let u := raw P T p x y
  unfold clipped
  change u x-u y+1 ≤ _
  refine le_trans ?_ (add_le_add (le_refl 3) (le_abs_self _))
  have hx' := (pinch_range (u x) (u y-1) (u x)).1
  have hy' := (pinch_range (u x) (u y-1) (u y)).2
  linarith only [hx',hy']

end Mott.Wind.Dipole
