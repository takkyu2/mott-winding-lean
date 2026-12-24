module

public import Winding.Circuit

/-! # A primitive on one cycle and its jump on either daughter -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {B : Finset α} {q d : α → ℝ}

def interval (f : Perm α) (e u z : α) :=
  if u = e then (0:ℝ) else flag (Arc f {u,e} u (f.symm z))

theorem interval_step (hs : f.SameCycle u e) (z : α) :
    interval f e u (f z) = interval f e u z +
      (if z = u then (1:ℝ) else 0) - (if z = e then (1:ℝ) else 0) := by
  by_cases hn : u = e
  · subst u; simp [interval]
  have ha := next_arrival f (mem_insert_self u {e})
  rw [same_pin hs hn] at ha
  simp only [interval,ite_eq_right hn,symm_apply_apply]
  by_cases hu : z = u
  · subst z
    have hx : ¬Arc f {u,e} u (f.symm u) :=
      fun h => hn (Arrival.unique ⟨by simp,h⟩ ha)
    rw [flag_one (Arc.start (by simp)),flag_zero hx,ite_eq_left rfl,ite_eq_right hn]
    ring
  by_cases he : z = e
  · subst z
    have hx : ¬Arc f {u,e} u e := fun h => hn (h.stop (by simp))
    rw [flag_zero hx,flag_one ha.2,ite_eq_right hu,ite_eq_left rfl]
    ring
  have hm : z ∉ ({u,e} : Finset α) := by simp [hu,he]
  have hi : Arc f {u,e} u z ↔ Arc f {u,e} u (f.symm z) := by
    constructor
    · intro h
      exact Arc.back (by simpa) (by simpa using hm)
    intro h
    simpa using h.pass (by simpa using hm)
  rw [ite_eq_right hu,ite_eq_right he,add_zero,sub_zero,hi]

def primitive (f : Perm α) (B : Finset α) (e : α) (q : α → ℝ) (z : α) :=
  ∑ u ∈ B, q u * interval f e u z

theorem primitive_step (hb : loop f e = B) (hq : ∑ u ∈ B, q u = 0)
    (hz : z ∈ B) :
    primitive f B e q (f z) = primitive f B e q z + q z := by
  have hi (u : α) (hu : u ∈ B) : q u * interval f e u (f z) =
      q u * interval f e u z + (if z = u then q u else 0) -
      q u * (if z = e then (1:ℝ) else 0) := by
    rw [← hb] at hu
    rw [interval_step (mem_loop.mp hu).symm, mul_sub,mul_add,mul_ite,mul_one,mul_zero]
  rw [primitive,primitive,sum_congr rfl hi,sum_sub_distrib,sum_add_distrib,← sum_mul,hq,
    zero_mul,sub_zero,sum_ite_eq,ite_eq_left hz]

theorem primitive_jump (hf : FlipAt f g x y) (hn : ¬g.SameCycle x y)
    (v : α → ℝ) (h : ∀ z ∈ loop g x, v (f z) = v z + q z) :
    v (f x) - v (f y) = ∑ z ∈ loop g x, q z := by
  have hh (z : α) (hz : z ∈ loop g x) :
      q z = (v (g z) - v z) + (if x = z then v (f x) - v (f y) else 0) := by
    have hd := h z hz
    have hy : z ≠ y := by rintro rfl; exact hn (mem_loop.mp hz)
    by_cases hx : x = z
    · subst z; rw [hf.first,ite_eq_left rfl]; linarith
    rw [hf.other z (Ne.symm hx) hy,ite_eq_right hx]; linarith
  rw [sum_congr rfl hh,sum_add_distrib,sum_sub_distrib,loop_sum (listed _ _) v,
    sub_self,zero_add,sum_ite_eq,ite_eq_left (own _ _)]

/-- Remove the total displacement at the root only. -/
def centered (B : Finset α) (e : α) (d : α → ℝ) (z : α) :=
  d z - if e = z then ∑ u ∈ B, d u else 0

omit [Fintype α] in
theorem centered_sum (he : e ∈ B) (d : α → ℝ) : ∑ u ∈ B, centered B e d u = 0 := by
  simp only [centered, sum_sub_distrib, sum_ite_eq,ite_eq_left he,sub_self]

omit [Fintype α] in
theorem centered_off (hn : e ∉ B) (A : Finset α) (d : α → ℝ) :
    ∑ u ∈ B, centered A e d u = ∑ u ∈ B, d u := by
  exact sum_congr rfl fun u hu => by
    rw [centered,ite_eq_right (show e ≠ u from fun h => hn (h ▸ hu)),sub_zero]

end Mott.Wind
