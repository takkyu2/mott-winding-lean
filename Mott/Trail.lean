module

public import Mott.Venue

/-! # Finding well separated points of a nearest-neighbor route -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

variable {A : Point → Prop}

variable {G : ℕ → Point → Prop} {Q : Point → Prop} {w : Point}


inductive Trail (A : Point → Prop) (x : Point) : Point → Prop
  | start : Trail A x x
  | step {u v : Point} (h : Trail A x u) (ha : A u) (hv : Near 1 u v) : Trail A x v

theorem Trail.before (h : Trail A x y) (hn : x ≠ y) :
    ∃ z, Near 1 y z ∧ A z := by
  cases h with
  | start => exact (hn rfl).elim
  | step _ ha hv => exact ⟨_,hv.symm,ha⟩

theorem Trail.cross (h : Trail A x y) (hx : Q x) (hy : ¬Q y) :
    ∃ u v, Trail A x u ∧ Trail A x v ∧ Q u ∧ ¬Q v ∧ Near 1 u v := by
  induction h with
  | start => exact (hy hx).elim
  | @step u v h ha hv ih =>
    by_cases hu : Q u
    · exact ⟨u,v,h,h.step ha hv,hu,hy,hv⟩
    exact ih hu

def Shell (x : Point) (r : ℕ) (z : Point) := Near (r+1) x z ∧ ¬Near r x z

theorem Trail.out (h : Trail A x y) (hy : ¬Near R x y) :
    ∃ w, Trail A x w ∧ Shell x R w := by
  obtain ⟨u,v,_,hv,hq,hn,he⟩ := h.cross (Q := Near R x) (Near.refl _ _) hy
  exact ⟨v,hv,hq.trans he,hn⟩

theorem Trail.into (h : Trail A x y) (hx : ¬Near R x y) :
    ∃ w, Trail A x w ∧ Shell y R w := by
  obtain ⟨u,v,hu,_,hq,hn,he⟩ := h.cross (Q := fun z => ¬Near R y z)
    (fun he => hx he.symm) (not_not.mpr (Near.refl _ _))
  exact ⟨u,hu,(not_not.mp hn).trans he.symm,hq⟩

theorem same_block (hh : 0 < H) (he : parent H x = parent H y) : Near H x y := by
  intro i
  have ht := parent_cell hh x i
  rw [he] at ht
  have := parent_cell hh y i
  omega

theorem Shell.gap {i' j' : ℕ} (hx : Shell o (R*i') x) (hy : Shell o (R*j') y)
    (hij : i' ≠ j') (hb : B < R) : ¬Near B x y := by
  intro hn
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · have ht := Nat.mul_le_mul_left R h
    rw [Nat.mul_succ] at ht
    exact hy.2 ((hx.1.trans hn).mono (by omega))
  have ht := Nat.mul_le_mul_left R h
  rw [Nat.mul_succ] at ht
  exact hx.2 ((hy.1.trans hn.symm).mono (by omega))

theorem Shell.separate {i' j' : ℕ} (hx : Shell o (R*i') x) (hy : Shell o (R*j') y)
    (hij : i' ≠ j') (hb : a+B+a < R)
    (hz : Near a x z) (hw : Near a y w) : ¬Near B z w := by
  intro he
  exact hx.gap hy hij hb ((hz.trans he).trans hw.symm)

end BoxGrid
end Mott
