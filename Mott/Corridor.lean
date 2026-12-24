module

public import Mott.Geodesic
public import Mott.Visitors

/-! # A corridor free of deleted particles throughout an observed stretch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

namespace Chime
variable {P : PM (Chime L)} {a b d j r : ℕ} {u v w : List (Ringing L)}
  {X : Fin k → Site L}

variable {I : Site L → Prop} {f : Site L → ℝ} {δ : ℝ} {x y z : Site L}
  {s t : List (Ringing L)}


theorem actual_route (w : List (Ringing L)) (x : Site L) :
    ∃ i, Travels (w.map Prod.fst) x (ride w x) i := by
  induction w generalizing x with
  | nil => exact ⟨0,.nil x⟩
  | cons a w ih =>
    obtain ⟨i,hi⟩ := ih (ringAct a x)
    exact ⟨_,.step a.2 hi⟩

theorem slow_ride (h : Slow (w.map Prod.fst) n) (x : Site L) : separation x (ride w x) ≤ n := by
  obtain ⟨i,hi⟩ := actual_route w x
  exact hi.distance.trans (h _ _ _ hi)

theorem slow_owner (h : Slow (w.map Prod.fst) n) (x : Site L) :
    separation x (owner w x) ≤ n := by
  simpa only [ride_owner,sep_symm (owner w x) x] using slow_ride h (owner w x)

theorem plane_clear {A : Finset (Site L)} {root : Site L} {i : Axis}
    (hw : Slow ((u++v++w).map Prod.fst) n) (hv : Slow (v.map Prod.fst) r)
    (hi : ∀ y, separation root y ≤ 8*n → y ∉ A → I y)
    (hs : separation root x ≤ n)
    (hfar : ∀ y ∈ A, r < ringSep (ride u x i) (ride u y i))
    (he : z i = ride u x i) (hz : separation z (ride u x) ≤ 3*n) :
    Clear I u v z := by
  intro l p h
  have hu := slow_ride (slow_left (u := u) (v := v++w) hw (List.append_assoc _ _ _)) x
  have ht := slow_owner (slow_left (u := u++l) (v := p++w) hw (by rw [h]; simp)) z
  refine hi _ ?_ ?_
  · have h₁ := sep_triangle root x (ride u x)
    have h₂ := sep_triangle root (ride u x) z
    rw [sep_symm (ride u x) z] at h₂
    have h₃ := sep_triangle root z (owner (u++l) z)
    omega
  intro hd
  have h₁ := hfar _ hd
  rw [owner_append,ride_owner,← he] at h₁
  exact h₁.not_ge ((ring_le _ _ _).trans (slow_owner (slow_left hv h) _))

theorem corner (x y : Site L) :
    ∃ z : Site L, z 1 = x 1 ∧ z 0 = y 0 ∧
      separation z x ≤ separation x y ∧ separation z y ≤ separation x y := by
  let z := Function.update x (0:Axis) (y 0)
  have h₀ : z 0 = y 0 := Function.update_self _ _ _
  have h₁ : ∀ j : Axis, j ≠ 0 → z j = x j := fun j hj => Function.update_of_ne hj _ _
  refine ⟨z,h₁ _ (by decide),h₀,?_,?_⟩
  · have h := sep_change x x z 0 h₁
    rw [sep_self,ring_zero,h₀,Circle.dist_symm (y 0)] at h
    simpa only [zero_add,add_zero] using h.trans_le (by simpa using ring_le x y 0)
  have h := sep_change x y z 0 h₁
  rw [h₀,ring_zero] at h; omega

variable [NeZero L]

theorem plane_difference {i : Axis} (hδ : 0 ≤ δ) (hv : Inspected a (v.map Prod.fst))
    (hb : Bound (u++v++w) I f δ) (h₁ : z i = ride u x i) (hz : separation z (ride u x) ≤ 3*n)
    (h₂ : ∀ y, y i = ride u x i → separation y (ride u x) ≤ 3*n → Clear I u v y) :
    |f (owner u z) - f x| ≤ 3*n*((2*(256*a:ℕ)+1:ℝ)*δ) := by
  have hh := line_bound (f := fun p => f (owner u p))
    (show (0:ℝ) ≤ (2*(256*a:ℕ)+1)*δ by positivity) h₁ (fun e hs ht hx hy =>
      seen_edge hδ hv.1 hb e (hv.2 e) (h₂ _ hs (hx.trans hz)) (h₂ _ ht (hy.trans hz)))
  rw [owner_ride] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by positivity))

theorem corridor {A : Finset (Site L)} (hδ : 0 ≤ δ) (hr : 256*a ≤ r)
    (hw : Slow ((u++v++w).map Prod.fst) n) (hv : Inspected a (v.map Prod.fst))
    (hi : ∀ y, separation x y ≤ 8*n → y ∉ A → I y) (hb : Bound (u++v++w) I f δ)
    (hs : separation x y ≤ n)
    (h₁ : ∀ q ∈ A, ∀ i, r < ringSep (ride u x i) (ride u q i))
    (h₂ : ∀ q ∈ A, ∀ i, r < ringSep (ride u y i) (ride u q i)) :
    |f x - f y| ≤ 6*n*((2*(256*a:ℕ)+1:ℝ)*δ) := by
  have hu := slow_left (u := u) (v := v++w) hw (List.append_assoc _ _ _)
  have hh : separation (ride u x) (ride u y) ≤ 3*n := by
    have hx := slow_ride hu x
    have hy := slow_ride hu y
    rw [sep_symm] at hx
    have := sep_triangle (ride u x) x y
    have := sep_triangle (ride u x) y (ride u y)
    omega
  obtain ⟨z,ha,hb',hc,hd⟩ := corner (ride u x) (ride u y)
  have h₃ := plane_difference hδ hv hb ha (hc.trans hh)
    (fun _ => plane_clear hw hv.1 hi (sep_self x |>.le.trans (Nat.zero_le _))
      (fun q h => hr.trans_lt (h₁ q h _)))
  have h₄ := plane_difference hδ hv hb hb' (hd.trans hh)
    (fun _ => plane_clear hw hv.1 hi hs (fun q h => hr.trans_lt (h₂ q h _)))
  rw [abs_sub_comm] at h₃
  refine (abs_sub_le (f x) (f (owner u z)) (f y)).trans ((add_le_add h₃ h₄).trans_eq ?_)
  ring

end Chime
end Mott
