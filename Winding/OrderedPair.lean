module

public import Winding.SiteKernel

/-! # The two hops across a single bond, ordered and with all other sites at rest -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}

variable {f g : S → S} {π : Perm S}

theorem K_jump (hd : ∀ x, B x x = 0) (hg : Inside R g)
    (hv : v ∈ R) (hn : f v ≠ g v) (he : ∀ s, s ≠ v → f s = g s) (h t : ℝ) :
    K R h t B f g = Real.exp (-t*onsite R h f) * (t*B (f v) (g v)) := by
  rw [K,of_apply,ite_eq_left hg,prod_eq_single v]
  · simp [leg,hn]
  · intro s _ hs
    simp [leg,he s hs,hd]
  exact fun hv' => (hv' hv).elim

theorem K_first (hp : Inside R π) (hx : x ∈ R) (hy : y ∈ R) (hn : x ≠ y)
    (hd : ∀ x, B x x = 0) (h t : ℝ) :
    K R h t B π (spike π x y) = t * B x y := by
  have he : spike π x y (π.symm x) = y := by simp [spike]
  rw [K_jump (f := π) hd (inside_spike hp hx hy) (hp.back hx)
      (by rwa [he,apply_symm_apply]) (fun s hs => ?_),onsite_perm,mul_zero,Real.exp_zero,
    one_mul,he,apply_symm_apply]
  exact (ite_eq_right (show π s ≠ x from fun h => hs (π.eq_symm_apply.mpr h))).symm

theorem K_second (hp : Inside R π) (hx : x ∈ R) (hy : y ∈ R) (hn : x ≠ y)
    (hd : ∀ x, B x x = 0) (h t : ℝ) :
    K R h t B (spike π x y) (swap x y * π : Perm S) = Real.exp (-t) * (t * B y x) := by
  have he : spike π x y (π.symm y) = y := by simp [spike,hn.symm]
  have hf : (swap x y * π : Perm S) (π.symm y) = x := by simp
  have hg : Inside R (swap x y * π : Perm S) := (inside_swap hx hy).comp hp
  rw [K_jump (f := spike π x y) hd hg (hp.back hy) (by rw [he,hf]; exact hn.symm) (fun s hs => ?_),
    onsite_spike π hx hy hn,mul_one,he,hf]
  have hy' : π s ≠ y := fun h => hs (π.eq_symm_apply.mpr h)
  by_cases hx' : π s = x
  · simp [spike,hx']
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne hx' hy',spike,ite_eq_right hx']

end Mott.Wind.Exchange
