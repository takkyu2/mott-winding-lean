module

public import Mott.Flux

/-! # If a coordinate level is missed, the real tilt is an exact gradient -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}
  {B : Matrix S S ℝ} {h t w : ℝ} {z : Film S K n m} {G : Vicinity S}


theorem weight_gradient {D : Matrix S S ℝ} (φ : S → ℝ) (u : Draw S K)
    (he : ∀ x k, leg D t x ((u x).2 k) =
      leg B t x ((u x).2 k) * Real.exp (φ ((u x).2 k) - φ x)) :
    drawWeight D h t u = drawWeight B h t u * Real.exp (flux φ u) := by
  unfold drawWeight flux
  rw [Real.exp_sum,← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [rowWeight,rowWeight,Real.exp_sum,mul_assoc,← prod_mul_distrib]
  exact congrArg (_ * ·) (prod_congr rfl fun k _ => he x k)

theorem closed_gradient {D : Matrix S S ℝ} (φ : S → ℝ) (z : Film S K n m)
    (he : ∀ j i x k, leg D t x ((z j i x).2 k) =
      leg B t x ((z j i x).2 k) * Real.exp (φ ((z j i x).2 k) - φ x)) :
    closedW D h t z = closedW B h t z := by
  by_cases hz : Closed z
  · rw [closedW_eq hz,closedW_eq hz]
    unfold localWeight
    simp only [weight_gradient φ _ (he _ _),prod_mul_distrib,← Real.exp_sum,
      film_flux hz.1,hz.2,sub_self,Real.exp_zero,mul_one]
  have hn (A : Matrix S S ℝ) : closedW A h t z = 0 := by
    by_contra h'; exact hz (closed_of_ne h')
  rw [hn,hn]

variable {L : ℕ} {x y : Site L} {k : Fin L} {i : Axis}

def liftFrom (k x : Fin L) : ℤ := x.val + if x.val < k.val then (L:ℤ) else 0

theorem liftFrom_next {x k : Fin L} (h : finRotate L x ≠ k) :
    liftFrom k (finRotate L x) - liftFrom k x = 1 := by
  have he := rotate_lift x
  have hh : (finRotate L x).val ≠ k.val := fun hv => h (Fin.ext hv)
  unfold liftFrom
  split at he <;> split_ifs <;> omega

theorem liftFrom_step (e : Edge L) (hx : src e i ≠ k) (hy : dst e i ≠ k) :
    liftFrom k (dst e i) - liftFrom k (src e i) = step e i := by
  obtain ⟨x,j,u⟩ := e
  by_cases hi : j = i
  · subst j
    cases u
    · simp only [src,dst,ahead,step,Bool.false_eq_true,ite_true,ite_false,
        Function.update_self] at hx hy ⊢
      have := liftFrom_next hx; omega
    · simp only [src,dst,ahead,step,ite_true,Function.update_self] at hx hy ⊢
      exact liftFrom_next hy
  cases u <;> simp [src,dst,step,ahead,hi,Ne.symm hi]

def gauge (i : Axis) (a : ℝ) (k : Fin L) (x : Site L) := a * liftFrom k (x i)

theorem leg_gradient (r a t : ℝ) (hx : x i ≠ k) (hy : y i ≠ k) :
    leg (tiltedRates L r i a) t x y =
      leg (cubicRates L r) t x y * Real.exp (gauge i a k y - gauge i a k x) := by
  have hu : tiltedRates L r i a x y =
      cubicRates L r x y * Real.exp (gauge i a k y - gauge i a k x) := by
    simp only [tiltedRates,cubicRates,traffic,Matrix.sum_apply,single_apply,sum_mul]
    refine sum_congr rfl fun e _ => ?_
    split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      rw [← liftFrom_step e hx hy,gauge,gauge,Int.cast_sub,mul_sub]
    · rw [zero_mul]
  rw [leg,leg,hu]
  by_cases he : x = y
  · subst y; simp
  rw [ite_eq_right he,zero_add,zero_add,mul_assoc]

variable [NeZero K]

theorem missing_level (z : Film (Site L) K n m) (i : Axis) (hz : (support z).card < L) :
    ∃ k : Fin L, ∀ c ∈ support z, c.2 i ≠ k := by
  let A := (support z).image (fun c => c.2 i)
  have hh : ¬ univ ⊆ A := by
    intro h
    have he : (univ : Finset (Fin L)).card ≤ (support z).card := (card_le_card h).trans card_image_le
    rw [card_univ,Fintype.card_fin] at he
    exact (not_le.mpr hz) he
  obtain ⟨k,_,hk⟩ := not_subset.mp hh
  exact ⟨k,fun c hc e => hk (mem_image.mpr ⟨c,hc,e⟩)⟩

theorem tilt_small (hL : 2 ≤ L) (r h t a : ℝ) (z : Film (Site L) K n m) (i : Axis)
    (hz : (support z).card < L) :
    closedW (tiltedRates L r i a) h t z = closedW (cubicRates L r) h t z := by
  obtain ⟨k,hk⟩ := missing_level z i hz
  refine closed_gradient (gauge i a k) z ?_
  intro j l x u
  by_cases he : (z j l x).2 u = x
  · rw [he,leg,leg,tiltedRates,cubicRates]
    rw [traffic_diag hL,traffic_diag hL,sub_self,Real.exp_zero,mul_one]
  obtain ⟨h1,h2⟩ := hop_active he
  exact leg_gradient r a t (hk _ h1) (hk _ h2)

end Mott
