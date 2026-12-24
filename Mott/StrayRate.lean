module

public import Mott.OffLayer

/-! # Total exponentially marked activity of exceptional objects at a finite window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}


namespace Thin
variable (H : Thin L r w h)

def cost (r w h : ℝ) (z : Film (Site L) K n m) :=
  localRate r w h z * Real.exp (support z).card

def omitted (m n d b : ℕ) (r w : ℝ) :=
  ((m+1:ℕ):ℝ) * residual m d r + (b * (7:ℝ) * intensity m r +
    12 * ((m+1:ℕ):ℝ) * (w*r)^2 * Real.exp 2 / ((n+1:ℕ):ℝ))

include H

theorem cost_nonneg (z : Film (Site L) K n m) : 0 ≤ cost r w h z :=
  mul_nonneg (H.nonneg z) (Real.exp_pos _).le

theorem cost_ge (z : Film (Site L) K n m) : localRate r w h z ≤ cost r w h z :=
  le_mul_of_one_le_right (H.nonneg z) (Real.one_le_exp_iff.mpr (by positivity))

theorem blink_cost (hk : 2 ≤ K) (e : Edge L) (t : Stamp n m) :
    cost r w h (blinkFilm hk e t) = (w / ((n+1:ℕ):ℝ) * r)^2 * Real.exp 2 := by
  have hp := Trip.blink_valid H.large e t
  have hf := Trip.film_fits hp hk
  have hs : (support (blinkFilm hk e t)).card = 2 := by
    rw [blinkFilm,hf.support_eq hp,Trip.area_size hp]
    simp [Trip.blink]
  rw [cost,hs,localRate,blinkFilm,hf.cubic_price hp H.large (e := e) rfl rfl]
  simp [Trip.price,Trip.duration,Trip.blink]

theorem blinks_bound (hk : 2 ≤ K) (X : Finset (Site L)) :
    ∑ z ∈ blinks hk n m X, cost r w h z ≤
      X.card * (12 * ((m+1:ℕ):ℝ) * (w*r)^2 * Real.exp 2 / ((n+1:ℕ):ℝ)) := by
  let T := touches X ×ˢ (univ : Finset (Stamp n m))
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  calc
    _ ≤ ∑ p ∈ T, ∑ z ∈ {blinkFilm hk p.1 p.2}, cost r w h z := by
      apply sum_cover H.cost_nonneg T
      intro z hz _
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact ⟨p,hp,mem_singleton_self _⟩
    _ = (T.card:ℝ) * ((w / ((n+1:ℕ):ℝ) * r)^2 * Real.exp 2) := by
      simp only [sum_singleton,H.blink_cost hk,sum_const,nsmul_eq_mul]
    _ ≤ (X.card * (12:ℝ) * (((m+1:ℕ):ℝ) * ((n+1:ℕ):ℝ))) *
        ((w / ((n+1:ℕ):ℝ) * r)^2 * Real.exp 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have ht : (T.card:ℝ) = (touches X).card * (((m+1:ℕ):ℝ) * ((n+1:ℕ):ℝ)) := by
        simp [T,Stamp]
      rw [ht]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast touches_card X) (by positivity)
    _ = _ := by field_simp

theorem cost_cover (T : Finset (Film (Site L) K n m))
    (A : Finset (Cell (Site L) m)) (P : Film (Site L) K n m → Prop) [DecidablePred P]
    (ht : ∀ z ∈ T, cost r w h z ≠ 0 →
      z ∈ (particles L K n m).objects univ ∧ (∃ c ∈ A, c ∈ support z) ∧ P z)
    {c : ℝ} (hc : ∀ x ∈ A,
      ∑ z ∈ (particles L K n m).hits univ x with P z, cost r w h z ≤ c) :
    ∑ z ∈ T, cost r w h z ≤ A.card * c := by
  calc
    _ ≤ ∑ x ∈ A, ∑ z ∈ (particles L K n m).hits univ x with P z, cost r w h z := by
      apply sum_cover H.cost_nonneg
      intro z hz hn
      obtain ⟨ho,⟨x,hx,he⟩,hp⟩ := ht z hz hn
      exact ⟨x,hx,mem_filter.mpr ⟨(Catalogue.mem_hits _).mpr ⟨ho,he⟩,hp⟩⟩
    _ ≤ ∑ _x ∈ A, c := sum_le_sum hc
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem strays_bound (hk : 2 ≤ K) (X : Finset (Site L)) (hd : d ≤ m+1)
    {J : Finset (Fin (m+1))} (hJ : 0 ∉ J) :
    ∑ z ∈ strays hk n d J X, cost r w h z ≤
      X.card * omitted m n d (Jᶜ).card r w := by
  let T := strays hk n d J X
  let E := T.filter (rare d)
  let R := T.filter (fun z => ¬rare d z)
  let A := Jᶜ ×ˢ (cubicGraph L).near X
  let F := R.filter (fun z => ∃ c ∈ A, c ∈ support z)
  have he : ∑ z ∈ E, cost r w h z ≤ (X.card:ℝ) * (((m+1:ℕ):ℝ) * residual m d r) := by
    have ht := H.cost_cover E ((univ : Finset (Fin (m+1))) ×ˢ X) (rare d) (by
      intro z hz _
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨ho,⟨x,hx,j,hj⟩,_⟩ := mem_filter.mp hz
      exact ⟨ho,⟨(j,x),mem_product.mpr ⟨mem_univ _,hx⟩,hj⟩,he⟩)
      (fun x _ => H.exceptional univ x d)
    refine ht.trans_eq ?_
    rw [card_product,card_univ,Fintype.card_fin,Nat.cast_mul]; ring
  have hf : ∑ z ∈ F, cost r w h z ≤ (X.card:ℝ) * ((Jᶜ).card * (7:ℝ) * intensity m r) := by
    have ht := H.cost_cover F A (fun _ => True) (by
      intro z hz _
      obtain ⟨hz,hc⟩ := mem_filter.mp hz
      exact ⟨(mem_filter.mp (mem_filter.mp hz).1).1,hc,trivial⟩)
      (c := intensity m r) (fun x _ => by
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun z _ _ => H.cost_nonneg z)).trans (H.dilute _ _))
    have hn : 0 ≤ intensity m r := by unfold intensity; positivity
    refine ht.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn
    have hc : A.card ≤ (Jᶜ).card * (X.card * 7) :=
      (card_product _ _).le.trans (Nat.mul_le_mul_left _ ((cubicGraph L).near_card cubicGraph_card X))
    have hh : (A.card:ℝ) ≤ ((Jᶜ).card:ℝ) * (X.card * (7:ℝ)) := by exact_mod_cast hc
    exact hh.trans_eq (by ring)
  have hr : ∑ z ∈ R, cost r w h z ≤ ∑ z ∈ F, cost r w h z +
      ∑ z ∈ blinks hk n m X, cost r w h z := by
    apply union_bound_fin H.cost_nonneg
    intro z hz hn
    obtain ⟨hs,he⟩ := mem_filter.mp hz
    rcases stray_cover hk H.large hd hJ hs (left_ne_zero_of_mul hn) with h|h|h
    · exact (he h.2).elim
    · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
    · exact Or.inr h
  rw [← sum_filter_add_sum_filter_not T (rare d),omitted,mul_add,mul_add]
  exact add_le_add he (hr.trans (add_le_add hf (H.blinks_bound hk X)))

end Thin
end Mott
