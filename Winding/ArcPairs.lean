module

public import Winding.ArcCharge

/-! # Both orientations of a pair on the same half-open arc -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
open Samplers
set_option synthInstance.maxSize 512

variable {S U V ι α : Type} [Fintype S] [Fintype U] [Fintype V] [Fintype ι]
  {p : ℕ} [NeZero p] {n : Occ S p} {q : Tip S p} {ok : S → Prop}
  {e : Fin p ↪ α} {g : U → S} {T : Finset α}
  {A : ι → Weighted S} {x : ι × V → U → S} {c d : ℝ} {δ : ℝ}

variable {N M t : ℕ} {E : Finset (Fin p)}
  {P : Finset (Port p N M)} {F : Perm (Port p N M)}

variable {R : Finset (Port p N M)} {f : Wiring p}

omit [NeZero p] in
theorem double_count (hl : ∀ a, (F ^ ((M+1)*(N+1))) (sectionAt (0,0) a) =
      sectionAt (0,0) (f a)) (he : ∀ z ∈ R, z.1 = (0,0)) {m : ℕ} (hm : R.card ≤ m)
    (P : Finset (Port p N M)) (E : Finset (Fin p)) (t : ℕ) :
    (∑ z ∈ R, ∑ y ∈ R, flag (slit E f z.2 y.2)) ≤
      2 * (m * (1+(returns F (R ∪ P) R:ℝ)) + ∑ z ∈ R, arcFee F P E f t m z) := by
  have one (a b : Fin p) :
      flag (slit E f a b) ≤ flag (closeTo E f t a b) + flag (closeTo E f t b a) := by
    by_cases hh : slit E f a b
    · rw [flag_one hh]
      rcases hh.cover t with hu|hu
      · rw [flag_one (show closeTo E f t a b from hu)]
        exact le_add_of_nonneg_right (flag_nonneg _)
      rw [flag_one (show closeTo E f t b a from hu)]
      exact le_add_of_nonneg_left (flag_nonneg _)
    rw [flag_zero hh]; exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  refine (sum_le_sum fun z _ => sum_le_sum fun y _ => one z.2 y.2).trans ?_
  simp only [sum_add_distrib]
  conv_lhs => arg 2; rw [sum_comm]
  rw [← two_mul]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum (forward_count hl he hm P E t)).trans ?_)
    zero_le_two
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)) le_rfl

theorem pair_charge (ho : ∀ z, ok z → number q.1 z = 1)
    (hg : Function.Injective g) (hl : ∀ a, (F ^ ((M+1)*(N+1))) (sectionAt (0,0) a) =
      sectionAt (0,0) (q.2 a)) (P : Finset (Port p N M)) (E : Finset (Fin p)) (t : ℕ) :
    let R := draw q.1 ok (sectionAt (0,0) : Fin p ↪ Port p N M) g
    (∑ a, ∑ b, unsplit E q (g a) (g b)) ≤
      2 * (Fintype.card U * (1+(returns F (R ∪ P) R:ℝ)) +
        ∑ z ∈ R, arcFee F P E q.2 t (Fintype.card U) z) +
          2 * Fintype.card U * ∑ a, flag (¬ok (g a)) := by
  intro R
  let h := fun a => (sectionAt (0,0) : Fin p ↪ Port p N M) (resident q.1 (g a))
  have hinj : Set.InjOn h (↑(univ.filter (ok ∘ g)) : Set U) := by
    intro a ha b hb he
    have he' := congrArg (place q.1) (congrArg Prod.snd he)
    change place q.1 (resident q.1 (g a)) = place q.1 (resident q.1 (g b)) at he'
    rw [place_resident (ho _ (mem_filter.mp ha).2),place_resident (ho _ (mem_filter.mp hb).2)]
      at he'
    exact hg he'
  have hr : ∀ z ∈ R, z.1 = (0,0) := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_draw.mp hz
    rfl
  refine le_trans ?_ (add_le_add (double_count hl hr (draw_size _ _ _ _) P E t) le_rfl)
  let val := fun a b => flag (slit E q.2 (resident q.1 (g a)) (resident q.1 (g b)))
  have hh : (∑ z ∈ R, ∑ y ∈ R, flag (slit E q.2 z.2 y.2)) =
      ∑ a, ∑ b, if ok (g a) ∧ ok (g b) then val a b else 0 := by
    rw [show R = (univ.filter (ok ∘ g)).image h from rfl,sum_image hinj,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : ok (g a)
    · rw [ite_eq_left (show (ok ∘ g) a from ha),sum_image hinj,sum_filter]
      simp only [ha,true_and]; rfl
    simp [Function.comp,ha]
  rw [hh]
  have hu (a b : U) : unsplit E q (g a) (g b) ≤
      (if ok (g a) ∧ ok (g b) then val a b else 0) +
        (flag (¬ok (g a)) + flag (¬ok (g b))) := by
    split
    · exact (flag_mono (fun z => z.2.2)).trans
        (le_add_of_nonneg_right (add_nonneg (flag_nonneg _) (flag_nonneg _)))
    next hh =>
      rw [zero_add]
      rcases not_and_or.mp hh with hu|hu
      · rw [flag_one hu]; exact (flag_unit _).2.trans (le_add_of_nonneg_right (flag_nonneg _))
      rw [flag_one hu]; exact (flag_unit _).2.trans (le_add_of_nonneg_left (flag_nonneg _))
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hu a b).trans_eq ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring

end Mott.Wind
