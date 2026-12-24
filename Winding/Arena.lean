module

public import Winding.Scale

/-! # Enumerating geographically separated binary witnesses -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}


def nearbySets (R : ℕ) (F : Point → Finset (Finset Point)) (X : Point) :=
  (ball R X).biUnion F

def arena (b : ℕ) : ℕ → Point → Finset (Finset Point)
  | 0, X => {{X}}
  | k+1, X =>
    let W := nearbySets (reach b (k+1)) (arena b k) X
    ((W ×ˢ W).image fun p => p.1 ∪ p.2).filter fun T =>
      T.card = 2^(k+1) ∧ Spread b (k+1) 1 T

def trouble (b : ℕ) (A : Point → Prop) (k : ℕ) (X : Point) :=
  ∃ U ∈ arena b k X, ∀ x ∈ U, ¬A x

@[simp] theorem trouble_zero : trouble b A 0 X ↔ ¬A X := by simp [trouble,arena]

theorem arena_spec (hu : U ∈ arena b k X) : U.card = 2^k ∧ Spread b k 1 U := by
  cases k with
  | zero =>
    simp only [arena,mem_singleton] at hu
    rw [hu]
    exact ⟨card_singleton _,spread_one _ _ _⟩
  | succ k =>
    rw [arena] at hu
    exact (mem_filter.mp hu).2

theorem arena_succ (hY : Near (reach b (k+1)) X Y) (hZ : Near (reach b (k+1)) X Z)
    (hu : U ∈ arena b k Y) (hv : V ∈ arena b k Z) (he : (U ∪ V).card = 2^(k+1))
    (hs : Spread b (k+1) 1 (U ∪ V)) : U ∪ V ∈ arena b (k+1) X := by
  rw [arena]
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(U,V),mem_product.mpr
    ⟨mem_biUnion.mpr ⟨_,mem_ball.mpr hY,hu⟩,mem_biUnion.mpr ⟨_,mem_ball.mpr hZ,hv⟩⟩,rfl⟩,he,hs⟩

theorem arena_range (hb : 2 ≤ b) (hu : U ∈ arena b k X) (hx : x ∈ U) :
    Near (2*reach b k) X x := by
  induction k generalizing X U with
  | zero =>
    simp only [arena,mem_singleton] at hu
    rw [hu,mem_singleton] at hx
    rw [hx]
    exact Near.refl _ _
  | succ k ih =>
    rw [arena] at hu
    obtain ⟨⟨U,V⟩,hw,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    obtain ⟨hu,hv⟩ := mem_product.mp hw
    obtain ⟨Y,hy,hu⟩ := mem_biUnion.mp hu
    obtain ⟨Z,hz,hv⟩ := mem_biUnion.mp hv
    have hh := reach_ratio' hb k
    rcases mem_union.mp hx with hx|hx
    · exact ((mem_ball.mp hy).trans (ih hu hx)).mono (by omega)
    · exact ((mem_ball.mp hz).trans (ih hv hx)).mono (by omega)

theorem arena_count (hb : 3 ≤ b) (k : ℕ) (X : Point) :
    (arena b k X).card ≤ b^countExp k := by
  induction k generalizing X with
  | zero => simp [arena,countExp]
  | succ k ih =>
    let W := nearbySets (reach b (k+1)) (arena b k) X
    have he : W.card ≤ (b^((k+1)*(k+1)+(k+1)+1))^3 * b^countExp k := by
      refine card_biUnion_le.trans ((sum_le_sum (fun Y _ => ih Y)).trans ?_)
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (ball_size hb _ _)
    rw [arena]
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_product]
    refine (Nat.mul_le_mul he he).trans_eq ?_
    rw [← sq,← pow_mul,← pow_add,← pow_mul,countExp]
    congr 1
    ring

theorem arena_bound (hb : 3 ≤ b) (k : ℕ) (X : Point) :
    (arena b k X).card ≤ (b^54)^(2^k) := by
  rw [← pow_mul,← count_exact]
  exact (arena_count hb k X).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

end Mott.Wind
