module

public import Winding.MeetGate

/-! # A separated test family may look inside any adjacent box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Star
set_option synthInstance.maxSize 512

open BoxGrid Atlas Chime
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S n g u L : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}
  {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {U V : Finset Point}
  {C : ℕ} {σ ε : ℝ}

theorem spatial (h : Radix b g σ) : 216 ≤ σ^2 := by
  have hh : 2^24 ≤ b := by rw [h.binary]; exact Nat.pow_le_pow_right (by decide) (by have := h.size; omega)
  have hc : (2:ℝ)^24 ≤ b := by exact_mod_cast hh
  linarith only [hc,h.lower]

def group (ℓ : Layout H) (U : Finset Point) := U.card ≤ ℓ.capacity ∧
  ℓ.light 1 U id ∧ ∀ x ∈ U, ∀ y ∈ U, Near 1 x y → x = y

variable {f : Point → Point}

theorem apart (hs : Separated V) (hf : ∀ x ∈ V, Near 1 x (f x))
    (hx : x ∈ V) (hy : y ∈ V) (hh : Near 1 (f x) (f y)) : x = y :=
  by_contra fun hn => hs _ hx _ hy hn (((hf x hx).trans (hh.trans (hf y hy).symm)).mono (by decide))

theorem move_card (hs : Separated V) (hf : ∀ x ∈ V, Near 1 x (f x)) :
    (V.image f).card = V.card :=
  card_image_of_injOn fun x hx y hy he => apart hs hf hx hy (by rw [he]; exact .refl _ _)

theorem move_group (h : Spread ℓ.b ℓ.n 1 V) (ht : 216 ≤ ℓ.σ^2)
    (hs : Separated V) (hf : ∀ x ∈ V, Near 1 x (f x)) : group ℓ (V.image f) := by
  refine ⟨?_,?_,?_⟩
  · rw [move_card hs hf]
    simpa [Layout.capacity] using h.size
  · intro j hj X
    rw [one_mul]
    by_cases hj' : j = 0
    · subst j
      simp only [id_eq,pow_zero,parent_one,one_mul,one_pow]
      have he : ((V.image f).filter (fun z => z = X)).card ≤ 1 := card_le_one.mpr (fun _ ha _ hb => (mem_filter.mp ha).2.trans
        (mem_filter.mp hb).2.symm)
      exact_mod_cast he
    have hb := ℓ.base_pos
    have hm : ((V.image f).filter fun z => parent (ℓ.b^j) (id z) = X) ⊆
        (V.filter fun z => Near 1 X (parent (ℓ.b^j) z)).image f := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      refine mem_image_of_mem _ (mem_filter.mpr ⟨hx,?_⟩)
      rw [← he]
      exact close_box (by positivity) (hf x hx).symm (pow_pos hb _)
    have hc := (card_le_card hm).trans (card_image_le.trans
      (count_blocks (V := V) (parent (ℓ.b^j)) (fun Z => h.count j Z) X))
    have hc' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc) (by positivity : (0:ℝ) ≤ 4^j)
    refine hc'.trans ?_
    push_cast
    rw [one_mul,mul_left_comm,← mul_pow,← pow_mul ℓ.σ,Nat.mul_comm j,pow_mul]
    have hq : (27:ℝ) ≤ (27:ℝ)^j :=
      le_self_pow₀ (by norm_num) hj'
    have he : (27:ℝ)*(4*2) ≤ ℓ.σ^2 := by linarith
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) he _)
  intro x hx y hy hxy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact congrArg f (apart hs hf hz hw hxy)

end Mott.Wind.Star
