module

public import Mott.Holes

/-! # Parallel columns between neighboring cubes, with four possible obstructed lines -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid
variable {b : ℕ} {i j : Axis} {x y z : Site b} {A : Finset (Site b)}

variable {f g h r : Site b → ℝ} {B : Finset (Site b)}

variable {d : ℝ}


structure Joined (i : Axis) (A B : Finset (Site b)) (f g h r : Site b → ℝ) : Prop where
  left : Filled A f h
  right : Filled B g r
  edge : ∀ {x y}, x ∈ A → y ∈ B → Across i x y → |f x - g y| ≤ h x + r y

theorem endpoints (i : Axis) (z : Site b) :
    ∃ x y, Aligned i z x ∧ Aligned i z y ∧ Across i x y := by
  have hp : 0 < b := Nat.zero_lt_of_lt (z i).isLt
  exact ⟨Function.update z i ⟨b-1,by omega⟩,Function.update z i ⟨0,hp⟩,on_update _ _ _,
    on_update _ _ _,(on_update _ _ _).symm.trans (on_update _ _ _),
    by simp; omega,by simp⟩

theorem usable (hb : 3 ≤ b) (i : Axis) (ha : Aᶜ.card ≤ 2) (hb' : Bᶜ.card ≤ 2) :
    ∃ z, z ∉ blocked i A ∪ blocked i B := by
  have hc := (card_union_le (blocked i A) (blocked i B)).trans
    (Nat.add_le_add (blocked_size i ha) (blocked_size i hb'))
  have hd : 2*b+2*b < b^3 := by
    have h₁ := Nat.pow_le_pow_left hb 2
    rw [pow_succ]; nlinarith
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (blocked i A ∪ blocked i B).card < (univ : Finset (Site b)).card by
      rw [card_univ,site_card]; exact hc.trans_lt hd)
  exact ⟨z,hz⟩

namespace Joined
variable (H : Joined i A B f g h r)
include H

theorem via_line (hz : z ∉ blocked i A ∪ blocked i B) :
    |f z - g z| ≤ 3 * (column h i z + column r i z) := by
  obtain ⟨u,v,hu,hv,he⟩ := endpoints i z
  have hl := clear (not_or.mp (mt mem_union.mpr hz)).1
  have hr := clear (not_or.mp (mt mem_union.mpr hz)).2
  have h₁ := H.left.straight hu hl
  have h₂ := H.right.straight hv hr
  rw [abs_sub_comm] at h₂
  have h₃ := H.edge (hl (mem_line.mpr hu)) (hr (mem_line.mpr hv)) he
  have h₄ := column_fixed H.left.nonneg u i
  have h₅ := column_fixed H.right.nonneg v i
  rw [column,← hu.lines] at h₄
  rw [column,← hv.lines] at h₅
  unfold column at *
  linarith only [h₁,h₂,h₃,h₄,h₅,abs_sub_le (f z) (f u) (g z),abs_sub_le (f u) (g v) (g z)]

theorem coarse (hb : 3 ≤ b) (hd : 0 ≤ d) (hh : ∀ x, h x ≤ d) (hr : ∀ x, r x ≤ d)
    (z : Site b) : |f z - g z| ≤ 34*b*d := by
  obtain ⟨w,hw⟩ := usable hb i H.left.few H.right.few
  obtain ⟨x,y,hx,hy,he⟩ := endpoints i w
  have ha := H.edge (clear (not_or.mp (mt mem_union.mpr hw)).1 (mem_line.mpr hx))
    (clear (not_or.mp (mt mem_union.mpr hw)).2 (mem_line.mpr hy)) he
  have hl : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  linarith only [H.left.diameter hd hh hb z x,H.right.diameter hd hr hb y z,
    abs_sub_le (f z) (f x) (g z),abs_sub_le (f x) (g y) (g z),ha,hh x,hr y,
    mul_le_mul_of_nonneg_right hl hd]

theorem sum_gap (hb : 3 ≤ b) (hd : 0 ≤ d) (hh : ∀ x, h x ≤ d) (hr : ∀ x, r x ≤ d) :
    ∑ x, |f x - g x| ≤ 3*(b*((∑ x, h x)+(∑ x, r x))) + (4*b:ℝ)*(34*b*d) := by
  let U := blocked i A ∪ blocked i B
  have ht : ∀ z, |f z - g z| ≤ 3*(column h i z + column r i z) +
      if z ∈ U then 34*b*d else 0 := by
    intro z
    by_cases hz : z ∈ U
    · rw [ite_eq_left hz]
      refine (H.coarse hb hd hh hr z).trans (le_add_of_nonneg_left ?_)
      exact mul_nonneg (by norm_num) (add_nonneg
        ((H.left.nonneg z).trans (column_fixed H.left.nonneg _ _))
        ((H.right.nonneg z).trans (column_fixed H.right.nonneg _ _)))
    rw [ite_eq_right hz,add_zero]
    exact H.via_line hz
  refine (sum_le_sum (s := univ) fun z _ => ht z).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_filter,
    show univ.filter (fun x => x ∈ U) = U by ext; simp,sum_const,nsmul_eq_mul,mul_add (b:ℝ)]
  have hu : U.card ≤ 4*b :=
    (card_union_le _ _).trans ((Nat.add_le_add (blocked_size i H.left.few)
      (blocked_size i H.right.few)).trans_eq (by ring))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (column_sum H.left.nonneg i) (column_sum H.right.nonneg i)) (by norm_num))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity))

end Joined
end BoxGrid
end Mott
