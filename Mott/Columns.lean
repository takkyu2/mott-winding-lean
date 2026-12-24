module

public import Mott.BoxGrid

/-! # Charging an entire column at most twice -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid
variable {b : ℕ} {i j : Axis} {x y z : Site b} {A : Finset (Site b)}

variable {f g h r : Site b → ℝ} {B : Finset (Site b)}


structure Paved (A : Finset (Site b)) (f h : Site b → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ h x
  step : ∀ {x y i}, x ∈ A → y ∈ A → Step i x y → |f x - f y| ≤ h x + h y

def column (h : Site b → ℝ) (i : Axis) (x : Site b) :=
  ∑ y ∈ line i x, h y

def below (i : Axis) (x : Site b) := (line i x).filter (fun y => y i < x i)

theorem below_step (he : Step i x y) : below i y = insert x (below i x) := by
  ext z
  simp only [below,← he.1.lines,mem_filter,mem_insert]
  constructor
  · rintro ⟨hz,hz'⟩
    have := he.2
    by_cases h : z i < x i
    · exact .inr ⟨hz,h⟩
    exact .inl ((mem_line.mp hz).ext (by omega)).symm
  rintro (rfl|⟨hz,hz'⟩)
  · exact ⟨on_line _ _,he.2.le⟩
  exact ⟨hz,hz'.trans (show x i < y i from he.2.le)⟩

theorem to_next (_h : Aligned i x y) (he : x i < y i) :
    ∃ z, Step i x z ∧ z i ≤ y i := by
  have hh : (x i).val+1 < b := lt_of_le_of_lt he (y i).isLt
  refine ⟨Function.update x i ⟨_,hh⟩,⟨on_update _ _ _,by simp⟩,?_⟩
  rw [Function.update_self]; exact he

namespace Paved
variable (H : Paved A f h)
include H

theorem monotone_path (he : Aligned i x y) (hc : line i x ⊆ A) (hxy : x i ≤ y i) :
    |f x - f y| + (2 * ∑ z ∈ below i x, h z) + h x ≤
      2 * (∑ z ∈ below i y, h z) + h y := by
  induction hd : (y i).val - (x i).val using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases hxy.eq_or_lt with hv|hv
    · have hh := he.ext (congrArg Fin.val hv)
      subst y; simp
    obtain ⟨z,hz,hz'⟩ := to_next he hv
    have hs := H.step (hc (on_line _ _)) (hc (mem_line.mpr hz.1)) hz
    have hi := ih _ (show (y i).val - (z i).val < n from by have := hz.2; omega)
      (x := z) (hz.1.symm.trans he) (by rwa [← hz.1.lines]) hz' rfl
    rw [below_step hz,sum_insert (by simp [below])] at hi
    linarith only [hi,hs,abs_sub_le (f x) (f z) (f y)]

theorem span (he : Aligned i x y) (hc : line i x ⊆ A) (hxy : x i ≤ y i) :
    |f x - f y| ≤ 2 * column h i x := by
  have hm := H.monotone_path he hc hxy
  have hl : 0 ≤ ∑ z ∈ below i x, h z := sum_nonneg fun z _ => H.nonneg z
  have hn : insert y (below i y) ⊆ line i x := by
    rw [he.lines]; exact insert_subset (on_line _ _) (filter_subset _ _)
  have ht := sum_le_sum_of_subset_of_nonneg hn (fun z _ _ => H.nonneg z)
  rw [sum_insert (by simp [below])] at ht
  unfold column
  linarith only [hm,hl,ht,H.nonneg x,H.nonneg y]

theorem straight (he : Aligned i x y) (hc : line i x ⊆ A) :
    |f x - f y| ≤ 2 * column h i x := by
  rcases le_total (x i) (y i) with h|h
  · exact H.span he hc h
  rw [abs_sub_comm,column,he.lines]
  exact H.span he.symm (he.lines ▸ hc) h

end Paved

theorem column_fixed (hn : ∀ x, 0 ≤ h x) (x : Site b) (i : Axis) :
    h x ≤ column h i x :=
  single_le_sum (f := h) (fun u _ => hn u) (on_line i x)

theorem column_sum (hn : ∀ x, 0 ≤ h x) (i : Axis) :
    ∑ x, column h i x ≤ b * ∑ y, h y := by
  unfold column
  have he (x : Site b) : ∑ y ∈ line i x, h y = ∑ y, if x ∈ line i y then h y else 0 := by
    rw [← sum_filter]
    exact congrArg (fun s => ∑ y ∈ s, h y) (by
      ext y; rw [mem_filter,iff_true_intro (mem_univ _),true_and,mem_line,mem_line]
      exact ⟨Aligned.symm,Aligned.symm⟩)
  rw [sum_congr rfl (fun x _ => he x),sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter,show univ.filter (fun x => x ∈ line i y) = line i y by ext; simp,
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast line_size i y) (hn y)

end BoxGrid
end Mott
