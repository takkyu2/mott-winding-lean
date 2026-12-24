module

public import Mott.Overlap

/-! # Local dilution on the discrete circle without an infinite-volume limit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace Circle
variable [NeZero L] {p : ℝ} {f g : Fin L → ℝ}


theorem dist_difference (x y : Fin L) : ringSep x y = ringSep 0 (x-y) := by
  unfold ringSep Nat.dist
  rw [Fin.val_zero]
  rcases le_or_gt y x with he|he
  · rw [Fin.sub_val_of_le he]; omega
  rw [← neg_sub,Fin.val_neg',Fin.sub_val_of_le he.le,Nat.mod_eq_of_lt (by omega)]
  omega

theorem dist_shift (x y u : Fin L) : ringSep (x+u) (y+u) = ringSep x y := by
  rw [dist_difference,add_sub_add_right_eq_sub,← dist_difference]

omit [NeZero L] in
theorem dist_symm (x y : Fin L) : ringSep x y = ringSep y x := by
  unfold ringSep; rw [Nat.dist_comm]

def band (L k : ℕ) [NeZero L] (x : Fin L) := flag (ringSep 0 x ≤ 2*k)

theorem band_eq (L k : ℕ) [NeZero L] :
    normSq (band L k) = ∑ x, band L k x := by
  exact sum_congr rfl fun x _ => by unfold band flag; split <;> norm_num

theorem band_size (L k : ℕ) [NeZero L] : ∑ x, band L k x ≤ 4*((k+1:ℕ):ℝ) := by
  let S := univ.filter fun x : Fin L => ringSep 0 x ≤ 2*k
  have he : ∑ x, band L k x = (S.card:ℝ) := by
    have hh : (∑ _ ∈ S, (1:ℝ)) = (S.card:ℝ) := by simp
    rw [← hh,show S = univ.filter (fun x : Fin L => ringSep 0 x ≤ 2*k) from rfl,sum_filter]
    exact sum_congr rfl fun _ _ => by simp [band,flag]
  rw [he]
  suffices S.card ≤ 4*(k+1) by exact_mod_cast this
  by_cases hk : 2*k < L
  · let a : Fin L := ⟨2*k,hk⟩
    by_cases h₀ : k = 0
    · have hh : S ⊆ {0} := by
        intro x hx
        have ht := (mem_filter.mp hx).2
        simp only [ringSep,Nat.dist,Fin.val_zero] at ht
        rw [mem_singleton]
        exact Fin.ext (by rw [Fin.val_zero]; omega)
      exact (card_le_card hh).trans (by simp [h₀])
    let b : Fin L := ⟨L-2*k,by omega⟩
    have hs : S ⊆ Iic a ∪ Ici b := by
      intro x hx
      have ht := (mem_filter.mp hx).2
      simp only [ringSep,Nat.dist,Fin.val_zero] at ht
      rw [mem_union,mem_Iic,mem_Ici]
      change x.val ≤ 2*k ∨ L-2*k ≤ x.val
      omega
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    rw [Fin.card_Iic,Fin.card_Ici]
    change 2*k+1 + (L-(L-2*k)) ≤ _
    omega
  exact (card_le_univ _).trans ((Fintype.card_fin _).le.trans (by omega))

theorem lower_overlap (p : ℝ) (hk : k < L) (x : Fin L) :
    ((k+1:ℕ):ℝ) * flag (ringSep 0 x ≤ k) ≤ overlap p 0 (band L k) x := by
  by_cases hx : ringSep 0 x ≤ k
  · rw [flag_one hx,mul_one]
    let S := Iic (⟨k,hk⟩ : Fin L)
    have he : (∑ _ ∈ S, (1:ℝ)) = ((k+1:ℕ):ℝ) := by simp [S,Fin.card_Iic]
    rw [← he]
    have hh (u : Fin L) (hu : u ∈ S) : band L k u * translate (heat p 0 (band L k)) x u = 1 := by
      have h₁ : ringSep 0 u ≤ k := by
        have ht := (mem_Iic.mp hu : u ≤ ⟨k,hk⟩)
        change u.val ≤ k at ht
        unfold ringSep Nat.dist; rw [Fin.val_zero]; omega
      have h₂ := ringSep_triangle 0 u (u+x)
      have ht : ringSep u (u+x) = ringSep 0 x := by
        simpa [add_comm x u] using dist_shift 0 x u
      rw [ht] at h₂
      simp only [translate,heat,band,flag_one (show ringSep 0 (u+x) ≤ 2*k by omega),
        flag_one (show ringSep 0 u ≤ 2*k by omega),one_mul]
    rw [← sum_congr rfl (fun u hu => hh u hu)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
      mul_nonneg (flag_nonneg _) (flag_nonneg _)
  rw [flag_zero hx,mul_zero]
  unfold overlap inner translate band
  rw [heat]
  exact sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)

open scoped Fin.NatCast

theorem lazy_bound (hp : Lazy p) (hn : 0 < (n:ℝ)*(p/2)) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : normSq f ≤ n*(p/2)*ε^2) (x : Fin L) (j : ℕ) :
    heat p n f x ≤ heat p n f (x+(j:Fin L)) + j*ε := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := le_of_mul_le_mul_left ((hp.edge n f (x+(j:Fin L))).trans hf) hn
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc]
    nlinarith only [ih,hε,he]

theorem Lazy.dilution (hp : Lazy p) (hn : 0 < (n:ℝ)*(p/2))
    {ε c : ℝ} (hε : 0 ≤ ε) (hf : normSq f ≤ n*(p/2)*ε^2) (h₀ : ∀ x, 0 ≤ f x)
    (hm : 0 < m) (hL : m ≤ L) (h₁ : (∑ x, f x) ≤ m*c/2) (h₂ : m*ε ≤ c/2) (x : Fin L) :
    heat p n f x ≤ c := by
  have hh : (m:ℝ)*(heat p n f x - c/2) ≤ ∑ y, heat p n f y := by
    let a := fun i : Fin m => x + (i.val:Fin L)
    have hi : Function.Injective a := by
      intro i j he
      have hs : (i.val:Fin L) = j.val := add_left_cancel he
      rw [Fin.natCast_eq_mk (i.isLt.trans_le hL),Fin.natCast_eq_mk (j.isLt.trans_le hL)] at hs
      exact Fin.ext (congrArg (@Fin.val L) hs)
    have he : (Fintype.card (Fin m):ℝ)*(heat p n f x - c/2) =
        ∑ _i : Fin m, (heat p n f x - c/2) := by rw [sum_const,card_univ,nsmul_eq_mul]
    rw [Fintype.card_fin] at he
    rw [he]
    refine sum_le_sum_of_injOn a hi.injOn (fun _ _ => mem_univ _) ?_
      (fun _ _ _ => hp.heat_nonneg h₀ n _)
    intro i _
    have ht : (i.val:ℝ)*ε ≤ c/2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hε).trans h₂
    unfold a
    linarith only [lazy_bound hp hn hε hf x i.val,ht]
  rw [heat_mass] at hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hm)
  linarith

theorem Lazy.band_upper (hp : Lazy p) {c : ℝ} (hc : 0 < c)
    (hm : 0 < m) (hL : m ≤ L) (h₁ : 8*((k+1:ℕ):ℝ) ≤ m*c)
    (h₂ : 16*((k+1:ℕ):ℝ)*(m:ℝ)^2 ≤ n*(p/2)*c^2) (x : Fin L) :
    overlap p n (band L k) x ≤ 4*((k+1:ℕ):ℝ)*c := by
  have hh : 0 < (n:ℝ)*(p/2) := pos_of_mul_pos_left
    ((show (0:ℝ) < 16*((k+1:ℕ):ℝ)*(m:ℝ)^2 by positivity).trans_le h₂) (sq_nonneg c)
  have he : normSq (band L k) ≤ n*(p/2)*(c/(2*m))^2 := by
    rw [band_eq,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (band_size L k) (sq_nonneg _)) ?_
    linarith only [h₂]
  have ht : (m:ℝ)*(c/(2*m)) ≤ c/2 := by
    apply le_of_eq
    field_simp
  have hf := hp.dilution hh (by positivity) he (fun _ => flag_nonneg _) hm hL
    ((band_size L k).trans (by linarith only [h₁])) ht
  unfold overlap inner translate
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (band_size L k) hc.le)
  rw [sum_mul]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf _) (flag_nonneg _)

end Circle
end Mott
