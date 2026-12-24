module

public import Winding.Draw

/-! # Fixed pins for a rare event. The choice is made before exposing the switches. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {Ω : Type} {A : Point → Prop} {P : Weighted Ω} {test : Ω → Point → Prop}
  {V U : Finset Point} {k l j n : ℕ} {θ : ℝ}


variable {δ η : ℝ} {E : Ω → Prop} {G : Point → Ω → Prop}

theorem select_one (hv : V.Nonempty)
    (h : ∀ ω, E ω → ∑ X ∈ V, flag (¬ G X ω) ≤ (V.card:ℝ)*δ) :
    ∃ X ∈ V, (1-δ)*P.event E ≤ P.event (fun ω => E ω ∧ G X ω) := by
  let F X := P.event (fun ω => E ω ∧ G X ω)
  obtain ⟨x,hx,hm⟩ := exists_max_image V F hv
  have hs : (V.card:ℝ)*(1-δ)*P.event E ≤ ∑ X ∈ V, F X := by
    unfold F
    simp only [Weighted.event_flag]
    rw [← P.eval_mul,← P.eval_sum V (fun X ω => flag (E ω ∧ G X ω))]
    apply P.eval_mono
    intro ω _
    by_cases he : E ω
    · have hi (X) (_ : X ∈ V) : flag (E ω ∧ G X ω) = 1-flag (¬G X ω) := by
        by_cases hg : G X ω
        · rw [flag_one ⟨he,hg⟩,flag_zero (not_not.mpr hg),sub_zero]
        rw [flag_zero (fun h' => hg h'.2),flag_one hg,sub_self]
      rw [flag_one he,mul_one,sum_congr rfl hi,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      linarith only [h ω he]
    rw [flag_zero he,mul_zero]
    exact sum_nonneg fun _ _ => flag_nonneg _
  refine ⟨x,hx,?_⟩
  have hh := hs.trans (sum_le_sum hm)
  rw [sum_const,nsmul_eq_mul,mul_assoc] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr (card_pos.mpr hv))

theorem select_many (m : ℕ) (hv : 2*m ≤ V.card)
    (hp : 0 ≤ δ) (hq : 2*δ ≤ 1)
    (h : ∀ ω, E ω → ∑ X ∈ V, flag (¬ G X ω) ≤ (V.card:ℝ)*δ) :
    ∃ U ⊆ V, U.card = m ∧ (1-2*δ)^m*P.event E ≤
      P.event (fun ω => E ω ∧ ∀ X ∈ U, G X ω) := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨U,hu,hm,ht⟩ := ih (by omega)
    let A (ω) := E ω ∧ ∀ X ∈ U, G X ω
    have hn := card_sdiff_of_subset hu
    have hs : (V \ U).Nonempty := card_pos.mp (by omega)
    have he (ω) (hw : A ω) : ∑ X ∈ V \ U, flag (¬G X ω) ≤
        ((V \ U).card:ℝ)*(2*δ) := by
      refine (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => flag_nonneg _)).trans
        ((h ω hw.1).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
        V.card ≤ (V \ U).card*2)) hp
    obtain ⟨x,hx,hx'⟩ := select_one (P := P) hs he
    obtain ⟨hx,hn'⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hn',hm],?_⟩
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hq)).trans (hx'.trans ?_)
    apply P.event_mono
    rintro ω _ ⟨⟨hω,hU⟩,hx''⟩
    refine ⟨hω,?_⟩
    intro X hX
    rcases mem_insert.mp hX with rfl|hX
    · exact hx''
    exact hU X hX

theorem repeat_select (hη : 0 ≤ η) (hk : 16*((k:ℝ)*η) ≤ 1) (n : ℕ) :
    (1/2:ℝ)^n ≤ (1-8*η)^(k*n) := by
  rw [pow_mul]
  have he : 1+(k:ℝ)*(- (8*η)) ≤ (1+ - (8*η))^k := by
    by_cases h : k = 0
    · simp [h]
    have ht : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact one_add_mul_le_pow (by linarith only [mul_le_mul_of_nonneg_right ht hη,hk] : -2 ≤ -(8*η)) k
  rw [sub_eq_add_neg]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [he,hk]) _

end Mott.Wind
