module

public import Winding.FirstPatch

/-! # Extracting a smaller sample of defects without any independence assumption -/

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

theorem select_rare (n : ℕ) (hδ : 0 ≤ δ) (hc : δ ≤ 1)
    (hv : (n:ℝ) ≤ V.card*δ)
    (h : ∀ ω, E ω → V.card*(2*δ) ≤ ∑ X ∈ V, flag (G X ω)) :
    ∃ U ⊆ V, U.card = n ∧ δ^n*P.event E ≤
      P.event (fun ω => E ω ∧ ∀ X ∈ U, G X ω) := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hv
    obtain ⟨U,hu,hm,ht⟩ := ih (by linarith)
    let A (ω) := E ω ∧ ∀ X ∈ U, G X ω
    have hn := card_sdiff_of_subset hu
    have hx : n < V.card := by
      have hb := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg V.card)
      exact_mod_cast (show (n:ℝ) < V.card by linarith)
    have hs : (V \ U).Nonempty := card_pos.mp (by omega)
    have he (ω) (hw : A ω) : ∑ X ∈ V \ U, flag (¬G X ω) ≤
        ((V \ U).card:ℝ)*(1-δ) := by
      have hh (X) (_ : X ∈ V) : flag (¬G X ω) = 1-flag (G X ω) := by
        by_cases hg : G X ω
        · rw [flag_zero (not_not.mpr hg),flag_one hg,sub_self]
        rw [flag_one hg,flag_zero hg,sub_zero]
      refine (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => flag_nonneg _)).trans ?_
      rw [sum_congr rfl hh,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      have hh' : ((V \ U).card:ℝ)+n = V.card := by exact_mod_cast (by omega :
        (V \ U).card+n = V.card)
      linarith only [hh',hv,h ω hw.1,mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (sdiff_subset (t := U) (s := V)))) hδ]
    obtain ⟨x,hx,hx'⟩ := select_one (P := P) hs he
    obtain ⟨hx,hn'⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hn',hm],?_⟩
    rw [sub_sub_cancel] at hx'
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left ht hδ).trans (hx'.trans ?_)
    apply P.event_mono
    rintro ω _ ⟨⟨hω,hU⟩,hx''⟩
    refine ⟨hω,?_⟩
    intro X hX
    rcases mem_insert.mp hX with rfl|hX
    · exact hx''
    exact hU X hX

theorem few_faults (n : ℕ) (hδ : 0 < δ) (hc : δ ≤ 1)
    (hv : (n:ℝ) ≤ V.card*δ)
    (h : ∀ U ⊆ V, U.card = n →
      P.event (fun ω => E ω ∧ ∀ X ∈ U, G X ω) ≤ (δ*η)^n) :
    P.event (fun ω => E ω ∧ V.card*(2*δ) ≤ ∑ X ∈ V, flag (G X ω)) ≤ η^n := by
  let A ω := E ω ∧ V.card*(2*δ) ≤ ∑ X ∈ V, flag (G X ω)
  obtain ⟨U,hu,hm,he⟩ := select_rare (P := P) (E := A) (G := G) n hδ.le hc hv
    (fun _ ha => ha.2)
  apply le_of_mul_le_mul_left _ (pow_pos hδ n)
  rw [← mul_pow]
  exact he.trans ((P.event_mono (fun _ _ h' => ⟨h'.1.1,h'.2⟩)).trans (h U hu hm))

end Mott.Wind
