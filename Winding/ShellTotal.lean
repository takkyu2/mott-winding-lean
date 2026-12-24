module

public import Winding.ShellFee

/-! # Summing all geometric scales and a finite cover by overlapping charts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}
variable {F : ℕ → Point → Prop} {f e : Point → ℝ} {σ v w C : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point}
open Mobile Probe Level Detect
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (P : Switches ι α) (q : α → ℝ) {a₁ : α} {c : Toss ι} {j₀ : ι}
  {T U₀ V₀ : Finset α} {w₀ : α → ℝ} {loc : α → Point}
variable {N : ℕ} {I₀ : Finset ι} {D₀ C₀ : ℝ}

def priceAt (b m N : ℕ) (C D : ℝ) := D*(b:ℝ)^(18*m) + 4*N*D*C

theorem priceAt_pos (b m N : ℕ) (hC : 0 ≤ C₀) (hD : 0 ≤ D₀) :
    0 ≤ priceAt b m N C₀ D₀ := by unfold priceAt; positivity

theorem fixed_chart (h : Climb ℓ g u z L) (ha : calm ℓ A) (he : calm ℓ E)
    (hm : 8192 ≤ m) (hm' : m < ℓ.n) (hn : capacity P c loc N)
    (hi : I₀ ⊆ gates P T) (hC : 0 ≤ C₀) (hD : 0 ≤ D₀)
    (hr : ∀ j ∈ I₀, ∀ k, assigned ℓ A E m k (address P c loc j) →
      resistanceCap P a₁ T j ℓ.b k D₀)
    (hd : ∀ j ∈ I₀, ∀ k, assigned ℓ A E m k (address P c loc j) →
      m ≠ k → damped P q c loc a₁ T j ℓ.b k C₀) :
    ∑ j ∈ I₀, load P q T a₁ j ≤ priceAt ℓ.b m N C₀ D₀ * powerAt P q a₁ T := by
  let V := fun k => I₀.filter fun j => assigned ℓ A E m k (address P c loc j)
  have hc (j) (hj : j ∈ I₀) (_ : load P q T a₁ j ≠ 0) : ∃ i ∈ Ico m ℓ.n, j ∈ V i := by
    obtain ⟨k,hk,ha'⟩ := has_scale ha he hm' (address P c loc j)
    exact ⟨k,hk,mem_filter.mpr ⟨hj,ha'⟩⟩
  let H₀ := powerAt P q a₁ T
  have hh : 0 ≤ H₀ := power_nonneg _ _ _ _
  have hj (k) (hk : k ∈ Ico m ℓ.n) :
      ∑ j ∈ V k, load P q T a₁ j ≤
        (if m = k then D₀*(ℓ.b:ℝ)^(18*m) * H₀ else 0) + (1/2:ℝ)^k * (2*N*D₀*C₀*H₀) := by
    have hu (j) (hj : j ∈ V k) := hr j (mem_filter.mp hj).1 k (mem_filter.mp hj).2
    by_cases heq : m = k
    · subst k
      rw [ite_eq_left rfl]
      exact (low_fee P q ((filter_subset _ _).trans hi) hD hu).trans (le_add_of_nonneg_right
        (by positivity))
    rw [ite_eq_right heq,zero_add]
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    exact high_fee P q h ha he hn (hm.trans h₁) h₂.le
      (fun j hj => ((mem_filter.mp hj).2.2.2.2.2).resolve_left heq) hC hD hu
      (fun j hj => hd j (mem_filter.mp hj).1 k (mem_filter.mp hj).2 heq)
  refine (sum_cover (load_pos P q T a₁) _ V hc).trans ((sum_le_sum hj).trans ?_)
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_Ico.mpr ⟨le_rfl,hm'⟩),← sum_mul]
  have hs : ∑ k ∈ Ico m ℓ.n, (1/2:ℝ)^k ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (show Ico m ℓ.n ⊆ range ℓ.n from
      fun _ h => mem_range.mpr (mem_Ico.mp h).2) (fun _ _ _ => by positivity)).trans
      (scale_series _)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ 2*N*D₀*C₀*H₀))).trans_eq ?_
  unfold priceAt H₀
  ring

theorem whole (T₀ : Finset β) (w : β → Finset ι)
    (hw : ∀ j ∈ gates P T, ∃ t ∈ T₀, j ∈ w t)
    (hh : ∀ t ∈ T₀, ∑ j ∈ w t, load P q T a₁ j ≤ C * powerAt P q a₁ T) :
    billAt P q a₁ T ≤ T₀.card*C * powerAt P q a₁ T := by
  refine (sum_cover (s := gates P T) (load_pos P q T a₁) T₀ w
    (fun j hj _ => hw j hj)).trans ((sum_le_sum hh).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_assoc]

end Mott.Wind.Shell
