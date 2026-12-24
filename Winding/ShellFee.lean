module

public import Winding.ShellMultiplicity

/-! # Paying for the resistance of all high gates at one scale -/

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

def resistanceCap (a₁ : α) (T : Finset α) (j : ι) (b k : ℕ) (D₀ : ℝ) :=
  Probe.resistance P T a₁ a₁ (P.left j) + Probe.resistance P T a₁ a₁ (P.right j) ≤
    D₀ * (b:ℝ)^(18*k)

def damped (c : Toss ι) (loc : α → Point) (a₁ : α) (T : Finset α) (j : ι) (b k : ℕ)
    (C₀ : ℝ) :=
  (b:ℝ)^(180*k) * rooted P q a₁ T j ^ 2 ≤
    C₀ * energyNear P c T loc (rooted P q a₁ T) (window b 32 k) (address P c loc j)

theorem damped_load (hr : resistanceCap P a₁ T j₀ b k D₀)
    (hd : damped P q c loc a₁ T j₀ b k C₀) (hD : 0 ≤ D₀) :
    (b:ℝ)^(180*k) * load P q T a₁ j₀ ≤ (D₀*(b:ℝ)^(18*k)*C₀) *
      energyNear P c T loc (rooted P q a₁ T) (window b 32 k) (address P c loc j₀) := by
  rw [load,← mul_assoc,mul_comm,mul_assoc (D₀*_)]
  exact mul_le_mul hr hd (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)

theorem decay (hb : 2 ≤ b) (k : ℕ) :
    (b:ℝ)^(18*k)*(b:ℝ)^(100*k) ≤ (b:ℝ)^(180*k) * (1/2:ℝ)^k := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  rw [← pow_add,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h k)
    (by positivity : 0 ≤ (b:ℝ)^(18*k+100*k))).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem high_fee (h : Climb ℓ g u z L) (ha : calm ℓ A) (he : calm ℓ E)
    (hn : capacity P c loc N) (hk : 8192 ≤ k) (ht : k ≤ ℓ.n)
    (hi : ∀ j ∈ I₀, high ℓ A E k (address P c loc j))
    (hC : 0 ≤ C₀) (hD : 0 ≤ D₀)
    (hr : ∀ j ∈ I₀, resistanceCap P a₁ T j ℓ.b k D₀)
    (hd : ∀ j ∈ I₀, damped P q c loc a₁ T j ℓ.b k C₀) :
    ∑ j ∈ I₀, load P q T a₁ j ≤
      (1/2:ℝ)^k * (2*N*D₀*C₀*powerAt P q a₁ T) := by
  have hb := h.radix.wide
  have hz := power_nonneg P q a₁ T
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr ℓ.base_pos : (0:ℝ) < _) (180*k))
  rw [mul_sum]
  refine (sum_le_sum (fun j hj => damped_load P q (hr j hj) (hd j hj) hD)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (reprice P h ha he hn hk ht hi T (rooted P q a₁ T))
    (by positivity : 0 ≤ D₀*(ℓ.b:ℝ)^(18*k)*C₀)).trans ?_
  rw [power_eq]
  have hh := mul_le_mul_of_nonneg_right (decay (by omega : 2 ≤ ℓ.b) k)
    (by positivity : 0 ≤ 2*N*D₀*C₀*powerAt P q a₁ T)
  linarith only [hh]

theorem low_fee (hI : I₀ ⊆ gates P T) (hD : 0 ≤ D₀)
    (hr : ∀ j ∈ I₀, resistanceCap P a₁ T j b k D₀) :
    ∑ j ∈ I₀, load P q T a₁ j ≤ D₀*(b:ℝ)^(18*k) * powerAt P q a₁ T := by
  rw [← power_eq,halfNorm,mul_sum]
  refine le_trans (b := ∑ j ∈ I₀, D₀*(b:ℝ)^(18*k) * rooted P q a₁ T j ^ 2)
    (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity))
  rw [load,mul_comm]
  exact mul_le_mul_of_nonneg_right (hr j hj) (sq_nonneg _)

end Mott.Wind.Shell
