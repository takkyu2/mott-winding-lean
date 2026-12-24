module

public import Winding.ShellAssign
public import Winding.PathCost

/-! # The total multiplicity of the neighborhoods at one gate scale -/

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

def energyNear (c : Toss ι) (T : Finset α) (loc : α → Point) (h : ι → ℝ) (R : ℕ) (p : Point) :=
  ∑ j ∈ gates P T, flag (Near R p (address P c loc j)) * h j ^ 2

omit [Fintype α] in
theorem energyNear_pos (c : Toss ι) (T : Finset α) (loc : α → Point) (h : ι → ℝ) (R : ℕ) (p : Point) :
    0 ≤ energyNear P c T loc h R p := sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (sq_nonneg _)

omit [Fintype α] in
theorem multiplicity (h : Climb ℓ g u z L) (ha : calm ℓ A) (he : calm ℓ E)
    (hn : capacity P c loc N) (hk : 8192 ≤ k) (ht : k ≤ ℓ.n)
    (hi : ∀ j ∈ I₀, high ℓ A E k (address P c loc j))
    (x : Point) :
    ∑ i ∈ I₀, flag (Near (window ℓ.b 32 k) (address P c loc i) x) ≤
      2*(ℓ.b:ℝ)^(100*k)*N := by
  let V := I₀.filter fun i => Near (window ℓ.b 32 k) (address P c loc i) x
  have hm : V.image (address P c loc) ⊆ ball (window ℓ.b 32 k) x := by
    intro y hy
    obtain ⟨i,hv,rfl⟩ := mem_image.mp hy
    exact mem_ball.mpr (mem_filter.mp hv).2.symm
  have hh := high_count h ha he hk ht hm (by
    intro y hy
    obtain ⟨i,hv,rfl⟩ := mem_image.mp hy
    exact hi i (mem_filter.mp hv).1)
  have hv : V.card ≤ 2 * ℓ.b^(100*k)*N :=
    (count_slots P hn (fun i hi => mem_image_of_mem _ (show i ∈ V from hi))).trans
      (Nat.mul_le_mul_right _ hh)
  unfold flag
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hv

omit [Fintype α] in
theorem reprice (h : Climb ℓ g u z L) (ha : calm ℓ A) (he : calm ℓ E)
    (hn : capacity P c loc N) (hk : 8192 ≤ k) (ht : k ≤ ℓ.n)
    (hi : ∀ j ∈ I₀, high ℓ A E k (address P c loc j)) (T : Finset α) (v : ι → ℝ) :
    ∑ i ∈ I₀, energyNear P c T loc v (window ℓ.b 32 k) (address P c loc i) ≤
      2*(ℓ.b:ℝ)^(100*k)*N * halfNorm P v T := by
  rw [halfNorm,mul_sum]
  unfold energyNear
  rw [sum_comm]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (multiplicity P h ha he hn hk ht hi _) (sq_nonneg _)

def load (T : Finset α) (a₁ : α) (j : ι) :=
  rooted P q a₁ T j ^ 2 *
    (Probe.resistance P T a₁ a₁ (P.left j) + Probe.resistance P T a₁ a₁ (P.right j))

theorem res_pos (T : Finset α) (a₁ x y : α) : 0 ≤ Probe.resistance P T a₁ x y := by
  refine div_nonneg (Weighted.eval_nonneg _ fun a _ => ?_) (Weighted.event_nonneg _ _)
  split
  · rw [cut_sq]; exact sq_nonneg _
  exact le_rfl

theorem load_pos (T : Finset α) (a₁ : α) (j : ι) : 0 ≤ load P q T a₁ j :=
  mul_nonneg (sq_nonneg _) (add_nonneg (res_pos _ _ _ _ _) (res_pos _ _ _ _ _))

end Mott.Wind.Shell
