module

public import Winding.ShellAccess

/-! # Interior harmonic attenuation from the sparse boundary samples -/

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

theorem distant (hb : P.Built) (hc : loop (P.run c) a₁ = T)
    (h : Mobile.Chart P q c T a₁ U₀ V₀ w₀) (hj : j₀ ∈ gates P T)
    (hi : P.run c (P.left j₀) ∈ U₀) (z : ℝ) :
    ∃ x ∈ T, x ∈ V₀ ∧ rooted P q a₁ T j₀ ^ 2 ≤ (lifted P q T a₁ w₀ x - z)^2 := by
  have hl := ((mem_gates P).mp hj).1
  obtain ⟨y,hy,hv,_⟩ := (chart_mean P q hb hc h).escape hc h.away hl (h.pred _ hl hi)
  let r := fun x => lifted P q T a₁ w₀ x - z
  obtain ⟨x,hx,hs⟩ := exists_max_image (T ∩ V₀) (fun x => r x ^ 2) ⟨y,mem_inter.mpr ⟨hy,hv⟩⟩
  refine ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2,?_⟩
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  refine collar P q hb hc h hj hi ?_
  intro a ha ha' b hb hb'
  have ht := two_edges (lifted P q T a₁ w₀ a) z (lifted P q T a₁ w₀ b)
  rw [← neg_sq (z - _),neg_sub] at ht
  have h₁ := hs a (mem_inter.mpr ⟨ha,ha'⟩)
  have h₂ := hs b (mem_inter.mpr ⟨hb,hb'⟩)
  unfold r at h₁ h₂
  linarith only [ht,h₁,h₂]

theorem attenuation (hb : P.Built) (ht : loop (P.run c) a₁ = T)
    (h : RoomAt ℓ A E p k) (hc : Climb ℓ g u z L)
    (hf : Landscape ℓ.b (l+ℓ.d) ℓ.σ (summit ℓ A E l) f e)
    (he : localExpense ℓ l e p k C)
    (hj : j₀ ∈ gates P T) (U V : ℕ → Finset α)
    (hi : ∀ i ∈ ringsAt ℓ.b k, P.run c (P.left j₀) ∈ U i)
    (hg : ∀ i ∈ ringsAt ℓ.b k, Mobile.Chart P q c T a₁ (U i) (V i) w₀)
    (hv : ∀ i ∈ ringsAt ℓ.b k, ∀ x ∈ T, x ∈ V i →
      ∃ y, marker ℓ A E p k l i y ∧ (lifted P q T a₁ w₀ x - f y)^2 ≤ e y) :
    (ℓ.b:ℝ)^(180*k) * rooted P q a₁ T j₀ ^ 2 ≤ accessCost ℓ.b ℓ.σ * C := by
  let m := meanOn ℓ A E l f p k
  have hd (i) (h₀ : i ∈ ringsAt ℓ.b k) :=
    distant P q hb ht (hg _ h₀) hj (hi _ h₀) m
  let : Nonempty α := ⟨a₁⟩
  choose! x hx h₁ h₂ using hd
  have hs := h.access hc hf he (v₀ := fun i => lifted P q T a₁ w₀ (x i))
    (fun i h' => hv i h' _ (hx i h') (h₁ i h'))
  exact le_trans (by simp only [sum_const,nsmul_eq_mul,ringsAt,card_range,Nat.cast_pow,le_refl])
    ((sum_le_sum h₂).trans hs)

end Mott.Wind.Shell
