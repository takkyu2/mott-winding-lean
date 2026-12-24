module

public import Winding.PlotTrial

/-! # Uniform density of the defect centres at every scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V W : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}

theorem excess_rate (h : Climb ℓ g u z L) (e : FineRate ℓ.b ε)
    (hr : Rare ℓ.b ℓ.n 1 P test D (ε^15)) (hk : k ≤ ℓ.n) :
    P.event (fun ω => excess ℓ k (test ω)) ≤ D*(1/128)^ℓ.capacity := by
  have he : 2^(ℓ.n-k) * 2^k = ℓ.capacity := by rw [← pow_add,Nat.sub_add_cancel hk]; rfl
  have hh := repeated (U := ∅) h e hr hk (2^(ℓ.n-k)) (spread_card (by simp)) (by simp [he])
  have hz : already ℓ k test ∅ = fun ω => excess ℓ k (test ω) := by
    funext ω; simp [already,misses]
  simpa [hz,allowance,he] using hh

theorem top_rate (h : Climb ℓ g u z L) (e : FineRate ℓ.b ε)
    (hr : Rare ℓ.b ℓ.n 1 P test D (ε^15)) (X : Point) :
    P.event (fun ω => unsafeHere ℓ.b ℓ.n X (test ω)) ≤ D*(1/128)^ℓ.capacity := by
  have hd := hr.scale
  have hh (U) (hu : U ∈ arena ℓ.b ℓ.n X) :
      P.event (crowdedWitness test U) ≤ D*(2*ε^7)^(2^ℓ.n) := by
    simpa only [(arena_spec hu).1] using lots_rate e hr (arena_spec hu).2
  refine (P.event_union _ (crowdedWitness test) (fun _ _ h' => h')).trans
    ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (price_sum h.radix.wide e hd X _).trans
    (mul_le_of_le_one_left (by positivity) (density_le ℓ.base_pos _))

def Tame (ℓ : Layout H) (A : Point → Prop) :=
  ¬unsafePlot ℓ A ∧ ∀ k < ℓ.n, ¬excess ℓ k A

theorem Tame.mono {A' : Point → Prop} (ht : Tame ℓ A) (ha : ∀ X, A X → A' X) :
    Tame ℓ A' := by
  have he (k X) (h : unsafeHere ℓ.b k X A') : unsafeHere ℓ.b k X A := by
    obtain ⟨U,hu,V,hv,h⟩ := h
    exact ⟨U,hu,V,hv,fun x hx h' => h x hx (ha x h')⟩
  constructor
  · rintro ⟨X,hx,h⟩
    exact ht.1 ⟨X,hx,he _ _ h⟩
  intro k hk h
  have hi : failures ℓ k A' ⊆ failures ℓ k A := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,he _ _ (mem_filter.mp hx).2⟩
  exact ht.2 k hk (lt_of_lt_of_le h (Nat.cast_le.mpr (card_le_card hi)))

theorem Tame.count (ht : Tame ℓ A) (hk : k < ℓ.n) :
    ((failures ℓ k A).card : ℝ) ≤ ℓ.blocks.card * density ℓ.b k * 2 :=
  le_of_not_gt (ht.2 k hk)

end Mott.Wind.Plots
