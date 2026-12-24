module

public import Winding.Select

/-! # Costs of the two samples, charged separately -/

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

variable {p B t : ℕ} [NeZero p] [NeZero L] {a : Fin p} {q : Tip (Site L) p}

variable {η : ℝ} {m : ℕ} {E : Ω → Prop} {Q : Ω → Tip (Site L) p}


structure Quota (ℓ : Layout H) (M t k m : ℕ) (ε ζ η : ℝ) : Prop where
  width : 80*ℓ.B ≤ H
  inner : 72*ℓ.B+t ≤ H
  ratio : H ≤ 8*t
  size : 1 ≤ k
  count : k ≤ m
  loss : (ℓ.B+1:ℝ)*(512*ζ) ≤ η
  rate : 0 < η
  power : 16*((k:ℝ)*η) ≤ 1
  early : 4*ℓ.cost*ℓ.K < k*(ε^5)^2
  late : 2*(ℓ.K:ℝ)*(travelFee ℓ + (allowanceStep M (ε^5))^2) <
    m*(allowanceStep M (ε^5))^2

theorem Quota.nonzero (d : Quota ℓ M t k m ε ζ η) : NeZero t :=
  ⟨by have := d.ratio; have := ℓ.width; omega⟩

theorem Quota.fees (d : Quota ℓ M t k m ε ζ η) (hu : U.card = k*ℓ.capacity)
    (hv : m*ℓ.capacity ≤ V.card) : ample ℓ M (ε^5) U V := by
  have hp : (0:ℝ) < ℓ.capacity := Nat.cast_pos.mpr ℓ.cap
  have he := mul_lt_mul_of_pos_right d.early hp
  have hl := mul_lt_mul_of_pos_right d.late hp
  constructor
  · rw [hu,Nat.cast_mul]
    linarith only [he]
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (sq_nonneg _))
    rw [Nat.cast_mul]
    linarith only [hl]

omit [NeZero L] in
theorem Quota.reserve (d : Quota ℓ M t k m ε ζ η) (h : Climb ℓ g u z L)
    (hw : 4*m ≤ 2^(8*u)) (w : BoxDraw ℓ (212*u) (fine u))
    (hn : ¬lostHalf ℓ (grid ℓ (212*u) (fine u) w) A) :
    2*(k*ℓ.capacity) ≤ (keep ℓ (grid ℓ (212*u) (fine u) w) A).card ∧
      m*ℓ.capacity ≤ (keep ℓ (grid ℓ (212*u) (fine u) w) A).card := by
  have he := (Nat.mul_le_mul_right ℓ.capacity hw).trans (large_grid h)
  rw [Nat.mul_assoc] at he
  have hi := Nat.mul_le_mul_right ℓ.capacity d.count
  unfold lostHalf at hn
  rw [grid_size] at hn
  omega

theorem Quota.choose (d : Quota ℓ M t k m ε ζ η) (h : Climb ℓ g u z L)
    (hw : 4*m ≤ 2^(8*u)) (w : BoxDraw ℓ (212*u) (fine u))
    (hn : ¬lostHalf ℓ (grid ℓ (212*u) (fine u) w) A) (v : Site t)
    (he : ∀ ω, E ω → sampled ℓ (212*u) (fine u) η a (Q ω) w v) :
    ∃ U V, Anchors ℓ A M (ε^5) U V (center H ℓ.B v) ∧
      (1/2:ℝ)^ℓ.capacity * P.event E ≤ P.event (fun ω =>
        E ω ∧ ∀ X ∈ U, whole L ℓ.B a (Q ω) (center H ℓ.B v X)) := by
  let T := grid ℓ (212*u) (fine u) w
  let V := keep ℓ T A
  have hs : V ⊆ T := filter_subset _ _
  have hh : (T.card:ℝ) ≤ 2*(V.card:ℝ) := by exact_mod_cast le_of_not_gt hn
  have hp : 0 < (T.card:ℝ) := by unfold T; rw [grid_size]; exact_mod_cast Fintype.card_pos
  have ht := d.rate
  have hl : 2*(4*η) ≤ 1 := by
    have hi : (1:ℝ) ≤ k := by exact_mod_cast d.size
    linarith only [mul_le_mul_of_nonneg_right hi ht.le,d.power,ht]
  let F X ω := whole L ℓ.B a (Q ω) (center H ℓ.B v X)
  have hf (ω) (hω : E ω) : ∑ X ∈ V, flag (¬F X ω) ≤ V.card*(4*η) := by
    have hm := he ω hω
    rw [sampled,grid_sum,div_le_iff₀ hp] at hm
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => flag_nonneg _)).trans (hm.trans ?_)
    change 2*η*(T.card:ℝ) ≤ V.card*(4*η)
    linarith only [mul_le_mul_of_nonneg_left hh ht.le]
  obtain ⟨h₁,h₂⟩ := d.reserve h hw w hn
  obtain ⟨U,hu,he',hj⟩ := select_many (P := P) _ h₁ (by positivity) hl hf
  have hg := Sparse.mono (grid_light h w) hs
  have hb (X) (hx : X ∈ V) : ℓ.useful A X := (mem_filter.mp hx).2
  refine ⟨U,V,⟨d.width,Sparse.mono hg hu,hg,fun X hx => hb X (hu hx),hb,
    fun X _ => center_deep d.inner v X,d.fees he' h₂⟩,?_⟩
  rw [show 2*(4*η) = 8*η by ring] at hj
  exact (mul_le_mul_of_nonneg_right (repeat_select ht.le d.power ℓ.capacity)
    (P.event_nonneg _)).trans hj

end Mott.Wind
