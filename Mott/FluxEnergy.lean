module

public import Mott.PinFlux

/-! # Squared-current dissipation over the full circuit -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]

variable {α : Type} [Finite α] {x y : Toss ι} {P E T : Finset α}


namespace Switches
variable {Γ : Type} {D : Switches ι α} {H : Toss ι → Γ} {F : Finset ι}
  {i : ι} {a b : α}


structure Built (D : Switches ι α) : Prop where
  first : Function.Injective D.left
  second : Function.Injective D.right
  separate : ∀ i j, D.left i ≠ D.right j
  pair : ∀ i, ∃ a b, D.Gate i a b
  other : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → ∀ x y, D.run x z = D.run y z

variable [Fintype ι] (C : Coins ι)

def loss (D : Switches ι α) (H : Toss ι → Γ) (P T : Finset α) (x : Toss ι) (F : Finset ι)
    (i : ι) : ℝ :=
  if i ∈ F then 0 else 2 * C.p i false * C.p i true *
    (D.feed C H P T x (D.left i) - D.feed C H P T x (D.right i))^2

def diff (D : Switches ι α) (H : Toss ι → Γ) (P T : Finset α) (x : Toss ι) (z : α) :=
  D.feed C H P T x z ^ 2 - D.drain C H P T x (D.run x z) ^ 2

omit [Finite α] in
theorem loss_nonneg (D : Switches ι α) (H : Toss ι → Γ) (P T : Finset α) (x : Toss ι)
    (F : Finset ι) (i : ι) : 0 ≤ D.loss C H P T x F i := by
  rw [loss]; split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (C.pos i false).le) (C.pos i true).le)
    (sq_nonneg _)

theorem Snapshot.drop (hs : D.Snapshot H P x F) (h : D.Gate i a b) (T : Finset α) :
    D.diff C H P T x (D.left i) + D.diff C H P T x (D.right i) = D.loss C H P T x F i := by
  rw [diff,diff,loss]
  split
  next hi =>
    obtain ⟨hu,hv⟩ := hs.fixed C hi h T
    rw [hu,hv,sub_self,sub_self,add_zero]
  next hi =>
    obtain ⟨hu,hv⟩ := hs.average C hi h T
    have hp : C.p i false = 1 - C.p i true := eq_sub_of_add_eq (C.prob_pair i)
    rw [h.left,h.right,hp]
    split <;> rw [hu,hv] <;> ring

variable [Fintype α]

theorem Snapshot.drop_sum (hs : D.Snapshot H P x F) (hb : D.Built) (T : Finset α) :
    ∑ i, D.loss C H P T x F i = ∑ z, D.diff C H P T x z := by
  let g := D.diff C H P T x
  have hd : Disjoint (univ.image D.left) (univ.image D.right) := by
    rw [disjoint_left]
    rintro _ hz hz'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    obtain ⟨v,_,he⟩ := mem_image.mp hz'
    exact hb.separate u v he.symm
  calc
    _ = ∑ i, (g (D.left i) + g (D.right i)) := by
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨a,b,h⟩ := hb.pair i
      exact (hs.drop C h T).symm
    _ = ∑ z ∈ (univ.image D.left ∪ univ.image D.right), g z := by
      rw [sum_add_distrib,sum_union hd,sum_image hb.first.injOn,sum_image hb.second.injOn]
    _ = _ := by
      refine sum_subset (subset_univ _) fun z _ hn => ?_
      have he (y : Toss ι) : D.run y z = D.run x z := hb.other z
        (fun i h => hn (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)))
        (fun i h => hn (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,h.symm⟩))) y x
      dsimp only [g]
      rw [diff,drain_fixed C (H := H) (x := x) (fun y _ => he y),sub_self]

omit [Finite α] in
theorem diff_sum (D : Switches ι α) (H : Toss ι → Γ) (x : Toss ι) (ht : T ⊆ P) :
    ∑ z, D.diff C H P T x z = (T.card : ℝ) - ∑ z ∈ P, (D.drain C H P T x z)^2 := by
  let u := D.feed C H P T x
  let v := D.drain C H P T x
  have h1 : (∑ z ∈ P, u z ^ 2) = (T.card : ℝ) := by
    rw [← sum_subset ht (f := fun z => u z ^ 2)]
    · rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun z hz => by
        dsimp only [u]; rw [feed_pin C (ht hz),flag_one hz,one_pow])]
      rw [sum_const,nsmul_eq_mul,mul_one]
    · intro z hz hn
      dsimp only [u]; rw [feed_pin C hz,flag_zero hn,zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∑ z, (u z ^ 2 - v z ^ 2) := by
      simp only [diff,sum_sub_distrib]
      rw [Equiv.sum_comp (D.run x) (fun z => v z ^ 2)]
    _ = ∑ z ∈ P, (u z ^ 2 - v z ^ 2) := by
      refine (sum_subset (subset_univ P) fun z _ hz => ?_).symm
      dsimp only [v,u]; rw [drain_feed C hz,sub_self]
    _ = _ := by rw [sum_sub_distrib,h1]

theorem Snapshot.energy (hs : D.Snapshot H P x F) (hb : D.Built) (ht : T ⊆ P) :
    ∑ i, D.loss C H P T x F i ≤ (T.card : ℝ) := by
  rw [hs.drop_sum C hb,diff_sum C _ _ _ ht]
  exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)

end Switches
end Mott
