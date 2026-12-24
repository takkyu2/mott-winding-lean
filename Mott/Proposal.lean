module

public import Mott.Suppress

/-! # Comparison with independent proposals on arbitrary disjoint subfamilies -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w v : Ω → ℝ} {D E : Finset V} {A T : Finset Ω} {p q : Ω} {x : V}
  {a b δ : ℝ}


theorem expose_bound (hw : ∀ p, 0 ≤ w p) (D : Finset V) (T : Finset Ω)
    {f g : Finset Ω → ℝ} (hf : ∀ A, 0 ≤ f A) (hg : ∀ A, 0 ≤ g A) :
    F.massOn w D (fun A => f (A ∩ T) * g (A \ T)) ≤
      proposal w T f * F.massOn (suppress w T) D g := by
  let split : Finset Ω → Finset Ω × Finset Ω := fun A => (A ∩ T,A \ T)
  have hi : Function.Injective split := by
    intro A B h
    have he := congrArg (fun u : Finset Ω × Finset Ω => u.2 ∪ u.1) h
    simpa [split,sdiff_union_inter] using he
  let c : Finset Ω × Finset Ω → ℝ := fun u =>
    ((∏ p ∈ u.1, w p) * f u.1) * ((∏ p ∈ u.2, suppress w T p) * g u.2)
  calc
    _ ≤ ∑ u ∈ T.powerset ×ˢ F.bags D, c u := by
      apply sum_le_sum_of_injOn split hi.injOn
      · intro u hu
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hu
        exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,F.bags_subset hA sdiff_subset⟩
      · intro A hA
        have hs : ∏ p ∈ A \ T, suppress w T p = ∏ p ∈ A \ T, w p :=
          prod_congr rfl fun p hp => ite_eq_right (mem_sdiff.mp hp).2
        have he : (∏ p ∈ A \ T, w p) * ∏ p ∈ A ∩ T, w p = ∏ p ∈ A, w p := by
          rw [← prod_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
        simp only [c,split,hs]
        rw [← he]; exact le_of_eq (by ring)
      · exact fun u _ _ => mul_nonneg
          (mul_nonneg (prod_nonneg fun p _ => hw p) (hf _))
          (mul_nonneg (prod_nonneg fun p _ => suppress_nonneg hw _ p) (hg _))
    _ = _ := by rw [proposal,massOn,sum_product,sum_mul_sum]

omit [DecidableEq Ω] [Fintype Ω] in
theorem proposal_congr {f g : Finset Ω → ℝ} (hc : ∀ B ⊆ T, f B = g B) :
    proposal w T f = proposal w T g :=
  sum_congr rfl fun B hB => congrArg (_ * ·) (hc B (mem_powerset.mp hB))

omit [DecidableEq Ω] [Fintype Ω] in
theorem proposal_swap {f : Finset Ω → ℝ} (hc : ∀ p ∈ T, v p = w p) :
    proposal v T f = proposal w T f :=
  sum_congr rfl fun A hA => congrArg (· * f A) (prod_congr rfl fun p hp =>
    hc p (mem_powerset.mp hA hp))

variable {F} {ι : Type} {I : Finset ι} {R : ι → Finset Ω} {f : ι → Finset Ω → ℝ}

structure TestFamily (F : Catalogue V Ω) (D : Finset V) (w : Ω → ℝ)
    (a δ b : ℝ) (I : Finset ι) (R : ι → Finset Ω) (f : ι → Finset Ω → ℝ) : Prop where
  separated : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i) (R j)
  sub : ∀ i ∈ I, R i ⊆ F.objects D
  price : ∀ i ∈ I, ∀ p ∈ R i, (F.ban p).card * a ≤ δ
  test : ∀ i ∈ I, proposal w (R i) (f i) * Real.exp (δ * ∑ p ∈ R i, w p) ≤
    b * freeZ w (R i)

omit [DecidableEq Ω] in
theorem TestFamily.smaller (h : F.TestFamily D w a δ b I R f)
    {J : Finset ι} (hs : J ⊆ I) (he : ∀ i ∈ J, ∀ p ∈ R i, v p = w p) :
    F.TestFamily D v a δ b J R f := by
  refine ⟨fun i hi j hj => h.separated i (hs hi) j (hs hj),fun i hi => h.sub i (hs hi),
    fun i hi => h.price i (hs hi),?_⟩
  intro i hi
  rw [proposal_swap (he i hi),sum_congr rfl (he i hi),freeZ,
    prod_congr rfl (show ∀ p ∈ R i, 1+v p = 1+w p by
      intro p hp; rw [he i hi p hp])]
  exact h.test i (hs hi)

omit [DecidableEq Ω] [Fintype Ω] in
theorem freeZ_pos (hw : ∀ p, 0 ≤ w p) (T : Finset Ω) : 0 < freeZ w T :=
  prod_pos fun p _ => add_pos_of_pos_of_nonneg one_pos (hw p)

theorem TestFamily.single (h : F.TestFamily D w a δ b I R f)
    (hs : F.Sparse w a) {i : ι} (hi : i ∈ I) (hf : ∀ A, 0 ≤ f i A) :
    proposal w (R i) (f i) * F.partition (suppress w (R i)) D ≤ b * F.partition w D := by
  apply le_of_mul_le_mul_left _ (freeZ_pos hs.pos (R i))
  have hp : 0 ≤ proposal w (R i) (f i) :=
    sum_nonneg fun A _ => mul_nonneg (prod_nonneg fun p _ => hs.pos p) (hf A)
  have hh := mul_le_mul_of_nonneg_left (hs.normalizer (h.sub i hi) (h.price i hi)) hp
  rw [mul_left_comm]
  exact hh.trans (by
    rw [← mul_assoc,mul_left_comm _ b,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.test i hi) (F.partition_pos hs.pos _).le)

theorem TestFamily.all (h : F.TestFamily D w a δ b I R f)
    (hs : F.Sparse w a) (hb : 0 ≤ b) (hf : ∀ i A, 0 ≤ f i A) :
    F.massOn w D (fun A => ∏ i ∈ I, f i (A ∩ R i)) ≤ b^I.card * F.partition w D := by
  induction I using Finset.induction_on generalizing w with
  | empty => simp [massOn_const]
  | @insert i I hn ih =>
    have hi := mem_insert_self i I
    let g := fun A => ∏ j ∈ I, f j (A ∩ R j)
    have hd (j) (hj : j ∈ I) := h.separated i hi j (mem_insert_of_mem hj)
      (show i ≠ j by rintro rfl; contradiction)
    have he (A : Finset Ω) : (∏ j ∈ insert i I, f j (A ∩ R j)) =
        f i (A ∩ R i) * g (A \ R i) := by
      rw [prod_insert hn]
      refine congrArg (_ * ·) (prod_congr rfl fun j hj => congrArg _ ?_)
      rw [sdiff_inter_right_comm]
      exact (sdiff_eq_self_of_disjoint ((hd j hj).symm.mono_left inter_subset_right)).symm
    have h' := h.smaller (subset_insert i I) (v := suppress w (R i))
      (fun j hj _ hp => ite_eq_right (disjoint_left.mp (hd j hj).symm hp))
    have hh := ih h' (hs.suppressed (R i))
    have hz : 0 ≤ proposal w (R i) (f i) :=
      sum_nonneg fun A _ => mul_nonneg (prod_nonneg fun p _ => hs.pos p) (hf _ _)
    rw [F.massOn_congr (g := fun A => ∏ j ∈ insert i I, f j (A ∩ R j))
      (fun A _ => he A)]
    refine (F.expose_bound hs.pos D (R i) (hf i) (fun A => prod_nonneg
      (fun j _ => hf j (A ∩ R j)))).trans ?_
    refine (mul_le_mul_of_nonneg_left hh hz).trans ?_
    rw [card_insert_of_notMem hn,pow_succ,mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.single hs hi (hf i)) (pow_nonneg hb _)

end Mott.Catalogue
