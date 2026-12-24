module

public import Winding.Total
public import BaseSolution

/-! # Consequences and reductions to the self term

The converses isolate exactly the lower bound proved in `Winding.Uniform`.
No lower bound on winding is inferred from the smallness of total winding.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {s r w h a : ℝ}

variable {C c R ε : ℝ}

theorem exponential_small (hc : 0 < c) (B : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, B * Real.exp (-c * L) < ε := by
  have ht : Tendsto (fun L : ℕ => c * (L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hn : Tendsto (fun L : ℕ => B * Real.exp (-c * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul B
  exact hn.eventually (gt_mem_nhds he)

theorem Bounds.cancel (ha : 0 < a) (hL : 0 < L) (i : Axis) (hb : Bounds s r a C c L i)
    (he : 0 < ε) (ht : C * s * Real.exp (-c * L) < ε * a) :
    |J L r (beta s r) i / I L r (beta s r) i + 1| < ε := by
  obtain ⟨hi,h₀,h₁⟩ := hb
  have hp := ha.trans_le hi
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hj : 0 < I L r (beta s r) i := by simpa using (lt_div_iff₀ hl).mp hp
  have heq : J L r (beta s r) i / I L r (beta s r) i + 1 =
      ((I L r (beta s r) i + J L r (beta s r) i) / L) / (I L r (beta s r) i / L) := by
    field_simp
    ring
  rw [heq,abs_of_nonneg (div_nonneg h₀ hp.le),div_lt_iff₀ hp]
  exact h₁.trans_lt (ht.trans_le (mul_le_mul_of_nonneg_left hi he.le))

theorem Bounds.cross (i : Axis) (hb : Bounds s r a C c L i)
    (ht : C * s * Real.exp (-c * L) < a / 2) :
    J L r (beta s r) i / L ≤ -(a / 2) := by
  obtain ⟨hi,_,h₁⟩ := hb
  rw [add_div] at h₁
  linarith

theorem uniform_ratio_of_bounds (ha : 0 < a) (hc : 0 < c)
    (hb : ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ R → ∀ i : Axis, Bounds s r a C c L i) :
    UniformRatio s R := by
  intro ε he
  filter_upwards [hb,exponential_small hc (C*s) (mul_pos he ha), eventually_gt_atTop 0]
    with L h ht hl
  exact fun r hr hu i => Bounds.cancel ha hl i (h r hr hu i) he ht

theorem fixed_of_bounds (ha : 0 < a) (hc : 0 < c)
    (hb : ∀ᶠ L : ℕ in atTop, ∀ i : Axis, Bounds s r a C c L i) :
    (∀ᶠ L : ℕ in atTop, ∀ i : Axis, Bounds s r a C c L i ∧
      J L r (beta s r) i / L ≤ -(a / 2)) ∧
    ∀ i : Axis, Tendsto
      (fun L : ℕ => J L r (beta s r) i / I L r (beta s r) i) atTop (𝓝 (-1)) := by
  constructor
  · filter_upwards [hb,exponential_small hc (C*s) (half_pos ha)] with L h ht
    exact fun i => ⟨h i, Bounds.cross i (h i) ht⟩
  intro i
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hb,exponential_small hc (C*s) (mul_pos he ha), eventually_gt_atTop 0]
    with L h ht hl
  rw [Real.dist_eq,sub_neg_eq_add]
  exact Bounds.cancel ha hl i (h i) he ht

theorem WQ.fixed (h : WQ) : W3 := by
  obtain ⟨C,c,s₀,hC,hc,h₀,ht⟩ := h
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨R,a,hR,ha,hb,_,ho⟩ := ht s hs
  exact ⟨R,hR, fun r hr hu => ⟨ho r hr hu,a,C,c,ha,hC,hc,
    fixed_of_bounds ha hc (hb.mono fun L h => h r hr hu)⟩⟩

theorem joint_upper :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R : ℝ, 0 < R ∧
      (∀ r : ℝ, 0 < r → r ≤ R → ∀ U : ℝ, 0 < U → Coexist U s r) ∧
      ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ R → ∀ i : Axis,
        0 ≤ (I L r (beta s r) i + J L r (beta s r) i) / L ∧
        (I L r (beta s r) i + J L r (beta s r) i) / L ≤
          (4 * Catalogue.comparison) * s * Real.exp (-(1:ℝ) * L) := by
  obtain ⟨s₀,h₀,ht⟩ := (separation3D : Separation3D)
  refine ⟨max s₀ 2048,h₀.trans_le (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨hl,hb⟩ := max_le_iff.mp hs
  obtain ⟨R,hR,ho⟩ := ht s hl
  refine ⟨min R strength,lt_min hR strength_pos, fun r hr hu U hU =>
    coexist_of_old hU hr (h₀.trans_le hl) (ho r hr (le_min_iff.mp hu).1),?_⟩
  exact (uniform_total hb).mono fun L h r hr hu => h r hr (le_min_iff.mp hu).2

theorem uniform_reduction :
    WQ ↔ ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R a : ℝ, 0 < R ∧ 0 < a ∧
      ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ R → ∀ i : Axis, a ≤ I L r (beta s r) i / L := by
  constructor
  · rintro ⟨C,c,s₀,_,_,h₀,ht⟩
    refine ⟨s₀,h₀,fun s hs => ?_⟩
    obtain ⟨R,a,hR,ha,hb,_⟩ := ht s hs
    exact ⟨R,a,hR,ha,hb.mono fun L h r hr hu i => (h r hr hu i).1⟩
  rintro ⟨s₁,h₁,hl⟩
  obtain ⟨s₀,h₀,ht⟩ := joint_upper
  refine ⟨4 * Catalogue.comparison,1,max s₀ s₁,mul_pos (by norm_num) Catalogue.comparison_pos,
    zero_lt_one,h₀.trans_le (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨R,hR,ho,hu⟩ := ht s (max_le_iff.mp hs).1
  obtain ⟨S,a,hS,ha,hi⟩ := hl s (max_le_iff.mp hs).2
  have hb : ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ min R S →
      ∀ i : Axis, Bounds s r a (4 * Catalogue.comparison) 1 L i := by
    filter_upwards [hu,hi] with L h h'
    exact fun r hr he i => ⟨h' r hr (le_min_iff.mp he).2 i, h r hr (le_min_iff.mp he).1 i⟩
  exact ⟨min R S,a,lt_min hR hS,ha,hb,uniform_ratio_of_bounds ha zero_lt_one hb,
    fun r hr he => ho r hr (le_min_iff.mp he).1⟩

theorem fixed_reduction :
    W3 ↔ ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R : ℝ, 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∃ a : ℝ, 0 < a ∧
      ∀ᶠ L : ℕ in atTop, ∀ i : Axis, a ≤ I L r (beta s r) i / L := by
  constructor
  · rintro ⟨s₀,h₀,ht⟩
    refine ⟨s₀,h₀,fun s hs => ?_⟩
    obtain ⟨R,hR,ho⟩ := ht s hs
    refine ⟨R,hR,fun r hr hu => ?_⟩
    obtain ⟨a,C,c,ha,_,_,hb,_⟩ := (ho r hr hu).2
    exact ⟨a,ha,hb.mono fun L h i => (h i).1.1⟩
  rintro ⟨s₁,h₁,hl⟩
  obtain ⟨s₀,h₀,ht⟩ := joint_upper
  refine ⟨max s₀ s₁,h₀.trans_le (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨R,hR,ho,hu⟩ := ht s (max_le_iff.mp hs).1
  obtain ⟨S,hS,hi⟩ := hl s (max_le_iff.mp hs).2
  refine ⟨min R S,lt_min hR hS,fun r hr he => ?_⟩
  obtain ⟨a,ha,hb⟩ := hi r hr (le_min_iff.mp he).2
  refine ⟨ho r hr (le_min_iff.mp he).1,a,4 * Catalogue.comparison,1,ha,
    mul_pos (by norm_num) Catalogue.comparison_pos,zero_lt_one,
    fixed_of_bounds ha zero_lt_one ?_⟩
  filter_upwards [hu,hb] with L h h'
  exact fun i => ⟨h' i, h r hr (le_min_iff.mp he).1 i⟩

end Mott.Wind
