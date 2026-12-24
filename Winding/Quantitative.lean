module

public import Winding.Direct
public import Winding.Uniform

/-! # Quantitative cancellation and the probability of a macroscopic cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C : ℝ}

theorem ratio_interval {x y w l : ℝ} (ha : 0 < a) (hl : 1 ≤ l) (hx : a ≤ x/l)
    (hy : 0 ≤ x+y) (hu : x+y ≤ w) (ht : w < a/2) :
    a*l ≤ x ∧ y/l ≤ -(a/2) ∧ 0 ≤ y/x+1 ∧ y/x+1 ≤ w/(a*l) := by
  have hp := zero_lt_one.trans_le hl
  have h := (le_div_iff₀ hp).mp hx
  have he := (mul_pos ha hp).trans_le h
  have hd : y/x + 1 = (x+y)/x := by rw [add_div,div_self he.ne',add_comm]
  rw [hd]
  refine ⟨h,?_,div_nonneg hy he.le,(div_le_div_of_nonneg_right hu he.le).trans
    (div_le_div_of_nonneg_left (hy.trans hu) (mul_pos ha hp) h)⟩
  have hg := (div_le_self hy hl).trans (hu.trans ht.le)
  rw [add_div] at hg
  linarith only [hg,hx]

variable {g : ℝ}

theorem joint_volume (hs : 2048 ≤ s) (hr : 0 < r) (hu : r ≤ strength)
    (hL : 3 ≤ L) (hm : 48*(s/strength^2) ≤ (L:ℝ))
    (ha : 0 < a) (ht : (4*Catalogue.comparison) * Real.exp (-(L:ℝ)) < a/2)
    (hd : 0 < d) (hd' : d ≤ 1) (hgd : d ≤ g^2/4) (hn : 1 / ((L^3:ℕ):ℝ) ≤ d)
    (hp : g^2 ≤ P₂ L r (beta s r) + 1 / ((L^3:ℕ):ℝ))
    (hw : ∀ i, a ≤ I L r (beta s r) i / L) :
    InVolume s r a (4*Catalogue.comparison) d L := by
  have hb := (beta_pos (by linarith only [hs] : 0 < s) hr).le
  have hg := giant_bound hL hr.le hb hd.le hd'
  have he := giant_sum L hr.le hb d
  refine ⟨by linarith only [hgd,hn,hp,hd],he.summable.hasSum,
    by linarith only [hgd,hn,hp,hd,hg],fun i => ?_⟩
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨h₁,h₂⟩ := total_point hs hr hu hL hm i
  obtain ⟨h₃,h₄⟩ := ratio_interval ha hl (hw i) h₁ h₂ ht
  exact ⟨h₃,h₁,h₂,h₄⟩

theorem quantitative : Spec.Uniform := by
  obtain ⟨s₁,_,hw⟩ := ScaleChoice.uniform_lower
  obtain ⟨s₂,_,hb⟩ := joint_upper
  let C := 4 * Catalogue.comparison
  have hC : 0 < C := mul_pos (by norm_num) Catalogue.comparison_pos
  refine ⟨C,max 2048 (max s₁ s₂),hC,le_max_left _ _,fun s hs => ?_⟩
  obtain ⟨hs₀,hs'⟩ := max_le_iff.mp hs
  obtain ⟨R,a,g,hR,ha,hg,hv⟩ := hw s (max_le_iff.mp hs').1
  obtain ⟨R',hR',ho,ht⟩ := hb s (max_le_iff.mp hs').2
  let d := min 1 (g^2/4)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hn : Tendsto (fun L : ℕ => 1 / ((L^3:ℕ):ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_pow,one_div]
    exact (tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  obtain ⟨N,hN⟩ := exists_nat_ge (48*(s/strength^2))
  let ρ := min R (min R' strength)
  have hq (r) (hu : r ≤ ρ) : r ≤ R ∧ r ≤ R' ∧ r ≤ strength :=
    ⟨(le_min_iff.mp hu).1,le_min_iff.mp (le_min_iff.mp hu).2⟩
  have hx : ∀ᶠ L : ℕ in atTop, 3 ≤ L ∧
      ∀ r : ℝ, 0 < r → r ≤ ρ → InVolume s r a C d L := by
    filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop N,
      hn.eventually (gt_mem_nhds hd),exponential_small zero_lt_one C (half_pos ha),hv]
      with L hL hl hsmall he h
    rw [neg_mul,one_mul] at he
    refine ⟨hL,fun r hr hu => ?_⟩
    obtain ⟨h₁,h₂⟩ := h r hr (hq r hu).1
    exact joint_volume hs₀ hr (hq r hu).2.2 hL (hN.trans (Nat.cast_le.mpr hl)) ha he hd
      (min_le_left _ _) (min_le_right _ _) (le_of_lt hsmall) h₁ h₂
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp hx
  refine ⟨ρ,a,d,L₀,lt_min hR (lt_min hR' strength_pos),ha,hd,(h₀ L₀ le_rfl).1,
    fun L hL => (h₀ L hL).2,uniform_ratio_of_bounds (C := C) ha zero_lt_one ?_,
    fun r hr hu => ho r hr (hq r hu).2.1⟩
  filter_upwards [hv,ht] with L h h'
  exact fun r hr hu i => ⟨(h r hr (hq r hu).1).2 i,h' r hr (hq r hu).2.1 i⟩

end Mott.Wind
