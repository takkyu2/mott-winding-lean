module

public import Mott.Slice
public import Mott.Target
public import Mott.ChargeDecay

/-! # From the surplus of local collisions over returns to the physical pair fraction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott

variable {N L : ℕ} {a r β c d m : ℝ}

def gain {α : Type} [Finite α] [DecidableEq α] (m : ℝ) (f : Perm α) (T E : Finset α) :=
  collisions f T - m * returns f (T ∪ E) T

theorem gain_bound {α Ω : Type} [Finite α] [DecidableEq α] {τ : Wiring N}
    {u : Fin N ↪ α} {f : Perm α} {E : Finset α} {draw : Ω → Finset α} (P : Weighted Ω)
    (hs : SectionOf f τ u) (hn : 2 ≤ N) (hc : 0 ≤ c) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hu : ∀ x ∈ P.dom, draw x ⊆ univ.image u)
    (hp : ∀ i, P.event (fun x => u i ∈ draw x) * N ≤ c * m)
    (hk : ∀ x ∈ P.dom, ((draw x).card : ℝ) ≤ m)
    (he : (E.card : ℝ) ≤ d * m) (ha : 0 < a) :
    2*a * P.eval (fun x => gain m f (draw x) E) ≤
      (c*d*m^2) * (pair τ + 1 / (N:ℝ) + a^2) := by
  have hh := P.reservoir hs (by omega) hc hm hu hp hk he
  have h : P.eval (fun x => gain m f (draw x) E) ≤ (c*d*m^2) * largest τ := by
    simp only [gain,Weighted.eval_sub,Weighted.eval_mul]
    linarith
  have ht : 2*a * largest τ ≤ pair τ + 1 / (N:ℝ) + a^2 := by
    nlinarith [sq_nonneg (a - largest τ),largest_bound hn τ]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*a)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem gain_pair {Ω : Type} (P : Weighted Ω) {g f : Ω → ℝ} {b : ℝ}
    (ht : P.total = 1) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ P.dom, 2*a * g x ≤ b * (f x + 1 / (N:ℝ) + a^2))
    (hl : b * a ≤ P.eval g) :
    a^2 ≤ P.eval f + 1 / (N:ℝ) := by
  have he := P.eval_mono h
  rw [Weighted.eval_mul,Weighted.eval_mul,Weighted.eval_add,Weighted.eval_add,
    Weighted.eval_const,Weighted.eval_const,ht,mul_one,mul_one] at he
  have hh := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*a)).trans he
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith

theorem pair_le_one (hn : 2 ≤ N) (τ : Wiring N) : pair τ ≤ 1 := by
  have hp : (1:ℝ) < N := by exact_mod_cast hn
  have he : tag τ ≤ N := by
    rw [tag,div_le_iff₀ (by linarith : (0:ℝ) < N)]
    calc
      _ ≤ ∑ _ : Fin N, (N:ℝ) := sum_le_sum fun i _ => by
        exact_mod_cast (card_le_univ (orbit τ i)).trans_eq (Fintype.card_fin _)
      _ = _ := by simp
  rw [tag_eq hn] at he
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp)).mp
  linarith

theorem pair_unit (hL : 3 ≤ L) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    P₂ L r β ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hu := prob_nonneg (L := L) hr hb
  have hs := prob_total L hr hb
  constructor
  · exact sum_nonneg fun σ _ => mul_nonneg (hu σ) (pair_nonneg hn σ)
  refine le_trans ?_ hs.le
  exact sum_le_sum fun σ _ => mul_le_of_le_one_right (hu σ) (pair_le_one hn σ)

theorem mesh_pair_lower {M : ℕ} {w h : ℝ} (hL : 3 ≤ L) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (he : ∀ᶠ n : ℕ in atTop, a^2 ≤
      pairTrace (cubicMesh L M n r h w) / symTrace (cubicMesh L M n r h w) +
        1 / ((L^3:ℕ):ℝ)) :
    a^2 ≤ P₂ L r (M*w) + 1 / ((L^3:ℕ):ℝ) :=
  le_of_tendsto_of_tendsto tendsto_const_nhds
    ((mesh_P₂ (by omega : 0 < L) M r h w hr hw).add tendsto_const_nhds) he

theorem positive_pair_limit (hr : 0 ≤ r) (hb : 0 ≤ β) (ha : 0 < a)
    (he : ∀ᶠ L : ℕ in atTop, a^2 ≤ P₂ L r β + 1 / ((L^3:ℕ):ℝ)) :
    0 < liminf (fun L : ℕ => P₂ L r β) atTop := by
  have hh : Tendsto (fun L : ℕ => 1 / ((L^3:ℕ):ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_pow,one_div]
    exact (tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hpos : 0 < a^2/2 := by positivity
  apply hpos.trans_le
  apply le_liminf_of_le
  · apply IsBoundedUnder.isCoboundedUnder_ge
    exact ⟨1,(eventually_ge_atTop (3:ℕ)).mono fun L hL => (pair_unit hL hr hb).2⟩
  filter_upwards [he,hh.eventually (gt_mem_nhds hpos)] with L hL hs
  linarith

end Mott
