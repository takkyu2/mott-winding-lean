module

public import Mott.Forest

/-! # Charging an arbitrary family of marked points with bounded multiplicity at each scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {G : ℕ → Point → Prop} {f e : Point → ℝ} {s : ℝ}

variable {U : Finset E} {a : E → Point} {K : ℝ} {o : Point}


def Sparse (b d : ℕ) (s K : ℝ) (U : Finset E) (a : E → Point) :=
  ∀ k ≤ d, ∀ y, 4^k * (((U.filter fun i => parent (b^k) (a i) = y).card:ℕ):ℝ)
    ≤ K*(s^k)^2

def Inside (b d : ℕ) (o : Point) (G : ℕ → Point → Prop) (x : Point) :=
  x ∈ tiles (b^d) o ∧ ∀ k ≤ d, G k (parent (b^k) x)

theorem Inside.bottom (h : Inside b d o G x) : G 0 x := by simpa using h.2 0 (Nat.zero_le _)

theorem Inside.top (h : Inside b d o G x) (hb : 0 < b) : G d o := by
  have h' := h.2 d le_rfl
  rwa [(mem_tiles (by positivity)).mp h.1] at h'

theorem Sparse.mono (h : Sparse b d s K U a) {V : Finset E} (hv : V ⊆ U) :
    Sparse b d s K V a := by
  intro k hk y
  exact le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hv))) (by positivity)) (h k hk y)

theorem Sparse.bottom (h : Sparse b d s K U a) (x : Point) :
    ((U.filter fun i => a i = x).card : ℝ) ≤ K := by
  simpa using h 0 (Nat.zero_le _) x

theorem tally {W : Type} [DecidableEq W] {V : Finset W}
    {g : E → W} {p : W → ℝ} {l r : ℝ}
    (hm : ∀ i ∈ U, g i ∈ V) (hh : ∀ z ∈ V, l*((U.filter fun i => g i = z).card:ℝ) ≤ r)
    (hp : ∀ z ∈ V, 0 ≤ p z) :
    l * (∑ i ∈ U, p (g i)) ≤ r * ∑ z ∈ V, p z := by
  rw [← sum_fiberwise_of_maps_to hm,mul_sum,mul_sum]
  refine sum_le_sum fun z hz => ?_
  have he : (∑ i ∈ U.filter (fun i => g i = z), p (g i)) =
      ∑ _ ∈ U.filter (fun i => g i = z), p z :=
    sum_congr rfl fun i hi => congrArg p (mem_filter.mp hi).2
  rw [he,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh z hz) (hp z hz)

theorem Sparse.energy (h : Sparse b d s K U a) (hb : 0 < b)
    (ha : ∀ i ∈ U, a i ∈ tiles (b^d) o) (he : ∀ x, 0 ≤ e x) (hk : k ≤ d) :
    4^k * (∑ i ∈ U, expense b e k (parent (b^k) (a i))) ≤
      K*(s^k)^2 * expense b e d o := by
  have hh := tally (p := expense b e k)
    (fun i hi => tiles_up hb hk (ha i hi)) (fun y _ => h k hk y)
    (fun _ _ => expense_nonneg he _ _ _)
  exact hh.trans_eq (congrArg (_ * ·) (partition_up hb hk o e).symm)

def valueAt (b : ℕ) (G : ℕ → Point → Prop) (f : Point → ℝ) (k : ℕ) (x : Point) :=
  levels b G f k (parent (b^k) x)

theorem step_sq (h : Regularity b G f e s k) (hr : Regime b s)
    (ha : Layered b d G) (hk : k < d)
    (he : ∀ z, 0 ≤ e z) (hx : Inside b d o G x) :
    (s^k)^2 * (valueAt b G f k x - valueAt b G f (k+1) x)^2 ≤
      (16*b:ℝ)^2 * expense b e (k+1) (parent (b^(k+1)) x) := by
  have hb : 0 < b := lt_of_lt_of_le (by decide) hr.wide
  let y := parent (b^k) x
  have hp := hx.2 (k+1) hk
  have hu : G k (child b (parent b y) (digit hb y)) := by
    rw [child_parent]; exact hx.2 k hk.le
  rw [parent_succ] at hp
  have hh := Regularity.difference h hr ha hk he hp hu
  rw [child_parent] at hh
  have hs := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr.positive.le _) (abs_nonneg _)) hh 2
  rw [mul_pow,sq_abs,mul_pow (16*(b:ℝ)),loadAt,Real.sq_sqrt (expense_nonneg he _ _ _)] at hs
  unfold valueAt
  rw [parent_succ]
  exact hs

end BoxGrid
end Mott
