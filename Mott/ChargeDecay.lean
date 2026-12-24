module

public import Mott.StiffDecay
public import Mott.Curvature

/-! # Exponential one-body and stiffness bounds, with the physical normalization
The finite exceptional volumes are absorbed into the same constant. -/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h a : ℝ}


def ChargeAt (r β : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
    0 < Z L r β ∧
    (∀ x y : Site L, |G r β x y| ≤ C * Real.exp (-c * (separation x y : ℝ))) ∧
    (∀ i : Axis, 0 ≤ stiffness L r β i ∧
      stiffness L r β i ≤ C * Real.exp (-c * L) ∧
      stiffness L r β i = (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3)

theorem bounded_initial {X : ℕ → Type} [∀ L, Finite (X L)] (f : ∀ L, X L → ℝ)
    (M : ℕ) : ∃ C : ℝ, ∀ L < M, ∀ x, f L x ≤ C := by
  induction M with
  | zero => exact ⟨0,by intro L h; omega⟩
  | succ M ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := (Set.finite_range (f M)).bddAbove
    refine ⟨max C D,fun L hL x => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hL) with h|rfl
    · exact (hC L h x).trans (le_max_left _ _)
    · exact (hD ⟨x,rfl⟩).trans (le_max_right _ _)

theorem charge_layers (m : ℕ) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w) (hw : 512 ≤ w) :
    ChargeAt r (((m+1:ℕ):ℝ)*w) := by
  let β := ((m+1:ℕ):ℝ)*w
  have hw' : 0 < w := by linarith
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((large_eventually m β).and
    (eventually_ge_atTop (48*(m+1))))
  obtain ⟨D,hD⟩ := bounded_initial (X := fun L => Site L × Site L)
    (fun L p => |G r β p.1 p.2| / Real.exp (-(separation p.1 p.2 : ℝ))) M
  obtain ⟨E,hE⟩ := bounded_initial (X := fun _ => Axis)
    (fun L i => stiffness L r β i / Real.exp (-(L:ℝ))) M
  let C := max (max D E) (max (2 * compareCost m β) (4 * compareCost m β / β))
  have hC1 : 2 * compareCost m β ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 4 * compareCost m β / β ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hD' : D ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hE' : E ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C,1,(mul_pos (by norm_num) (compareCost_pos m β)).trans_le hC1,zero_lt_one,
    fun L hL => ⟨Z_pos _ hr hb.le,fun x y => ?_,fun i =>
      ⟨stiffness_nonneg _ hr hb.le i,?_,stiffness_curvature (by omega) hr hb.le i⟩⟩⟩
  · rw [neg_mul,one_mul]
    rcases lt_or_ge L M with hlt|hge
    · exact (div_le_iff₀ (Real.exp_pos _)).mp ((hD _ hlt (x,y)).trans hD')
    exact (large_G hL hr hr' hw (hM L hge).1 x y).trans
      (mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le)
  · rw [neg_mul,one_mul]
    rcases lt_or_ge L M with hlt|hge
    · exact (div_le_iff₀ (Real.exp_pos _)).mp ((hE _ hlt i).trans hE')
    exact (large_stiffness hL (hM L hge).2 hr hr' hw (hM L hge).1 i).trans
      (mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le)

theorem choose_layers {B β : ℝ} (hB : 0 < B) (hβ : B ≤ β) :
    ∃ m : ℕ, ∃ w : ℝ, B ≤ w ∧ w ≤ 2*B ∧ β = ((m+1:ℕ):ℝ)*w := by
  have h : 1 ≤ β / B := (one_le_div hB).mpr hβ
  have hn : 1 ≤ ⌊β / B⌋₊ := Nat.le_floor (by simpa using h)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show ⌊β / B⌋₊ ≠ 0 by omega)
  have hf := Nat.floor_le (show 0 ≤ β / B by linarith)
  have hg := Nat.lt_floor_add_one (β / B)
  rw [hm] at hf hg
  have hl : 1 ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
  refine ⟨m,β / ((m+1:ℕ):ℝ),?_,?_,(mul_div_cancel₀ _ (by positivity)).symm⟩
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hB).mp hf
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hB).mp hg]

def weakRadius (s B : ℝ) := min (rateRadius (2*B)) (min 1 (s/(2*B)))

theorem weakRadius_pos {s B : ℝ} (hs : 0 < s) (hB : 0 < B) : 0 < weakRadius s B :=
  lt_min (rateRadius_pos _) (lt_min one_pos (by positivity))

theorem weakWindow {s B : ℝ} (hB : 0 < B) (hr : 0 < r) (hr' : r ≤ weakRadius s B) :
    ∃ m : ℕ, ∃ w : ℝ, B ≤ w ∧ w ≤ 2*B ∧ r ≤ rateRadius w ∧
      beta s r = ((m+1:ℕ):ℝ)*w := by
  obtain ⟨hd,h1,hs⟩ := le_min_iff.mp hr' |>.imp_right le_min_iff.mp
  have hb : B ≤ beta s r := by
    rw [beta,le_div_iff₀ (by positivity)]
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2*B)).mp hs,
      mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) hB.le]
  obtain ⟨m,w,h,h',he⟩ := choose_layers hB hb
  refine ⟨m,w,h,h',hd.trans ?_,he⟩
  unfold rateRadius
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem low_charge {s B : ℝ} (hB : 512 ≤ B) (hr : 0 < r) (hr' : r ≤ weakRadius s B) :
    ChargeAt r (beta s r) := by
  obtain ⟨m,w,hw,_,ht,he⟩ := weakWindow (by linarith : 0 < B) hr hr'
  rw [he]
  exact charge_layers m hr.le ht (hB.trans hw)

end Mott
