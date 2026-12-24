module

public import Winding.ShellSample

/-! # Controlling adjacent averages at the top of a local trace estimate -/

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

theorem around (hx : Near 1 p x) (hv : 0 ≤ v)
    (he : ∀ y z i, Near 1 p y → Near 1 p z → Adj i y z → |f y-f z| ≤ v) :
    |f p-f x| ≤ 3*v := by
  let a (S : Finset Axis) : Point := fun i => if i ∈ S then x i else p i
  have ha (S : Finset Axis) : Near 1 p (a S) := by
    intro i
    dsimp only [a]
    split
    · exact hx i
    exact Near.refl 1 p i
  have step (S : Finset Axis) (i) (hi : i ∉ S) : |f (a S) - f (a (insert i S))| ≤ v := by
    have hd (j) (hj : j ≠ i) : a S j = a (insert i S) j := by simp [a,hj]
    have h₁ : a S i = p i := ite_eq_right hi
    have h₂ : a (insert i S) i = x i := ite_eq_left (mem_insert_self _ _)
    have hh := hx i
    rcases lt_trichotomy (p i) (x i) with h|h|h
    · exact he _ _ i (ha _) (ha _) ⟨hd,by omega⟩
    · have eq : a S = a (insert i S) :=
        funext fun j => if hj : j = i then hj ▸ (h₁.trans (h.trans h₂.symm)) else hd j hj
      simpa [eq] using hv
    rw [abs_sub_comm]
    exact he _ _ i (ha _) (ha _) ⟨fun j hj => (hd j hj).symm,by omega⟩
  have reach (S : Finset Axis) : |f p - f (a S)| ≤ S.card * v := by
    induction S using Finset.induction_on with
    | empty =>
      have eq : a ∅ = p := by funext i; simp [a]
      simp [eq]
    | @insert i S hi ih =>
      refine (abs_sub_le _ (f (a S)) _).trans ((add_le_add ih (step S i hi)).trans_eq ?_)
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have eq : a univ = x := by funext i; simp [a]
  simpa [eq,Axis] using reach univ

theorem level_near (hf : Landscape b d σ F f e)
    (hc : ∀ x, Near 1 p x → F d x ∧ expense b e d x ≤ C) (hx : Near 1 p x) :
    σ^d * |levels b F f d p - levels b F f d x| ≤ 6 * Real.sqrt C := by
  have hv (z) (hz : Near 1 p z) : loadAt b e d z ≤ Real.sqrt C :=
    Real.sqrt_le_sqrt (hc z hz).2
  have hh : |σ^d * levels b F f d p - σ^d * levels b F f d x| ≤ 3*(2*Real.sqrt C) := by
    refine around (f := fun y => σ^d * levels b F f d y) hx (by positivity) ?_
    intro y z i hy hz ha
    rw [← mul_sub,abs_mul,abs_of_pos (pow_pos hf.regime.positive _),two_mul]
    exact (hf.at_level le_rfl (hc y hy).1 (hc z hz).1 ha).trans (add_le_add (hv _ hy) (hv _ hz))
  rw [← mul_sub,abs_mul,abs_of_pos (pow_pos hf.regime.positive _)] at hh
  linarith only [hh]

theorem level_near_sq (hf : Landscape b d σ F f e)
    (hc : ∀ x, Near 1 p x → F d x ∧ expense b e d x ≤ C) (hx : Near 1 p x) :
    (σ^d)^2 * (levels b F f d p - levels b F f d x)^2 ≤ 36 * C := by
  have h₀ := (expense_nonneg hf.positive b d p).trans (hc p (Near.refl _ _)).2
  have hh := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hf.regime.positive.le d) (abs_nonneg _))
    (level_near hf hc hx) 2
  rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt h₀] at hh
  norm_num at hh
  exact hh

end Mott.Wind.Shell
