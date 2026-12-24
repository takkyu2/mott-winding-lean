module

public import Winding.PathFind

/-! # Charging short routes to a single centre at the right scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L g u z b k n r m a l : ℕ} {ℓ : Layout H} {X Y Z x y : Point}
  {U V W : Finset Point} {I I' : Finset ℕ} {f : ℕ → Point} {A E : Point → Prop}
  {i j : ℕ} {θ : ℝ}

open Chime Passage Road
variable [NeZero L] {v : ℕ → Site L} {q : Site L → ℕ} {d₀ : Axis} {δ s t₀ : Site L}
variable {A₀ E₀ : ℕ → Point → Prop}


omit [NeZero L] in
theorem bracket (hn : 0 < n) (hm : n < chunk b k) :
    ∃ j < k, chunk b j ≤ n ∧ n < chunk b (j+1) := by
  induction k with
  | zero => rw [chunk_zero] at hm; omega
  | succ k ih =>
    rcases lt_or_ge n (chunk b k) with h|h
    · obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j,by omega,he⟩
    exact ⟨k,Nat.lt_succ_self _,h,hm⟩

theorem charge_centre (h : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2) (hw : Sight ℓ d₀ q A₀ E₀)
    (hv : Reduced (jump ℓ d₀) v n) (ht : 8*toll q v n < n) :
    n < chunk ℓ.b ℓ.n ∧ ∃ t ≤ chartCount ℓ.b, ∃ j < ℓ.n, n < chunk ℓ.b (j+1) ∧
      ∃ X ∈ failures ℓ j (A₀ t) ∪ failures ℓ j (E₀ t),
        Near (8*chunk ℓ.b (j+1)+3) (home H (sh L ℓ d₀ t) (v 0)) X := by
  have hm : n < chunk ℓ.b ℓ.n := by
    by_contra! he
    obtain ⟨_,_,_,h₁,h₂,_⟩ := find_bad h ho hw hv ht le_rfl he
    omega
  obtain ⟨k,hk,ha,hb⟩ := bracket (by omega) hm
  obtain ⟨t,ht,j,hj,hj',X,hx,he⟩ := find_bad h ho hw hv ht hk.le ha
  have hh : n < chunk ℓ.b (j+1) := hb.trans_le (chunk_mono ℓ.base_pos (Nat.succ_le_succ hj))
  exact ⟨hm,t,ht,j,hj',hh,X,hx,(he hm.le).mono (by omega)⟩

def fee (H m : ℕ) (δ : Site L) (X : Point) (s : Site L) :=
  (m:ℝ) * flag (Near (8*m+3) (home H δ s) X)

def totalFee (ℓ : Layout H) (d₀ : Axis) (A₀ E₀ : ℕ → Point → Prop) (s : Site L) :=
  ∑ t ∈ range (chartCount ℓ.b+1), ∑ j ∈ range ℓ.n,
    ∑ X ∈ failures ℓ j (A₀ t) ∪ failures ℓ j (E₀ t), fee H (chunk ℓ.b (j+1)) (sh L ℓ d₀ t) X s

omit [NeZero L] in
theorem fee_nonneg (H m : ℕ) (δ : Site L) (X : Point) (s : Site L) : 0 ≤ fee H m δ X s :=
  mul_nonneg (Nat.cast_nonneg _) (flag_nonneg _)

omit [NeZero L] in
theorem one_allowance (h : Climb ℓ g u z L) :
    (chunk ℓ.b ℓ.n:ℝ) ≤ Road.allowance ℓ := by
  have hh := ℓ.width
  rw [Road.allowance,le_div_iff₀ (by positivity)]
  have he : chunk ℓ.b ℓ.n * (1024*H) ≤ stepSize ℓ := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 16384))).trans
      (short_room h)
  exact_mod_cast he

theorem fee_bound (h : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2) (hw : Sight ℓ d₀ q A₀ E₀)
    (hv : Reduced (jump ℓ d₀) v n) :
    (n:ℝ)/8 ≤ (toll q v n:ℝ) + min (Road.allowance ℓ) (totalFee ℓ d₀ A₀ E₀ (v 0)) := by
  rcases lt_or_ge (8*toll q v n) n with ht|ht
  · obtain ⟨hm,t,ht,j,hj,hh,X,hx,he⟩ := charge_centre h ho hw hv ht
    refine le_trans (show (n:ℝ)/8 ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
      (le_add_of_nonneg_of_le (Nat.cast_nonneg _) (le_min ?_ ?_))
    · exact (Nat.cast_le.mpr hm.le).trans (one_allowance h)
    unfold totalFee
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => fee_nonneg ..) (mem_range.mpr (Nat.lt_succ_of_le ht)))
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => fee_nonneg ..)
      (mem_range.mpr hj))
    refine le_trans ?_ (single_le_sum (fun _ _ => fee_nonneg ..) hx)
    rw [fee,flag_one he,mul_one]
    exact Nat.cast_le.mpr hh.le
  refine le_add_of_le_of_nonneg ?_ (le_min (Road.allowed ℓ) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => fee_nonneg ..))
  rw [div_le_iff₀ (by norm_num),mul_comm]
  exact_mod_cast ht

end Mott.Wind.Plots
