module

public import Mott.Bell

/-! # A uniformly controlled mark rate for each oriented edge and usable layer -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}


def delaySum (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin k, Real.exp (-t * ((i.val+1:ℕ):ℝ))

theorem delay_balance (k : ℕ) (t : ℝ) :
    (Real.exp t - 1) * delaySum k t = 1 - Real.exp (-t * k) := by
  induction k with
  | zero => simp [delaySum]
  | succ k ih =>
    have hh : delaySum (k+1) t = delaySum k t + Real.exp (-t * ((k+1:ℕ):ℝ)) := by
      rw [delaySum,Fin.sum_univ_castSucc]; rfl
    rw [hh,mul_add,ih,sub_mul,← Real.exp_add,one_mul]
    rw [show t + -t * ((k+1:ℕ):ℝ) = -t * k by push_cast; ring]
    ring

theorem delay_bounds {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hk : 1 ≤ t*k) :
    1/4 ≤ t * delaySum k t ∧ t * delaySum k t ≤ 1 := by
  have h₁ : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have h₂ : Real.exp t - 1 ≤ 2*t := by
    have ha : 1/2 ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hb : Real.exp t ≤ 2 := by
      rw [Real.exp_neg,inv_eq_one_div] at ha
      linarith [(le_div_iff₀ (Real.exp_pos t)).mp ha]
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
    nlinarith [mul_le_mul_of_nonneg_left hb ht]
  have h₃ : Real.exp (-t*k) ≤ 1/2 := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (t*k)])
  have h₄ : 0 ≤ delaySum k t := sum_nonneg fun i _ => (Real.exp_pos _).le
  have he := delay_balance k t
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₂ h₄]
  · linarith [mul_le_mul_of_nonneg_right h₁ h₄,Real.exp_pos (-t*k)]

def bellRate (n d : ℕ) (r w : ℝ) :=
  ∑ u : Detail n d, Trip.price r (w / ((n+1:ℕ):ℝ)) (u.2.1.val + 1)

theorem bellRate_eq (n d : ℕ) (r w : ℝ) :
    let t := w / ((n+1:ℕ):ℝ)
    bellRate n d r w = 2 * w * r^2 * (t * delaySum (d*(n+1)) t) := by
  intro t
  simp only [bellRate,Fintype.sum_prod_type,Trip.price,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,← sum_mul]
  change ((n+1:ℕ):ℝ) * (2 * delaySum (d*(n+1)) t) * (t*r)^2 = _
  have he : (((n+1:ℕ):ℝ) * t) = w := mul_div_cancel₀ _ (by positivity)
  calc
    _ = 2 * (((n+1:ℕ):ℝ) * t) * r^2 * (t * delaySum (d*(n+1)) t) := by ring
    _ = _ := by rw [he]

theorem bellRate_bounds (hw : 512 ≤ w) (hw' : w ≤ 1024) (r : ℝ)
    (hn : 2048 ≤ n+1) (hd : 1 ≤ d) :
    w*r^2/2 ≤ bellRate n d r w ∧ bellRate n d r w ≤ 2*w*r^2 := by
  let t := w / ((n+1:ℕ):ℝ)
  have hn' : (2048:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht' : t ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).mpr (by linarith)
  have hk : 1 ≤ t * ((d*(n+1):ℕ):ℝ) := by
    rw [Nat.cast_mul,mul_left_comm,div_mul_cancel₀ _ (by positivity)]
    exact one_le_mul_of_one_le_of_one_le hd' (by linarith only [hw])
  have he := delay_bounds ht ht' hk
  rw [bellRate_eq]
  have ha : 0 ≤ 2*w*r^2 := mul_nonneg (by linarith) (sq_nonneg _)
  change _ ≤ 2*w*r^2 * (t * delaySum _ t) ∧ 2*w*r^2 * (t * delaySum _ t) ≤ _
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left he.1 ha],by linarith only [mul_le_mul_of_nonneg_left he.2 ha]⟩

omit [NeZero K] in
theorem ring_rate_sum (hk : 2 ≤ K) (hL : 3 ≤ L) (e : Edge L) (hj : room d j)
    (n : ℕ) (r w h : ℝ) :
    ∑ u : Detail n d, localRate r w h (ringFilm hk e j u) = bellRate n d r w :=
  sum_congr rfl fun u _ => ring_rate hk hL e hj u r w h

end Mott
