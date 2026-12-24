module

public import Mott.Calendar
public import Mott.ChargeDecay

/-! # Elementary bounds with a fixed exchange time and many layers -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}

variable {ι : Type} {I : Finset ι} {X Y : Finset (Site L)} {W : ι → Finset (Site L)}
  {R : ℕ} {s : ℝ}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
open Thin Filter
open scoped Topology

variable {b Q V : ℕ} {q : ℝ}


structure MeshSize (s r w : ℝ) (m : ℕ) : Prop where
  time : 2048 ≤ s
  pos : 0 < r
  small : r ≤ strength
  lower : 512 ≤ w
  upper : w ≤ 1024
  length : beta s r = ((m+1:ℕ):ℝ) * w

namespace MeshSize
variable (H : MeshSize s r w m)
include H

theorem thin (hL : 3 ≤ L) (hh : |h| ≤ 3/8) : Thin L r w h :=
  ⟨hL,H.pos.le,H.small,H.lower,H.upper,hh⟩

theorem charge : ChargeAt r (beta s r) := by
  rw [H.length]
  exact charge_layers _ H.pos.le (H.small.trans (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [H.upper])) (by norm_num))) H.lower

theorem balance : ((m+1:ℕ):ℝ) * r^2 * w = s / 2 := by
  have he := H.length
  rw [beta,div_eq_iff (by have := H.pos; positivity)] at he
  linarith

theorem layers : 1 ≤ ((m+1:ℕ):ℝ)*r^2 ∧ ((m+1:ℕ):ℝ)*r^2 ≤ s := by
  have hh : 0 ≤ ((m+1:ℕ):ℝ)*r^2 := by positivity
  constructor
  · linarith [H.time,H.balance,mul_le_mul_of_nonneg_left H.upper hh]
  linarith [H.time,H.balance,mul_le_mul_of_nonneg_left H.lower hh]

theorem tail : Real.exp (-((m+1:ℕ):ℝ)) ≤ 4*r^2*r^2 := by
  let M := ((m+1:ℕ):ℝ)
  have ht : Real.exp (-(M/2)) ≤ 2*r^2 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    have hh : M/2 ≤ Real.exp (M/2) := by linarith [Real.add_one_le_exp (M/2)]
    have he : 1 ≤ M*r^2 := H.layers.1
    linarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg r)]
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le ht 2
  rw [sq,← Real.exp_add,show -(M/2) + -(M/2) = -M by ring] at hh
  exact hh.trans_eq (by ring)

def densityCap (r : ℝ) := (4*r^2*r^2 + (r/strength)^2) / 2048

def tailCap (s r : ℝ) (d : ℕ) :=
  (s*(4*r^2) + s*(r/strength^3) + s*(1/strength^2 * Real.exp (-(d:ℝ)))) / 2048

def strayCap (s r : ℝ) (d b : ℕ) :=
  tailCap s r d + (b * (7:ℝ) * densityCap r + 12*(1024*r)^2*Real.exp 2)

theorem density : intensity m r ≤ densityCap r := by
  unfold intensity densityCap
  linarith only [H.tail]

theorem tail_rate (d : ℕ) :
    ((m+1:ℕ):ℝ) * residual m d r ≤ tailCap s r d := by
  let M := ((m+1:ℕ):ℝ)
  have hr := H.pos
  have hu := strength_pos
  have ha : M * Real.exp (-M) ≤ s*(4*r^2) := calc
    _ ≤ M * (4*r^2*r^2) := mul_le_mul_of_nonneg_left H.tail (by unfold M; positivity)
    _ = (M*r^2) * (4*r^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right H.layers.2 (by positivity)
  have hb : M * (r/strength)^3 ≤ s*(r/strength^3) := calc
    _ = (M*r^2)*(r/strength^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right H.layers.2 (by positivity)
  have hc : M * ((r/strength)^2 * Real.exp (-(d:ℝ))) ≤
      s*(1/strength^2 * Real.exp (-(d:ℝ))) := calc
    _ = (M*r^2)*(1/strength^2 * Real.exp (-(d:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right H.layers.2 (by positivity)
  unfold Thin.residual tailCap
  rw [← mul_div_assoc,mul_add,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add ha hb) hc) (by norm_num)

theorem strays (hn : m ≤ n) (d : ℕ) {k : ℕ} (hb : k ≤ b) :
    omitted m n d k r w ≤ strayCap s r d b := by
  have h1 : ((m+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  have hr := H.pos
  have hw : 0 ≤ w := by linarith [H.lower]
  have hb' : (k:ℝ) * 7 ≤ (b:ℝ)*7 := by exact_mod_cast Nat.mul_le_mul_right 7 hb
  refine add_le_add (H.tail_rate d) (add_le_add
    (mul_le_mul hb' H.density (by unfold intensity; positivity) (by positivity)) ?_)
  rw [div_le_iff₀ (by positivity)]
  have hh := mul_le_mul h1 (pow_le_pow_left₀ (mul_nonneg hw hr.le)
    (mul_le_mul_of_nonneg_right H.upper hr.le) 2) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos 2).le]

theorem bell_estimate (hn : 2048 ≤ n+1) (hd : 1 ≤ d) :
    0 ≤ bellRate n d r w ∧ bellRate n d r w ≤ 2048*r^2 := by
  have he := bellRate_bounds H.lower H.upper r hn hd
  have hw : 0 ≤ w := by linarith [H.lower]
  exact ⟨(by positivity : 0 ≤ w*r^2/2).trans he.1,
    he.2.trans (mul_le_mul_of_nonneg_right (by linarith [H.upper]) (sq_nonneg _))⟩

end MeshSize
end Mott
