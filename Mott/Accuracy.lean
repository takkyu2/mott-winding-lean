module

public import Mott.MeshSize

/-! # Taking the lifetime allowance first and the positive rate interval second -/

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

open MeshSize

def loadCap (V : ℕ) := (V:ℝ)*12*2048

def banCost (s r : ℝ) (V d : ℕ) :=
  ((((d+1)*18:ℕ):ℝ) * densityCap r) * (s * loadCap V)

def collisionCost (s r q : ℝ) (V : ℕ) :=
  Real.exp (2*q) * (s * (loadCap V)^2 * r^2)

def strayCost (s r q : ℝ) (V d b : ℕ) :=
  Real.exp (2*q) * ((V:ℝ)*strayCap s r d b)

structure Accuracy (s r q : ℝ) (V d b : ℕ) : Prop where
  dilute : loadCap V * r^2 ≤ 1
  small : r ≤ strength
  ban : banCost s r V d ≤ 1
  collide : collisionCost s r q V ≤ 1/2
  stray : strayCost s r q V d b ≤ 1

theorem interval_of_nhds {f : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), f t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε → f t := by
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ/2,by positivity,fun t ht he => hδ ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos ht]
  linarith

theorem accuracy_lifetime (s q : ℝ) (V : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ b, strayCost s 0 q V d b < 1 := by
  let z := Real.exp (2*q) * (V:ℝ) * (s/strength^2) / 2048
  obtain ⟨d,hd⟩ := exists_nat_gt (max 1 z)
  have h1 : (1:ℝ) < d := (le_max_left _ _).trans_lt hd
  refine ⟨d,by exact_mod_cast h1.le,fun b => ?_⟩
  have he : strayCost s 0 q V d b = z * Real.exp (-(d:ℝ)) := by
    unfold strayCost strayCap tailCap densityCap z
    ring
  rw [he,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul]
  have h₀ := (le_max_right _ _).trans_lt hd
  linarith [Real.add_one_le_exp (d:ℝ)]

theorem accuracy_interval (s q : ℝ) (V : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ b, ∃ ε : ℝ, 0 < ε ∧
      ∀ r, 0 < r → r ≤ ε → Accuracy s r q V d b := by
  obtain ⟨d,hd,h⟩ := accuracy_lifetime s q V
  refine ⟨d,hd,fun b => interval_of_nhds ?_⟩
  have h₁ : Continuous (fun r : ℝ => loadCap V * r^2) := by fun_prop
  have h₂ : Continuous (fun r => banCost s r V d) := by
    unfold banCost densityCap; fun_prop
  have h₃ : Continuous (fun r => collisionCost s r q V) := by unfold collisionCost; fun_prop
  have h₄ : Continuous (fun r => strayCost s r q V d b) := by
    unfold strayCost strayCap tailCap densityCap; fun_prop
  have h₀ : collisionCost s 0 q V < 1/2 := by norm_num [collisionCost]
  have hu : banCost s 0 V d < 1 := by simp [banCost,densityCap]
  have ht : loadCap V * (0:ℝ)^2 < 1 := by simp
  filter_upwards [(h₁.tendsto 0).eventually_lt_const ht,
    (tendsto_id (x := 𝓝 (0:ℝ))).eventually_lt_const strength_pos,
    (h₂.tendsto 0).eventually_lt_const hu,
    (h₃.tendsto 0).eventually_lt_const h₀,
    (h₄.tendsto 0).eventually_lt_const (h b)] with r h1 h2 h3 h4 h5
  exact ⟨h1.le,h2.le,h3.le,h4.le,h5.le⟩

namespace MeshSize
variable (H : MeshSize s r w m)
include H

theorem load_bound (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hx : X.card ≤ V) :
    load ↥(touches X) (bellRate n d r w) ≤ loadCap V * r^2 := by
  rw [load,Fintype.card_coe,loadCap,mul_assoc ((V:ℝ)*12)]
  have he := H.bell_estimate hn hd
  have hh : (touches X).card ≤ V*12 :=
    (touches_card X).trans (Nat.mul_le_mul_right 12 hx)
  exact mul_le_mul (by exact_mod_cast hh) he.2 he.1 (by positivity)

omit [DecidableEq τ] in
theorem total_bound (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hx : X.card ≤ V)
    (B : Calendar τ m d) :
    (B.layers.card:ℝ) * ((touches X).card * bellRate n d r w) ≤ s * loadCap V := by
  have he := H.load_bound hn hd hx
  rw [load,Fintype.card_coe] at he
  have ht : B.layers.card ≤ m+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine (mul_le_mul (Nat.cast_le.mpr ht) he (mul_nonneg (Nat.cast_nonneg _)
    (H.bell_estimate hn hd).1) (by positivity)).trans ?_
  rw [mul_comm (loadCap V),← mul_assoc]
  exact mul_le_mul_of_nonneg_right H.layers.2 (by unfold loadCap; positivity)

omit [DecidableEq τ] in
theorem squares_bound (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hx : X.card ≤ V)
    (B : Calendar τ m d) :
    (Fintype.card τ:ℝ) * (load ↥(touches X) (bellRate n d r w))^2 ≤
      s * (loadCap V)^2 * r^2 := by
  have he := H.total_bound hn hd hx B
  rw [B.layers_card,← Fintype.card_coe] at he
  have hh : 0 ≤ load ↥(touches X) (bellRate n d r w) :=
    load_nonneg _ (H.bell_estimate hn hd).1
  rw [sq,← mul_assoc]
  have hs : 0 ≤ s := by linarith [H.time]
  refine (mul_le_mul he (H.load_bound hn hd hx) hh (by unfold loadCap; positivity)).trans_eq ?_
  ring

end MeshSize
end Mott
