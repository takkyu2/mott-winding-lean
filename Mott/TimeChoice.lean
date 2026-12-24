module

public import Mott.Blocks

/-! # A common positive coupling interval for the charged and exchange observables -/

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

open Calendar

theorem many_layers (hs : 0 < s) (Q P : ℕ) (hQ : 1 ≤ Q) (hP : 1 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      ∃ c : ℕ, P ≤ c ∧ ∃ w : ℝ, 512 ≤ w ∧ w ≤ 1024 ∧
        beta s r = ((Q*c:ℕ):ℝ)*w := by
  let z := (Q:ℝ) * (P:ℝ) * 1024 * 2
  have h : Continuous (fun r : ℝ => z*r^2) := by fun_prop
  obtain ⟨ε,hε,he⟩ := interval_of_nhds (f := fun r => z*r^2 < s)
    ((h.tendsto 0).eventually_lt_const (by simpa using hs : z*(0:ℝ)^2 < s))
  refine ⟨ε,hε,fun r hr h' => ?_⟩
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hh : (P:ℝ)*1024 ≤ beta s r / Q := by
    rw [le_div_iff₀ hq,beta,le_div_iff₀ (by positivity)]
    have h₀ := he r hr h'
    unfold z at h₀
    linarith only [h₀]
  obtain ⟨c,w,hw,hw',ht⟩ := choose_layers (by norm_num : (0:ℝ) < 512)
    (show 512 ≤ beta s r / Q by linarith)
  have h1 : (P:ℝ) ≤ ((c+1:ℕ):ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) (c+1))]
  refine ⟨c+1,by exact_mod_cast h1,w,hw,by linarith,?_⟩
  rw [Nat.cast_mul,(div_eq_iff hq.ne').mp ht]; ring

theorem timing_interval (hs : 2048 ≤ s) (q : ℝ) (V b₀ Q : ℕ)
    (hl : (Q:ℝ) ≤ 2*s) (hu : s ≤ 2*Q) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ r, 0 < r → r ≤ ε →
      ∃ b m w, b₀ ≤ b ∧ Timing s r q V Q b d m w ∧ ChargeAt r (beta s r) := by
  obtain ⟨d,hd,ha⟩ := accuracy_interval s q V
  obtain ⟨ε,hε,he⟩ := ha (Q*(2*d))
  have hq : 1 ≤ Q := by exact_mod_cast (show (1:ℝ) ≤ Q by linarith)
  obtain ⟨δ,hδ,hg⟩ := many_layers (by linarith : 0 < s) Q (4*d+b₀) hq (by omega)
  refine ⟨d,hd,min ε δ,lt_min hε hδ,?_⟩
  intro r hr h'
  have hacc := he _ hr (le_min_iff.mp h').1
  obtain ⟨c,hc,w,hw,hw',ht⟩ := hg r hr (le_min_iff.mp h').2
  let b := c - 2*d
  have hb : c = b+2*d := by unfold b; omega
  have hp : 0 < Q*c := Nat.mul_pos hq (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hm] at ht
  have H : MeshSize s r w m := ⟨hs,hr,hacc.small,hw,hw',ht⟩
  have B : Blocks Q b d m := ⟨hd,by omega,hq,hm.symm.trans (congrArg (Q * ·) hb)⟩
  exact ⟨b,m,w,by omega,⟨H,B,hacc,hl,hu⟩,H.charge⟩

namespace Timing
variable (H : Timing s r q V Q b d m w)
include H

theorem rate (hn : 2048 ≤ n+1) : 0 ≤ bellRate n d r w :=
  (H.mesh.bell_estimate hn H.blocks.margin).1

theorem simultaneous (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n)
    (hsep : spaced R I W) (hr : 1 ≤ R) (hs : 0 ≤ q) (hs' : 2*q ≤ R)
    (hc : ∀ i ∈ I, (W i).card ≤ V) (test : ∀ i, Clock (Fin Q × Fin b) (W i) → Prop)
    (ht : ∀ i ∈ I, TrialBound (H.rate hn) q (test i)) :
    (particles L K n m).massOn (localRate r w h) univ
      (fun A => flag (∀ i ∈ I, ¬ H.blocks.calendar.pass hk hL (W i) (test i) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ :=
  H.mesh.trials hk hL hh hn hn' H.blocks.margin (by have := H.blocks.width; omega)
    H.blocks.calendar H.accuracy H.blocks.off.le hsep hr hs hs' hc test ht

end Timing
end Mott
