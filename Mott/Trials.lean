module

public import Mott.Accuracy

/-! # Uniform failure estimates, given an independent finite trial test -/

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

open Calendar Catalogue

def TrialBound {a : ℝ} (ha : 0 ≤ a) (q : ℝ) (test : Clock τ X → Prop) :=
  Real.exp (2*q) * ((lottery (touches X) ha).rows τ).law.event (fun x => ¬test x) ≤ 1/2

namespace MeshSize
variable (H : MeshSize s r w m)
include H

omit [DecidableEq τ] in
theorem ban (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hx : X.card ≤ V) (B : Calendar τ m d)
    (hacc : Accuracy s r q V d b) :
    lossFactor m d r * (B.layers.card * ((touches X).card * bellRate n d r w)) ≤ 1 := by
  have he := mul_le_mul_of_nonneg_left H.density
    (Nat.cast_nonneg (α := ℝ) ((d+1)*18))
  have hn' := (H.bell_estimate hn hd).1
  have hd' : 0 ≤ densityCap r := by unfold densityCap; positivity
  exact (mul_le_mul he (H.total_bound hn hd hx B) (by positivity) (by positivity)).trans hacc.ban

omit [DecidableEq τ] in
theorem strays_small (hn : m ≤ n) (hx : X.card ≤ V) (B : Calendar τ m d)
    (hacc : Accuracy s r q V d b) (hb : (B.layersᶜ).card ≤ b) :
    Real.exp (2*q) * (X.card * omitted m n d (B.layersᶜ).card r w) ≤ 1 := by
  have hh : 0 ≤ omitted m n d (B.layersᶜ).card r w := by
    have hr := H.pos
    have ht := strength_pos
    unfold omitted Thin.residual intensity
    positivity
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr hx) (H.strays hn d hb) hh (Nat.cast_nonneg _))
    (Real.exp_pos _).le).trans hacc.stray

omit [NeZero K] in
theorem trial_free (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8) (hn : 2048 ≤ n+1)
    (hd : 1 ≤ d) (hx : X.card ≤ V) (B : Calendar τ m d)
    (hacc : Accuracy s r q V d b) (test : Clock τ X → Prop)
    (ht : TrialBound (H.bell_estimate hn hd).1 q test) :
    Real.exp (2*q) * proposal (localRate r w h) (launches hk n d B.layers (touches X))
        (fun A => flag (¬ (B.grid hk hL n X).accepts test A)) ≤
      freeZ (localRate r w h) (launches hk n d B.layers (touches X)) := by
  have ha := (H.bell_estimate hn hd).1
  have hthin := H.thin hL hh
  have he := B.proposal_bound hk hthin ha test
  have hsq := (mul_le_mul_of_nonneg_left (H.squares_bound hn hd hx B)
    (Real.exp_pos (2*q)).le).trans hacc.collide
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_add]
  refine mul_le_of_le_one_left (freeZ_pos hthin.nonneg _).le ?_
  exact (add_le_add hsq ht).trans (by norm_num)

theorem trial_windows (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n) (hd : 1 ≤ d) (hd' : d ≤ m+1)
    (B : Calendar τ m d) (hacc : Accuracy s r q V d b) (hb : (B.layersᶜ).card ≤ b)
    (hsep : spaced R I W) (hr : 1 ≤ R) (hs : 0 ≤ q) (hs' : 2*q ≤ R)
    (hc : ∀ i ∈ I, (W i).card ≤ V) (test : ∀ i, Clock τ (W i) → Prop)
    (ht : ∀ i ∈ I, TrialBound (H.bell_estimate hn hd).1 q (test i)) :
    (particles L K n m).Windows univ (localRate r w h) (intensity m r)
      (lossFactor m d r) q I (fun i => launches hk n d B.layers (touches (W i)))
      (fun i => Mott.strays hk n d B.layers (W i))
      (fun i A => ¬ (B.grid hk hL n (W i)).accepts (test i) A) :=
  (H.thin hL hh).windows hk hd' B.zero_out (fun _ => B.safe) hsep hr hs hs' _
    (fun i hi => H.trial_free hk hL hh hn hd (hc i hi) B hacc (test i) (ht i hi))
    (fun i hi => H.ban hn hd (hc i hi) B hacc)
    (fun i hi => H.strays_small hn' (hc i hi) B hacc hb)

theorem trials (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n) (hd : 1 ≤ d) (hd' : d ≤ m+1)
    (B : Calendar τ m d) (hacc : Accuracy s r q V d b) (hb : (B.layersᶜ).card ≤ b)
    (hsep : spaced R I W) (hr : 1 ≤ R) (hs : 0 ≤ q) (hs' : 2*q ≤ R)
    (hc : ∀ i ∈ I, (W i).card ≤ V) (test : ∀ i, Clock τ (W i) → Prop)
    (ht : ∀ i ∈ I, TrialBound (H.bell_estimate hn hd).1 q (test i)) :
    (particles L K n m).massOn (localRate r w h) univ
      (fun A => flag (∀ i ∈ I, ¬ B.pass hk hL (W i) (test i) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ :=
  (H.trial_windows hk hL hh hn hn' hd hd' B hacc hb hsep hr hs hs' hc test ht).simultaneous
    (fun _ hA hf i hi => B.fail hk hL hA (hf i hi))

end MeshSize
end Mott
