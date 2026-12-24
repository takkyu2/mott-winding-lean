module

public import Winding.Road

/-! # A simultaneous feasibility test for all walks and all families of walks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Road
open Probe
set_option synthInstance.maxSize 512

variable {α X : Type} [Fintype α] [Fintype X]
  {G : X → X → Prop} {q a : X → ℕ} {m n i j k : ℕ} {x y : X}
  {A T : Finset α} {f : Perm α} {u : ℕ → X}

variable {Q : Finset α → X → ℕ} {C J K : ℝ}

def tolls (Q : Finset α → X → ℕ) (u : ℕ → X) (n : ℕ) (T : Finset α) :=
  (toll (Q T) u n : ℝ)

def Rates (Q : Finset α → X → ℕ) (C : ℝ) : Prop :=
  ∀ x, Increasing (fun T => (Q T x : ℝ)) C

omit [Fintype X] in
theorem Rates.toll_inc (h : Rates Q C) (u : ℕ → X) (n : ℕ) :
    Increasing (tolls Q u n) ((n:ℝ)*C) := by
  unfold tolls
  simpa only [toll,Nat.cast_sum,sum_const,card_range,nsmul_eq_mul] using
    inc_total (I := range n) (a := fun k T => (Q T (u k) : ℝ)) (b := fun _ => C)
      (fun k _ => h (u k))

structure Family (G : X → X → Prop) where
  path : X → ℕ → X
  len : X → ℕ
  starts : ∀ x, path x 0 = x
  short : ∀ x, Reduced G (path x) (len x)

def distance (F : Family G) := ∑ x, (F.len x : ℝ)

def total (Q : Finset α → X → ℕ) (F : Family G) (T : Finset α) :=
  ∑ x, tolls Q (F.path x) (F.len x) T

theorem Rates.family_inc (h : Rates Q C) (F : Family G) :
    Increasing (total Q F) (distance F*C) := by
  rw [distance,sum_mul]
  exact inc_total (a := fun x => tolls Q (F.path x) (F.len x))
    (fun _ _ => h.toll_inc _ _)

inductive Rule (G : X → X → Prop) (Q : Finset α → X → ℕ) (J K : ℝ) :
    (Finset α → ℝ) → Prop
  | ceiling : Rule G Q J K (fun _ => 1/8)
  | localCost {u : ℕ → X} {n : ℕ} (h : Reduced G u n) (hn : 0 < n) :
      Rule G Q J K (fun T => (tolls Q u n T + J)/n)
  | aggregate (F : Family G) (hf : 0 < distance F) :
      Rule G Q J K (fun T => (total Q F T + K)/distance F)

def rate (G : X → X → Prop) (Q : Finset α → X → ℕ) (J K : ℝ) :=
  envelope {v | Rule G Q J K v}

def dimmer (G : X → X → Prop) (Q : Finset α → X → ℕ) (J K : ℝ) (T : Finset α) :=
  ramp (1/16) (rate G Q J K T)

omit [Fintype α] in
theorem rule_pos (hj : 0 ≤ J) (hk : 0 ≤ K) :
    ∀ v ∈ {v | Rule G Q J K v}, ∀ T, 0 ≤ v T := by
  intro v hv T
  change Rule G Q J K v at hv
  cases hv with
  | ceiling => norm_num
  | localCost => unfold tolls; positivity
  | aggregate F hf =>
    exact div_nonneg (add_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hk) hf.le

omit [Fintype α] in
theorem has_rule (G : X → X → Prop) (Q : Finset α → X → ℕ) (J K : ℝ) :
    {v | Rule G Q J K v}.Nonempty := ⟨_,Rule.ceiling⟩

theorem Rates.increasing (G : X → X → Prop) (h : Rates Q C) (hc : 0 ≤ C)
    (hj : 0 ≤ J) (hk : 0 ≤ K) : Increasing (rate G Q J K) C := by
  refine inc_envelope (has_rule _ _ _ _) (rule_pos hj hk) ?_
  intro v hv
  change Rule G Q J K v at hv
  cases hv with
  | ceiling => exact inc_const hc _
  | localCost hu hn => exact (h.toll_inc _ _).ratio (by positivity) _
  | aggregate F hf => exact (h.family_inc F).ratio hf _

theorem Rates.dimmer_inc (G : X → X → Prop) (h : Rates Q C) (hc : 0 ≤ C)
    (hj : 0 ≤ J) (hk : 0 ≤ K) : Increasing (dimmer G Q J K) (16*C) := by
  have hv := (h.increasing G hc hj hk).ramped (by norm_num : (0:ℝ) < 1/16)
  rwa [show C/(1/16) = 16*C by ring] at hv

omit [Fintype α] in
theorem lit (h : dimmer G Q J K T ≠ 0) : 1/16 < rate G Q J K T :=
  lt_of_not_ge fun hh => h (ramp_zero (by norm_num) hh)

end Mott.Wind.Road
