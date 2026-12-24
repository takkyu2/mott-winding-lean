module

public import Winding.RoadRate

/-! # Shortages for the individual and the aggregate constraints -/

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
omit [Fintype α]

theorem local_limit (hj : 0 ≤ J) (hk : 0 ≤ K) (h : dimmer G Q J K T ≠ 0)
    (hu : Reduced G u n) :
    (n:ℝ)/16 ≤ tolls Q u n T + J := by
  by_cases hn : n = 0
  · subst n; simp [tolls,toll,hj]
  have he := (lit h).le.trans (envelope_le (rule_pos hj hk)
    (show _ ∈ {v | Rule G Q J K v} from Rule.localCost hu (Nat.pos_of_ne_zero hn)) T)
  have he' := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp he
  linarith only [he']

theorem total_limit (hj : 0 ≤ J) (hk : 0 ≤ K) (h : dimmer G Q J K T ≠ 0) (F : Family G) :
    distance F/16 ≤ total Q F T + K := by
  by_cases hn : 0 < distance F
  · have he := (lit h).le.trans (envelope_le (rule_pos hj hk)
      (show _ ∈ {v | Rule G Q J K v} from Rule.aggregate F hn) T)
    linarith only [(le_div_iff₀ hn).mp he]
  exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (by norm_num)).trans
    (add_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hk)

theorem full {E : X → ℝ}
    (hs : ∀ x, E x ≤ J) (ht : ∑ x, E x ≤ K)
    (hw : ∀ u n, Reduced G u n → (n:ℝ)/8 ≤ tolls Q u n T + E (u 0)) :
    dimmer G Q J K T = 1 := by
  refine ramp_full (by norm_num) (le_envelope (has_rule _ _ _ _) ?_)
  intro v hv
  change Rule G Q J K v at hv
  cases hv with
  | ceiling => norm_num
  | @localCost u n hu hn =>
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
    linarith only [hw u n hu,hs (u 0)]
  | aggregate F hf =>
    have he := sum_le_sum (s := univ) (fun x _ => hw _ _ (F.short x))
    simp only [F.starts,← sum_div,sum_add_distrib] at he
    rw [le_div_iff₀ hf,distance,total]
    linarith only [he,ht]

end Mott.Wind.Road
