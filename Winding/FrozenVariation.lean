module

public import Winding.FrozenDrop

/-! # A local comparison including fibres with no possible parent -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K F : Finset ι} {x y : Toss ι}
open Probe
variable {α : Type} [Fintype α] (D : Switches ι α) (q : α → ℝ)
  {T : Finset α} {p : α} {a : Toss ι} {d L : ℝ}

open Level

def variation (T : Finset α) (p : α) (J K : Finset ι) (L : ℝ) (n : ℕ) (a : Toss ι) :=
  ∑ k ∈ range n, power D q T p a *
    (pulse (fair ι) (single D T p) (power D q T p) (level L k) K a -
     pulse (fair ι) (single D T p) (power D q T p) (level L k) J a)^2

omit [Fintype ι] in
theorem live_mono (hk : K ⊆ J) (hl : live D T p K a) : live D T p J a := by
  obtain ⟨b,he⟩ := hl
  let z := pad K a b
  have hz : pad J a (slice J z) = z := by
    funext i
    by_cases hi : i ∈ J
    · rw [pad_in _ _ hi]; rfl
    rw [pad_out _ _ hi]
    exact pad_apart K a b i fun h => hi (hk h)
  refine ⟨slice J z,?_⟩
  change loop (D.run (pad J a (slice J z))) p = T
  rw [hz]
  exact he

theorem absent (hs : ¬live D T p J a) (hk : K ⊆ J) (L : ℝ) (n : ℕ) :
    (fair ι).avg J (variation D q T p J K L n) a = 0 := by
  have he (b : Toss ι) : variation D q T p J K L n (mix J a b) = 0 := by
    have hn : ¬live D T p J (mix J a b) := by
      rw [live_iff,← (fair ι).avg_ignores J (single D T p) a _ (mix_apart J a b),← live_iff]
      exact hs
    have hm := mt (live_mono D hk) hn
    rw [live_iff] at hm hn
    simp [variation,pulse,hm,hn]
  simp only [Coins.avg,he,Weighted.eval_const,zero_mul]

theorem variation_avg (hb : D.Built) (ha : J ⊆ gates D T) (hk : K ⊆ J) (p : α)
    (a : Toss ι) (hL : 0 < L) (n : ℕ) :
    (fair ι).avg J (variation D q T p J K L n) a ≤
      (fair ι).avg J (single D T p) a *
        (160/(L + heat D q T p J a) * dropHeat D q T p J K a) := by
  by_cases hl : live D T p J a
  · refine le_trans (le_of_eq ?_) (local_bound D q hb ha hk hl hL n)
    refine Weighted.eval_congr _ fun b _ => ?_
    unfold variation error
    refine sum_congr rfl fun k _ => ?_
    have he : pulse (fair ι) (single D T p) (power D q T p) (level L k) J (mix J a b) =
        amp (level L k) (heat D q T p J a) := by
      rw [← pulse_ignores _ _ _ J _ a _ (mix_apart J a b),pulse,
        ite_eq_left ((live_iff D).mp hl),energy_eq D q hb ha hl]
    rw [he]
    rfl
  rw [absent D q hl hk]
  rw [live_iff] at hl
  have he := (fair ι).avg_nonneg J (fun c => flag_nonneg (loop (D.run c) p = T)) a
  rw [le_antisymm (le_of_not_gt hl) he,zero_mul]

end Mott.Wind.Freeze
