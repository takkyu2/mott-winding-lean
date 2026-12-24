module

public import Winding.ProbeField

/-! # An isometry for the complementary cycle at a split -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {A T : Finset α} {e x : α} {c : Toss ι} {h : ι → ℝ}

def off (T : Finset α) (e : α) (a : Toss ι) := T \ loop (D.run a) e

def twins (T : Finset α) (e : α) (F : Finset α → ℝ) :=
  (fair ι).law.eval fun a => if Twin (D.run a) T e then F (off D T e a) else 0

theorem twins_mono {F G : Finset α → ℝ}
    (ht : ∀ a, Twin (D.run a) T e → F (off D T e a) ≤ G (off D T e a)) :
    twins D T e F ≤ twins D T e G := by
  refine Weighted.eval_mono _ fun a _ => ?_
  split
  next ha => exact ht a ha
  exact le_rfl

theorem twins_congr {F G : Finset α → ℝ}
    (ht : ∀ a, Twin (D.run a) T e → F (off D T e a) = G (off D T e a)) :
    twins D T e F = twins D T e G :=
  le_antisymm (twins_mono D (fun a ha => (ht a ha).le))
    (twins_mono D (fun a ha => (ht a ha).ge))

theorem twins_add (T : Finset α) (e : α) (F G : Finset α → ℝ) :
    twins D T e (fun A => F A + G A) = twins D T e F + twins D T e G := by
  unfold twins
  rw [← Weighted.eval_add]
  exact Weighted.eval_congr _ fun _ _ => by split <;> simp

theorem twins_mul (T : Finset α) (e : α) (k : ℝ) (F : Finset α → ℝ) :
    twins D T e (fun A => k * F A) = k * twins D T e F := by
  unfold twins
  rw [← Weighted.eval_mul]
  exact Weighted.eval_congr _ fun _ _ => by split <;> simp

theorem twins_sum {κ : Type} (T : Finset α) (e : α) (s : Finset κ) (F : κ → Finset α → ℝ) :
    twins D T e (fun A => ∑ i ∈ s, F i A) = ∑ i ∈ s, twins D T e (F i) := by
  unfold twins
  rw [← Weighted.eval_sum _ s (fun i a => if Twin (D.run a) T e then F i (off D T e a) else 0)]
  exact Weighted.eval_congr _ fun _ _ => by split <;> simp_all

theorem isometry (hb : D.Built) (hc : loop (D.run c) e = T) (h : ι → ℝ) :
    twins D T e (fun A => flow D T h A ^ 2) =
      chance D T e * ∑ j ∈ gates D T, h j ^ 2 := by
  have hh := marked_identity D hb hc (signed D T h)
  have he : centered T e (signed D T h) = signed D T h := by
    funext x
    simp [centered,signed_zero]
  rw [he,balanced_energy D hb hc,mul_left_comm] at hh
  have hz := (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh).symm
  refine Eq.trans ?_ hz
  exact Weighted.eval_congr _ fun _ _ => by simp only [pairCost,signed_sum,off]

theorem polarized (hb : D.Built) (hc : loop (D.run c) e = T) (h g : ι → ℝ) :
    twins D T e (fun A => flow D T h A * flow D T g A) =
      chance D T e * ∑ j ∈ gates D T, h j * g j := by
  have hx (A : Finset α) :
      flow D T (h + g) A ^ 2 =
        flow D T h A ^ 2 + flow D T g A ^ 2 + 2 * (flow D T h A * flow D T g A) := by
    simp only [flow,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  have hi (j : ι) : ((h + g) j) ^ 2 = h j ^ 2 + g j ^ 2 + 2 * (h j * g j) := by
    rw [Pi.add_apply]
    ring
  have ha := isometry D hb hc (h + g)
  simp only [hx,hi,sum_add_distrib,← mul_sum] at ha
  rw [twins_add,twins_add,twins_mul,isometry D hb hc h,isometry D hb hc g] at ha
  linarith only [ha]

end Mott.Wind.Probe
