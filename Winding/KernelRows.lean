module

public import Winding.SectionFormula

/-! # Individual rows of the forward kernel in the marked loop -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {A B S : Finset α} {q d : α → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def kernelAverage (B : Finset α) (p : α → ℝ) (x : α) :=
  ∑ y ∈ B, closedKernel D B x y * p y

omit [Fintype α] in
theorem kernelAverage_eval (hx : x ∈ B) (p : α → ℝ) :
    kernelAverage D B p x = ((fair ι).law.eval fun a =>
      p (D.run a x) * flag (closes D B a)) / (fair ι).law.event (closes D B) := by
  simp only [kernelAverage,closedKernel,div_mul_eq_mul_div,← sum_div]
  refine congrArg (· / _) ?_
  simp only [Weighted.event_flag,mul_comm _ (p _),← Weighted.eval_mul]
  rw [← Weighted.eval_sum _ B (fun y a => p y * flag (closes D B a ∧ D.run a x = y))]
  refine Weighted.eval_congr _ fun a _ => ?_
  by_cases ha : closes D B a
  · simp [flag,ha,ha x hx]
  simp [flag,ha]

omit [Fintype α] [Fintype ι] in
theorem flip_closes {a : Toss ι} (h : FlipAt (D.run c) (D.run a) x y)
    (hx : x ∈ B) (hy : y ∈ B) (hc : closes D B c) : closes D B a := by
  intro z hz
  by_cases h₁ : z = x
  · rw [h₁,h.first]; exact hc y hy
  by_cases h₂ : z = y
  · rw [h₂,h.second]; exact hc x hx
  rw [h.other z h₁ h₂]
  exact hc z hz

omit [Fintype α] [Fintype ι] in
theorem gate_fair (hl : D.left i ∈ B) (hr : D.right i ∈ B) :
    Ignores {i} (fun a => flag (closes D B a)) := by
  intro a b h
  by_cases hn : a i = b i
  · rw [h.eq_of_at hn]
  have ht := D.toggle i a b h hn
  dsimp only
  rw [show closes D B a ↔ closes D B b from
    ⟨flip_closes D ht hl hr,flip_closes D ht.symm hl hr⟩]

omit [Fintype α] in
theorem forward_pair (hb : D.Built) (hc : closes D B c)
    (hl : D.left i ∈ B) (hr : D.right i ∈ B) (p : α → ℝ) :
    let w := (p (D.run c (D.left i)) + p (D.run c (D.right i))) / 2
    kernelAverage D B p (D.left i) = w ∧ kernelAverage D B p (D.right i) = w := by
  obtain ⟨u,v,hg⟩ := hb.pair i
  have h := (fair ι).independent (gate_fair D hl hr) true
  change _ = 1/2 * _ at h
  have hp := fair_event_pos.mpr (show ∃ a, closes D B a from ⟨c,hc⟩)
  rw [Weighted.event_flag] at hp
  have hf (a) : p (D.run a (D.left i)) * flag (closes D B a) =
      p u * flag (closes D B a) +
      (p v - p u) * (flag (a i = true) * flag (closes D B a)) := by
    rw [hg.left]; simp only [flag]; split <;> ring
  have hg' (a) : p (D.run a (D.right i)) * flag (closes D B a) =
      p v * flag (closes D B a) +
      (p u - p v) * (flag (a i = true) * flag (closes D B a)) := by
    rw [hg.right]; simp only [flag]; split <;> ring
  dsimp only
  rw [kernelAverage_eval D hl,kernelAverage_eval D hr,hg.left,hg.right,Weighted.event_flag]
  simp only [hf,hg',Weighted.eval_add,Weighted.eval_mul,h]
  split <;> constructor <;> field_simp <;> ring

omit [Fintype α] in
theorem forward_deterministic (hc : closes D B c) (hz : z ∈ B)
    (hf : ∀ a, closes D B a → D.run a z = D.run c z) (p : α → ℝ) :
    kernelAverage D B p z = p (D.run c z) := by
  have hp := fair_event_pos.mpr (show ∃ a, closes D B a from ⟨c,hc⟩)
  rw [kernelAverage_eval D hz,div_eq_iff hp.ne',Weighted.event_flag,← Weighted.eval_mul]
  refine Weighted.eval_congr _ fun a _ => ?_
  by_cases ha : closes D B a
  · rw [hf a ha]
  rw [flag_zero ha,mul_zero,mul_zero]

theorem forward_idle (hb : D.Built) (hc : loop (D.run c) e = B)
    (hz : z ∈ B) (hu : z = D.left i ∨ z = D.right i)
    (hn : ¬ (D.left i ∈ B ∧ D.right i ∈ B)) (p : α → ℝ) :
    kernelAverage D B p z = p (D.run c z) := by
  have hi : B ∈ loops (D.run c) := hc ▸ listed _ _
  refine forward_deterministic D (fun x hx => (loop_closed hi x).mpr hx) hz
    (fun a ha => ?_) p
  have hv := ha z hz
  obtain ⟨x,y,hg⟩ := hb.pair i
  rcases hu with rfl|rfl
  · have hy : D.run c (D.right i) ∉ B := fun h => hn ⟨hz,(loop_closed hi _).mp h⟩
    rw [hg.left] at hv
    rw [hg.right] at hy
    rw [hg.left,hg.left]
    split_ifs at * <;> first | rfl | contradiction
  have hx : D.run c (D.left i) ∉ B := fun h => hn ⟨(loop_closed hi _).mp h,hz⟩
  rw [hg.right] at hv
  rw [hg.left] at hx
  rw [hg.right,hg.right]
  split_ifs at * <;> first | rfl | contradiction

omit [Fintype α] in
theorem kernelAverage_sum (hc : closes D B c) (p : α → ℝ) :
    ∑ x ∈ B, kernelAverage D B p x = ∑ x ∈ B, p x := by
  unfold kernelAverage
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_mul,(conditional_kernel D hc).2.2 y hy,one_mul]

end Mott.Wind
