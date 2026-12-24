module

public import Winding.Daughter

/-! # The conditional voltage on the mean transition network

A fair, unconstrained switch in the marked circuit has two equipotential
outputs. The settings giving a single loop need not be equally split at
that switch.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {B : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def chance (B : Finset α) (e : α) :=
  (fair ι).law.event fun c => loop (D.run c) e = B

def field (B : Finset α) (e : α) (q : α → ℝ) (z : α) :=
  ((fair ι).law.eval fun c => voltage (D.run c) B e q z) / chance D B e

def outgoing (B : Finset α) (e : α) (q : α → ℝ) (z : α) :=
  ((fair ι).law.eval fun c => output (D.run c) B e q z) / chance D B e

theorem chance_pos (hc : loop (D.run c) e = B) : 0 < chance D B e := by
  rw [chance,Weighted.event_flag]
  exact (fair ι).eval_pos (fun _ => flag_nonneg _) (x := c) (by rw [flag_one hc]; norm_num)

theorem outgoing_eq (hc : loop (D.run c) e = B) (hq : ∑ z ∈ B, q z = 0)
    (hz : z ∈ B) : outgoing D B e q z = field D B e q z + q z := by
  have hp := chance_pos D hc
  unfold outgoing field
  simp only [output_step hq hz,mul_comm (flag _) (q z),Weighted.eval_add,Weighted.eval_mul]
  rw [add_div]
  exact congrArg (_ + ·) (mul_div_cancel_right₀ _ hp.ne')

theorem switch_mean (hb : D.Built) (hg : D.Gate i x y)
    (hl : D.left i ∈ B) (hr : D.right i ∈ B) (e : α) (hq : ∑ z ∈ B, q z = 0) :
    field D B e q x = (outgoing D B e q (D.left i) + outgoing D B e q (D.right i)) / 2 ∧
    field D B e q y = (outgoing D B e q (D.left i) + outgoing D B e q (D.right i)) / 2 := by
  let l := fun c => output (D.run c) B e q (D.left i)
  let r := fun c => output (D.run c) B e q (D.right i)
  have hi : Ignores {i} (fun c => l c - r c) := by
    intro a b h
    by_cases hn : a i = b i
    · rw [h.eq_of_at hn]
    exact contrast_flip (D.toggle i a b h hn) (hb.separate i i) hl hr e hq
  have ht := (fair ι).independent hi true
  change _ = 1/2 * _ at ht
  rw [Weighted.eval_sub] at ht
  have hx (c) : voltage (D.run c) B e q x =
      l c - flag (c i = true) * (l c - r c) := by
    simp only [l,r,output,hg.left,hg.right,flag]
    split <;> ring
  have hy (c) : voltage (D.run c) B e q y =
      r c + flag (c i = true) * (l c - r c) := by
    simp only [l,r,output,hg.left,hg.right,flag]
    split <;> ring
  constructor
  · unfold field outgoing
    simp only [hx]
    rw [Weighted.eval_sub,ht]
    unfold l r
    ring
  unfold field outgoing
  simp only [hy]
  rw [Weighted.eval_add,ht]
  unfold l r
  ring

theorem switch_law (hb : D.Built) (hc : loop (D.run c) e = B)
    (hl : D.left i ∈ B) (hr : D.right i ∈ B) (hq : ∑ z ∈ B, q z = 0) :
    let w := (field D B e q (D.left i) + q (D.left i) +
      (field D B e q (D.right i) + q (D.right i))) / 2
    field D B e q (D.run c (D.left i)) = w ∧ field D B e q (D.run c (D.right i)) = w := by
  obtain ⟨x,y,hg⟩ := hb.pair i
  have ht := switch_mean D hb hg hl hr e hq
  rw [outgoing_eq D hc hq hl,outgoing_eq D hc hq hr] at ht
  dsimp only
  rw [hg.left,hg.right]
  split
  · exact ht.symm
  exact ht

theorem unbranched (hc : loop (D.run c) e = B) (hq : ∑ z ∈ B, q z = 0)
    (hz : z ∈ B) (hd : ∀ a, D.run a z ∈ B → D.run a z = D.run c z) :
    field D B e q (D.run c z) = field D B e q z + q z := by
  rw [← outgoing_eq D hc hq hz]
  refine congrArg (· / chance D B e) ((fair ι).law.eval_congr fun a _ => ?_)
  unfold output
  by_cases ha : D.run a z ∈ B
  · rw [hd a ha]
  have h₁ : loop (D.run a) e ≠ B := fun h =>
    ha ((loop_closed (show B ∈ loops (D.run a) from h ▸ listed _ _) _).mpr hz)
  have h₂ : ¬ Twin (D.run a) B e := fun h => ha ((h.closed z).mpr hz)
  simp [voltage,h₁,h₂]

theorem single_law (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) (hz : z ∈ B)
    (ht : ∀ i, z = D.left i ∨ z = D.right i → ¬(D.left i ∈ B ∧ D.right i ∈ B)) :
    field D B e q (D.run c z) = field D B e q z + q z := by
  refine unbranched D hc hq hz fun a ha => ?_
  have hi : B ∈ loops (D.run c) := hc ▸ listed _ _
  by_cases hv : ∃ i, z = D.left i ∨ z = D.right i
  · obtain ⟨i,h⟩ := hv
    obtain ⟨x,y,hg⟩ := hb.pair i
    have hn := ht i h
    rcases h with rfl|rfl
    · have hy : D.run c (D.right i) ∉ B :=
        fun h => hn ⟨hz,(loop_closed hi _).mp h⟩
      rw [hg.left] at ha
      rw [hg.right] at hy
      rw [hg.left,hg.left]
      split_ifs at * <;> first | rfl | contradiction
    have hx : D.run c (D.left i) ∉ B :=
      fun h => hn ⟨(loop_closed hi _).mp h,hz⟩
    rw [hg.right] at ha
    rw [hg.left] at hx
    rw [hg.right,hg.right]
    split_ifs at * <;> first | rfl | contradiction
  exact hb.other z (fun i h => hv ⟨i,.inl h⟩) (fun i h => hv ⟨i,.inr h⟩) a c

end Mott.Wind
