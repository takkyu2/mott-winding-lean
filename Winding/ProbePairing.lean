module

public import Winding.PinWeights

/-! # The pairing is independent of how the two daughters share the boundary test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}


variable {C₀ E : Finset α} (n : Finset α → Finset α → ℝ)

variable (R : Finset α → ι → ℝ) (G : Finset α → Finset (Finset α) → ℝ)

variable (m : Bifun α)

variable (ρ d : α → ℝ)

def pairing (f : Perm α) :=
  ∑ x, ρ x * powerIn D R d x (loop f x)

def dualSum (f : Perm α) :=
  pairAll f fun A B => netCharge ρ A *
    (bridge D (R (A ∪ B)) B A * netCharge d B)

theorem dual_mean (hb : D.Built) :
    (fair ι).law.eval (fun a => dualSum D R ρ d (D.run a)) =
      (fair ι).law.eval (fun a => pairing D R ρ d (D.run a)) := by
  let G := fun f A => ∑ B ∈ (loops f).erase A, bridge D (R (A ∪ B)) B A * netCharge d B
  have he (f : Perm α) : dualSum D R ρ d f = ∑ x, ρ x * G f (loop f x) := by
    rw [← mass_sum ρ f (G f)]
    simp only [G,dualSum,pairAll,mul_sum]
  simp_rw [he,pairing]
  rw [Weighted.eval_sum _ univ (fun x a => ρ x * G (D.run a) (loop (D.run a) x)),
    Weighted.eval_sum _ univ (fun x a => ρ x * powerIn D R d x (loop (D.run a) x))]
  exact sum_congr rfl fun x _ => by
    rw [Weighted.eval_mul,Weighted.eval_mul,partner_bilinear D R d x hb]

theorem dual_rearrange (f : Perm α) :
    pairAll f (fun A B =>
      (netCharge ρ B * netCharge d A - netCharge ρ A * netCharge d B) * between D R A B) =
      2 * dualSum D R ρ d f := by
  let F : Bifun α := fun A B => netCharge ρ A * (bridge D (R (A ∪ B)) B A * netCharge d B)
  rw [two_mul,dualSum]
  calc
    _ = pairAll f F + pairAll f (fun A B => F B A) := by
      rw [← pair_add]
      refine pair_congr fun A B _ _ _ => ?_
      unfold F between
      rw [union_comm B A,bridge_swap D _ A B]
      ring
    _ = _ := by rw [pair_swap]

theorem probe_dual (hb : D.Built) (hn : Skew n) (hm : Matches n m (netCharge ρ)) :
    (fair ι).law.eval (testing D n R m (netCharge d)) =
      (fair ι).law.eval (fun a => pairing D R ρ d (D.run a)) := by
  have hs := additive_parts D n R m (netCharge ρ) hb hn hm d
  simp_rw [dual_rearrange] at hs
  rw [Weighted.eval_mul,dual_mean D R ρ d hb] at hs
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hs

end Mott.Wind.Probe
