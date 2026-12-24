module

public import Winding.CutPair

/-! # A cycle test supported by a cutoff and the pairing with an additive functional -/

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

variable (m : Bifun α) (F w : Finset α → ℝ)

def exterior (f : Perm α) (A : Finset α) :=
  ∑ B ∈ (loops f).erase A, m A B * between D R A B

def score (a : Toss ι) (A : Finset α) :=
  exterior D R m (D.run a) A - internal D n (R A) A a

def testing (a : Toss ι) :=
  ∑ A ∈ loops (D.run a), score D n R m a A * F A

omit [Fintype α] in
theorem between_swap (A B : Finset α) : between D R B A = -between D R A B := by
  rw [between,between,union_comm B A,bridge_swap]

theorem ext_pair (f : Perm α) :
    2 * ∑ A ∈ loops f, exterior D R m f A * F A =
    pairAll f (fun A B => (m A B * F A - m B A * F B) * between D R A B) := by
  let G : Bifun α := fun A B => m A B * between D R A B * F A
  have he : ∑ A ∈ loops f, exterior D R m f A * F A = pairAll f G := by
    simp only [pairAll,exterior,G,sum_mul]
  rw [he,two_mul]
  calc
    _ = pairAll f G + pairAll f (fun A B => G B A) := by rw [pair_swap]
    _ = _ := by
      rw [← pair_add]
      exact pair_congr fun A B _ _ _ => by unfold G; rw [between_swap D R A B]; ring

theorem integration_parts (hb : D.Built) (hn : Skew n) :
    2 * (fair ι).law.eval (testing D n R m F) =
      (fair ι).law.eval (fun a => pairAll (D.run a) (fun A B =>
        (m A B * F A - m B A * F B - n A B * F (A ∪ B)) * between D R A B)) := by
  unfold testing
  conv_lhs => simp only [score,sub_mul,sum_sub_distrib]
  rw [Weighted.eval_sub,mul_sub,cut_to_pair D n R (fun A _ => F A) hb hn,← Weighted.eval_mul,
    ← Weighted.eval_sub]
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [ext_pair,← pair_sub]
  exact pair_congr fun _ _ _ _ _ => by ring

def Matches (n m : Bifun α) (w : Finset α → ℝ) := ∀ A B, m A B = n A B + w B

theorem additive_parts (hb : D.Built) (hn : Skew n) (hm : Matches n m w) (d : α → ℝ) :
    2 * (fair ι).law.eval (testing D n R m (netCharge d)) =
      (fair ι).law.eval (fun a => pairAll (D.run a) (fun A B =>
        (w B * netCharge d A - w A * netCharge d B) * between D R A B)) := by
  rw [integration_parts D n R m _ hb hn]
  refine Weighted.eval_congr _ fun a _ => pair_congr fun A B ha hb hn' => ?_
  have hd := distinct_loops ha hb hn'
  have he : netCharge d (A ∪ B) = netCharge d A + netCharge d B := sum_union hd
  rw [he,hm A B,hm B A,hn B A]
  ring

end Mott.Wind.Probe
