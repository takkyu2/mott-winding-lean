module

public import Mott.Sample
public import Mott.Words

/-! # A change of variables for one local operation with a disjoint spectator -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι Γ : Type} {P : Weighted Ω} {x : Ω → Γ} {f : ι → Γ → Γ}
  {a b : ι → Ω → ℝ} {W : ι → Γ → ℝ} {i j : ι} {H K : ℝ}


def Transfer (P : Weighted Ω) (x : Ω → Γ) (f : Γ → Γ) (a b q : Ω → ℝ) :=
  ∀ F : Γ → ℝ, P.eval (fun u => b u * q u * F (x u)) =
    P.eval (fun u => a u * q u * F (f (x u)))

structure Operations (P : Weighted Ω) (x : Ω → Γ) (f : ι → Γ → Γ)
    (a b : ι → Ω → ℝ) (H : ℝ) : Prop where
  before : ∀ i u, |a i u| ≤ 1
  after : ∀ i u, |b i u| ≤ H
  invol : ∀ i, Function.Involutive (f i)
  commute : ∀ i j, i ≠ j → Function.Commute (f i) (f j)
  solo : ∀ i, Transfer P x (f i) (a i) (b i) (fun _ => 1)
  other_in : ∀ i j, i ≠ j → Transfer P x (f i) (a i) (b i) (a j)
  other_out : ∀ i j, i ≠ j → Transfer P x (f i) (a i) (b i) (b j)

namespace Operations

def signal (x : Ω → Γ) (f : ι → Γ → Γ) (a b : ι → Ω → ℝ)
    (W : ι → Γ → ℝ) (i : ι) (u : Ω) :=
  b i u * W i (f i (x u)) - a i u * W i (x u)

variable (h : Operations P x f a b H)
include h

theorem paired (N : Γ → ℝ) (W : ι → Γ → ℝ) (i : ι) :
    P.eval (fun u => N (x u)*signal x f a b W i u) =
      P.eval (fun u => a i u * W i (x u) * (N (f i (x u)) - N (x u))) := by
  have he := h.solo i (fun z => W i (f i z)*N z)
  simp only [mul_one,h.invol i _,← mul_assoc] at he
  simp only [signal,mul_sub,P.eval_sub]
  rw [← he]
  congr 1 <;> exact P.eval_congr fun _ _ => by ring

theorem both (hne : i ≠ j) (F : Γ → ℝ) :
    P.eval (fun u => b i u*b j u*F (x u)) =
      P.eval (fun u => a i u*a j u*F (f i (f j (x u)))) := by
  rw [h.other_out i j hne F]
  have he := h.other_in j i hne.symm (fun u => F (f i u))
  simpa only [mul_comm (b j _) (a i _),mul_comm (a j _) (a i _)] using he

theorem cross (hne : i ≠ j) (W : ι → Γ → ℝ) :
    P.eval (fun u => signal x f a b W i u * signal x f a b W j u) =
      P.eval (fun u => a i u*a j u *
        ((W i (f j (x u)) - W i (x u)) * (W j (f i (x u)) - W j (x u)))) := by
  let A (z : Γ) := W i (f i z)*W j (f j z)
  let B (z : Γ) := W i (f i z)*W j z
  let C (z : Γ) := W i z*W j (f j z)
  let D (z : Γ) := W i z*W j z
  have he (u : Ω) :
      signal x f a b W i u * signal x f a b W j u =
      (b i u*b j u*A (x u) - b i u*a j u*B (x u)) -
      (b j u*a i u*C (x u) - a i u*a j u*D (x u)) := by
    unfold signal A B C D; ring
  simp_rw [he]
  rw [P.eval_sub,P.eval_sub,P.eval_sub,h.both hne A,h.other_in _ _ hne B,
    h.other_in _ _ hne.symm C,← P.eval_sub,← P.eval_sub,← P.eval_sub]
  refine P.eval_congr fun u _ => ?_
  unfold A B C D
  rw [h.invol i _,← h.commute i j hne (f j (x u)),h.invol j _,h.invol i _]
  ring

end Operations
end Mott
