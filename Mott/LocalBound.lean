module

public import Mott.Track

/-! # Local spatial comparison using the actual flow in one row -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

open Chime
variable {T : ℕ} [DecidableEq ι] {D : Switches ι (Port p N M)}
  {f : Site T → Fin p} {x : Stamp N M → Chime T} {P : Picker ι (Stamp N M)}
  {c : Toss ι} {t : Stamp N M} {u : Site T}

variable {W : ℕ} {i : Fin (M+1)}

open scoped Fin.NatCast
variable {P₀ : Finset (Port p N M)} {Y : Survey (Port p N M)} {z v : Port p N M}

variable [Fintype ι] {I : Current Y D P₀ c}

variable {w : List (Ringing T)} {y : Toss (Fin (N+1))} {l : Fin (N+1)}

variable {B : ℕ} {d : ℝ} {q : Site T}


def travelCost (B a : ℕ) : ℝ := (amplification B a * (2*B+1:ℝ))^2 * 2

theorem travelCost_nonneg (B a : ℕ) : 0 ≤ travelCost B a :=
  mul_nonneg (sq_nonneg _) zero_le_two

theorem View.local_bound [NeZero T] (H : View D f x P)
    (hc : Clocked D) (I : Current Y D P₀ c)
    (hp : OnCuts P₀) (hY : Y.row = N) (hy : OnCuts Y.starts)
    (hs : Slow (forwardList x i) B) (hw : Working x P (scanRow i) k a c)
    (hu : Interior u (9*B+2)) (hq : separation u q ≤ B)
    (hm : Kept Y (D.run c) P₀ (cut _ i,f u)) (hm' : Kept Y (D.run c) P₀ (cut _ i,f q))
    {A : Finset (Site T)} (ha : A.card+2 ≤ k)
    (he : ∀ v, separation u v ≤ 8*B → (v ∈ A ↔ ¬Kept Y (D.run c) P₀ (cut _ i,f v)))
    (hn : 0 ≤ d)
    (ht : ∀ v, separation u v ≤ 8*B → Kept Y (D.run c) P₀ (cut _ i,f v) →
      I.debit (cut _ i,f v) ≤ d) :
    (I.outflow (cut _ i,f u) - I.outflow (cut _ i,f q))^2 ≤ travelCost B a * d := by
  obtain ⟨y,hf,hg⟩ := hw
  have ho := H.observe hc hf hs
  let W := fun v => separation u v ≤ 8*B ∧ Kept Y (D.run c) P₀ (cut N i,f v)
  let δ := Real.sqrt (2*d)
  have hd : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ : δ^2 = 2*d := Real.sq_sqrt (by positivity)
  have hh : Bound (filmWord x i y) W (fun v => I.outflow (cut _ i,f v)) ((2*B+1:ℝ)*δ) := by
    intro v z hv hz hc'
    have hv' := hv.1
    have hz' := hz.1
    refine ho.pair_change I hp hY hy (hu.shift (by omega)) (hu.shift (by omega))
      hv.2 hz.2 hd ?_ ?_ hc'
    · rw [hδ]; exact mul_le_mul_of_nonneg_left (ht v hv.1 hv.2) zero_le_two
    rw [hδ]; exact mul_le_mul_of_nonneg_left (ht z hz.1 hz.2) zero_le_two
  have h₁ : u ∉ A := fun h => (he u (by simp)).mp h hm
  have h₂ : q ∉ A := fun h => (he q (by omega)).mp h hm'
  have hv := hg.detour ho.pace (mul_nonneg (by positivity) hd) hh ha
    (fun z h h' => ⟨h,by_contra fun hz => h' ((he z h).mpr hz)⟩) h₁ h₂ hq
  have hz := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,← mul_assoc,mul_pow,hδ] at hz
  exact hz.trans_eq (mul_assoc _ _ _).symm

end Mott
