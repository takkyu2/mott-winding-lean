module

public import Mott.Rewind
public import Mott.RealRisk

/-! # Forward and backward inspections on one compressed clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

open Chime
variable {T : ℕ} {θ : ℝ}

def scanRow (i : Fin (M+1)) : Fin (N+1) ↪ Stamp N M :=
  ⟨fun l => (i,l),fun _ _ h => congrArg Prod.snd h⟩

def cut (N : ℕ) (i : Fin (M+1)) : Stamp N M := (i,0)

def forwardList (x : Stamp N M → E) (i : Fin (M+1)) :=
  List.ofFn (x ∘ scanRow i)

def priorList (x : Stamp N M → E) (t : Stamp N M) (a : ℕ) :=
  List.ofFn fun j : Fin a => x (rewind t (j.val+1))

structure Plan (N M R b k₀ j : ℕ) : Prop where
  duration : N+1 = R*b
  fits : horizon k₀ j * b ≤ (M+1)*(N+1)

namespace Plan
variable (U : Plan N M R b k₀ j)

def run (U : Plan N M R b k₀ j) (α : Stamp N M ≃ τ) :
    Programme τ (M+1) R b k₀ j where
  forward i := ((finCongr U.duration.symm).toEmbedding.trans (scanRow i)).trans α.toEmbedding
  reverse i := (previous (cut _ i) U.fits).trans α.toEmbedding

end Plan

structure Screen (R b k₀ j k a : ℕ) (θ : ℝ) (x : Stamp N M → Chime T) : Prop where
  pace : ∀ i, Slow (forwardList x i) (256*R)
  chance : ∀ i, risk k a (x ∘ scanRow i) ≤ θ
  compass : ∀ i, staged b k₀ j (priorList x (cut N i) (horizon k₀ j*b))

theorem Plan.screen (U : Plan N M R b k₀ j) (α : Stamp N M ≃ τ)
    {x : τ → Chime T} (h : (U.run α).Test k a θ x) :
    Screen R b k₀ j k a θ (x ∘ α) := by
  have he (i : Fin (M+1)) :
      (U.run α).marks x i = ((x ∘ α) ∘ scanRow i) ∘ finCongr U.duration.symm := rfl
  constructor
  · intro i
    have hh := h.pace i
    rw [he] at hh
    have he' := List.ofFn_congr U.duration ((x ∘ α) ∘ scanRow i)
    rw [forwardList,he']
    exact hh
  · intro i
    have hh := h.chance i
    rw [he] at hh
    generalize ((x ∘ α) ∘ scanRow i) = f at hh ⊢
    have hz (l n : ℕ) (e : l = n) (f : Fin l → Chime T) :
        risk k a (f ∘ finCongr e.symm) = risk k a f := by
      subst n; rfl
    rwa [hz _ _ U.duration] at hh
  intro i
  exact h.compass i

end Mott
