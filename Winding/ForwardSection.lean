module

public import Winding.ForwardEnergy

/-! # Section identity with the actual row Poisson equation and its energy -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {A B S : Finset α} {q d : α → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def solvesRows (d : α → ℝ) (p : Toss ι → α → α → ℝ) : Prop :=
  ∀ (c : Toss ι) (e : α),
    let B := loop (D.run c) e
    let q := centered B e d
    ∀ x ∈ B, ∑ y ∈ B, closedKernel D B x y * (q x + p c e y - p c e x) = 0

def sectionAverage (E : Finset α) (d : α → ℝ) (p : Toss ι → α → α → ℝ) :=
  (fair ι).law.eval (fun c => ∑ e ∈ E,
    let B := loop (D.run c) e
    kernelEnergy D B (centered B e d) (p c e)) / E.card

/-- Two-cycle section energy identity for the fair switches of the mesh. The ordered sum
combines the two weights of each irreducible unordered pair. The left
side averages over all marks in the section and all switch settings. -/
theorem w34_kernel (hb : D.Built) (E : Finset α) (he : E.Nonempty) (d : α → ℝ) :
    (∃ p, solvesRows D d p) ∧ ∀ p, solvesRows D d p →
    let N := (E.card:ℝ)
    let W := sectionAverage D E d p
    W = (2/N) * (fair ι).law.eval (fun c => ∑ A ∈ loops (D.run c),
        ((E ∩ A).card : ℝ) * ∑ B ∈ (loops (D.run c)).erase A
          with irreducibleOn D (A ∪ B), cost d B) ∧
    W ≤ 2 * (fair ι).law.eval (fun c => ∑ A ∈ loops (D.run c),
        (1 - ((E ∩ A).card:ℝ) / N) * cost d A) ∧
    W ≤ 2 * (fair ι).law.eval (fun c => self d (D.run c)) := by
  constructor
  · exact ⟨fun c e => (forward_energy D hb c e d).1.choose,
      fun c e => (forward_energy D hb c e d).1.choose_spec⟩
  intro p hp
  have hw : sectionAverage D E d p =
      (fair ι).law.eval (sectionEnergy D E d) / E.card := by
    refine congrArg (· / (E.card:ℝ)) ((fair ι).law.eval_congr fun c _ => ?_)
    exact sum_congr rfl fun e _ => (forward_energy D hb c e d).2.2 (p c e) (hp c e)
  dsimp only
  rw [hw]
  exact w34_normalized D hb E he d

end Mott.Wind
